#!/usr/bin/env python3
"""
100% Pure-Stdlib Exact Dyadic-Integer Interval-Arithmetic Verifier (v2.0)
for the 49-Term Exponential Template Certificate (N=49, R*=367, beta* > 2.221004).

ZERO floating-point trust. ZERO third-party libraries (only hashlib, json, os, time).
Every real number is enclosed in an exact dyadic rational interval
    [lo * 2^e, hi * 2^e]   (lo, hi, e exact Python integers, lo <= hi).

The ONLY analytic facts assumed for exp are:
  (1) Elementary Lagrange Taylor bound on [0, 1/2]:
        sum_{j=0}^m t^j / j!  <=  exp(t)  <=  sum_{j=0}^m t^j / j! + 2 * t^{m+1} / (m+1)!
  (2) exp(x) = (exp(x / 2^r))^(2^r), exp(-x) = 1 / exp(x), strict monotonicity of exp.
  (3) Elementary tail bound exp(-K) <= 2^(-K) for integer K >= 1 (from exp(1) > 2,
      which is self-verified via (1) in PASS 1/6!).

Runs BOTH:
  - Mode A (Reference 320-bit conservative check, 80 Taylor terms)
  - Mode B (Lean-4-aligned fast sparse 128-bit check across 6 parallel chunks,
            32 Taylor terms + pure exp(1) > 2 per-term tail pruning skipping ~61% of exp calls)
and verifies ALL exact integer & 2-call exp arithmetic witnesses for BOTH beta* > 2.221004
and beta* > 2.221, plus C_len < 5.07, 10*sqrt(5.07) + 20/sqrt(lambda*) < 24, and 24*sqrt(lambda*) < 343.
"""

import hashlib
import json
import os
import time

# Default working mantissa precision (bits) for Mode A (reference check).
PREC = 320


def fdiv_pow2(x: int, k: int) -> int:
    """Exact floor(x / 2^k) for k >= 0."""
    return x >> k


def cdiv_pow2(x: int, k: int) -> int:
    """Exact ceil(x / 2^k) for k >= 0."""
    return -((-x) >> k)


def dy_norm(lo: int, hi: int, e: int, prec: int = None):
    """Conservatively round [lo*2^e, hi*2^e] so max(|lo|, |hi|) fits in ~prec bits."""
    if prec is None:
        prec = PREC
    assert lo <= hi
    if lo == 0 and hi == 0:
        return (0, 0, 0)
    m = max(abs(lo), abs(hi))
    bl = m.bit_length()
    if bl > prec:
        s = bl - prec
        lo = fdiv_pow2(lo, s)
        hi = cdiv_pow2(hi, s)
        e += s
    return (lo, hi, e)


def dy_exact(m: int, e: int):
    """Exact point interval [m*2^e, m*2^e]."""
    return (m, m, e)


def dy_neg(iv):
    lo, hi, e = iv
    return (-hi, -lo, e)


def dy_add(a, b, prec: int = None):
    if prec is None:
        prec = PREC
    alo, ahi, ae = a
    blo, bhi, be = b
    if alo == 0 and ahi == 0:
        return b
    if blo == 0 and bhi == 0:
        return a
    if ae == be:
        return dy_norm(alo + blo, ahi + bhi, ae, prec)
    if ae > be:
        d = ae - be
        if d > prec + 64:
            target_e = ae - (prec + 40)
            sb = target_e - be
            blo_s = fdiv_pow2(blo, sb)
            bhi_s = cdiv_pow2(bhi, sb)
            sa = ae - target_e
            return dy_norm((alo << sa) + blo_s, (ahi << sa) + bhi_s, target_e, prec)
        return dy_norm((alo << d) + blo, (ahi << d) + bhi, be, prec)
    else:
        return dy_add(b, a, prec)


def dy_sub(a, b, prec: int = None):
    return dy_add(a, dy_neg(b), prec)


def dy_mul(a, b, prec: int = None):
    if prec is None:
        prec = PREC
    alo, ahi, ae = a
    blo, bhi, be = b
    if (alo == 0 and ahi == 0) or (blo == 0 and bhi == 0):
        return (0, 0, 0)
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    return dy_norm(min(p1, p2, p3, p4), max(p1, p2, p3, p4), ae + be, prec)


def dy_inv_pos(a, prec: int = None):
    """Exact conservative reciprocal 1 / [alo*2^ae, ahi*2^ae] for alo > 0."""
    if prec is None:
        prec = PREC
    alo, ahi, ae = a
    assert alo > 0, "dy_inv_pos requires strictly positive interval"
    k = ahi.bit_length() + prec
    num = 1 << k
    lo = num // ahi
    hi = (num + alo - 1) // alo
    return dy_norm(lo, hi, -ae - k, prec)


def dy_exp_point_nonneg(m: int, e: int, m_terms: int = 80, prec: int = None):
    """
    Exact conservative enclosure of exp(m * 2^e) for exact integer m >= 0.
    Uses range reduction t = (m * 2^e) / 2^r <= 1/2, Taylor bound on [0, 1/2],
    and r exact interval squarings.
    """
    if prec is None:
        prec = PREC
    assert m >= 0
    if m == 0:
        return (1, 1, 0)
    r = max(0, m.bit_length() + e + 1)
    W = prec + 40
    shift = e - r + W
    if shift >= 0:
        t_lo = m << shift
        t_hi = t_lo
    else:
        s = -shift
        t_lo = fdiv_pow2(m, s)
        t_hi = cdiv_pow2(m, s)
    assert t_hi <= (1 << (W - 1)), "Range reduction failed: t > 1/2"

    S = 1 << W
    lo_sum = S
    hi_sum = S
    term_lo = S
    term_hi = S
    for j in range(1, m_terms + 1):
        term_lo = (term_lo * t_lo) >> W
        term_lo = term_lo // j
        term_hi = cdiv_pow2(term_hi * t_hi, W)
        term_hi = (term_hi + j - 1) // j
        lo_sum += term_lo
        hi_sum += term_hi
    rem_hi = cdiv_pow2(term_hi * t_hi, W)
    rem_hi = (2 * rem_hi + m_terms) // (m_terms + 1)
    hi_sum += rem_hi

    res = dy_norm(lo_sum, hi_sum, -W, prec)
    for _ in range(r):
        res = dy_mul(res, res, prec)
    return res


def dy_exp_point(m: int, e: int, m_terms: int = 80, prec: int = None):
    if m >= 0:
        return dy_exp_point_nonneg(m, e, m_terms, prec)
    return dy_inv_pos(dy_exp_point_nonneg(-m, e, m_terms, prec), prec)


def dy_exp(iv, m_terms: int = 80, prec: int = None):
    """Exact enclosure of exp([lo*2^e, hi*2^e]) using strict monotonicity of exp."""
    if prec is None:
        prec = PREC
    lo, hi, e = iv
    if lo == hi:
        return dy_exp_point(lo, e, m_terms, prec)
    el = dy_exp_point(lo, e, m_terms, prec)
    eh = dy_exp_point(hi, e, m_terms, prec)
    elo, _, ee = el
    _, ehi, fe = eh
    if ee == fe:
        return dy_norm(elo, ehi, ee, prec)
    if ee < fe:
        d = fe - ee
        if d > prec + 64:
            target_e = fe - (prec + 40)
            elo_s = fdiv_pow2(elo, target_e - ee)
            ehi_s = ehi << (fe - target_e)
            return dy_norm(elo_s, ehi_s, target_e, prec)
        return dy_norm(elo, ehi << d, ee, prec)
    else:
        d = ee - fe
        return dy_norm(elo << d, ehi, fe, prec)


def ceil_int(iv) -> int:
    """Exact integer upper bound ceil(hi * 2^e) >= hi * 2^e."""
    _, hi, e = iv
    return (hi << e) if e >= 0 else -((-hi) >> (-e))


def top_bit_abs(iv) -> int:
    """Exact integer B such that max(|lo|, |hi|) * 2^e < 2^B."""
    lo, hi, e = iv
    m = max(abs(lo), abs(hi))
    return 0 if m == 0 else m.bit_length() + e


def eval_H_interval(z_iv, a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=None, prec=320, m_terms=80, sparse=False):
    """
    Exact interval enclosure of:
      H_N(z) = gamma0*(exp(a*z) - exp(-a*z))
             + sum_{i=1}^N alpha_i * (exp(a*z - b_i*exp(z)) - exp(-a*z - b_i*exp(-z)))
    When sparse=True, uses the 1-line elementary Lean tail rule:
      arg <= -K (integer K >= 1) => 0 < exp(arg) <= 2^(-K) (from exp(1) > 2).
    """
    az = dy_mul(a_iv, z_iv, prec)
    neg_az = dy_neg(az)
    ez = dy_exp(z_iv, m_terms, prec)
    emz = dy_exp(dy_neg(z_iv), m_terms, prec)

    total = dy_mul(g0_iv, dy_sub(dy_exp(az, m_terms, prec), dy_exp(neg_az, m_terms, prec), prec), prec)
    pruned = 0

    for i, (al_iv, b_iv) in enumerate(zip(alphas_iv, bs_iv)):
        ep_arg = dy_sub(az, dy_mul(b_iv, ez, prec), prec)
        em_arg = dy_sub(neg_az, dy_mul(b_iv, emz, prec), prec)
        if sparse:
            K_need = max(1, alpha_top[i] + 150)
            if ceil_int(ep_arg) <= -K_need:
                tp = (0, 1, -K_need)
                pruned += 1
            else:
                tp = dy_exp(ep_arg, m_terms, prec)
            if ceil_int(em_arg) <= -K_need:
                tm = (0, 1, -K_need)
                pruned += 1
            else:
                tm = dy_exp(em_arg, m_terms, prec)
        else:
            if ceil_int(ep_arg) <= -600:
                tp = (0, 1, -800)
                pruned += 1
            else:
                tp = dy_exp(ep_arg, m_terms, prec)
            if ceil_int(em_arg) <= -600:
                tm = (0, 1, -800)
                pruned += 1
            else:
                tm = dy_exp(em_arg, m_terms, prec)
        term = dy_mul(al_iv, dy_sub(tp, tm, prec), prec)
        total = dy_add(total, term, prec)
    return total, pruned


def eval_Hp_interval(z_iv, a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=None, prec=320, m_terms=80, sparse=False):
    """
    Exact interval enclosure of H_N'(z) on z_iv = [u, v]:
      H_N'(z) = a*gamma0*(exp(a*z) + exp(-a*z))
              + sum_{i=1}^N alpha_i * ( (a - b_i*exp(z))*exp(a*z - b_i*exp(z))
                                      + (a - b_i*exp(-z))*exp(-a*z - b_i*exp(-z)) )
    """
    az = dy_mul(a_iv, z_iv, prec)
    neg_az = dy_neg(az)
    ez = dy_exp(z_iv, m_terms, prec)
    emz = dy_exp(dy_neg(z_iv), m_terms, prec)

    total = dy_mul(
        dy_mul(a_iv, g0_iv, prec),
        dy_add(dy_exp(az, m_terms, prec), dy_exp(neg_az, m_terms, prec), prec),
        prec,
    )
    pruned = 0

    for i, (al_iv, b_iv) in enumerate(zip(alphas_iv, bs_iv)):
        bez = dy_mul(b_iv, ez, prec)
        bemz = dy_mul(b_iv, emz, prec)
        ep_arg = dy_sub(az, bez, prec)
        em_arg = dy_sub(neg_az, bemz, prec)
        fac_p = dy_sub(a_iv, bez, prec)
        fac_m = dy_sub(a_iv, bemz, prec)
        if sparse:
            Kp = max(1, alpha_top[i] + top_bit_abs(fac_p) + 120)
            Km = max(1, alpha_top[i] + top_bit_abs(fac_m) + 120)
            if ceil_int(ep_arg) <= -Kp:
                tp = (0, 1, -Kp)
                pruned += 1
            else:
                tp = dy_exp(ep_arg, m_terms, prec)
            if ceil_int(em_arg) <= -Km:
                tm = (0, 1, -Km)
                pruned += 1
            else:
                tm = dy_exp(em_arg, m_terms, prec)
        else:
            if ceil_int(ep_arg) <= -600:
                tp = (0, 1, -800)
                pruned += 1
            else:
                tp = dy_exp(ep_arg, m_terms, prec)
            if ceil_int(em_arg) <= -600:
                tm = (0, 1, -800)
                pruned += 1
            else:
                tm = dy_exp(em_arg, m_terms, prec)
        dp = dy_mul(fac_p, tp, prec)
        dm = dy_mul(fac_m, tm, prec)
        total = dy_add(total, dy_mul(al_iv, dy_add(dp, dm, prec), prec), prec)
    return total, pruned


def cmp_dyadic(m1: int, e1: int, m2: int, e2: int) -> int:
    """Exact comparison of m1*2^e1 vs m2*2^e2. Returns -1, 0, or +1."""
    if e1 >= e2:
        lhs = m1 << (e1 - e2)
        rhs = m2
    else:
        lhs = m1
        rhs = m2 << (e2 - e1)
    return -1 if lhs < rhs else (1 if lhs > rhs else 0)


def sign_iv(iv) -> int:
    """Returns +1 if strictly positive, -1 if strictly negative, 0 if interval contains 0."""
    lo, hi, _ = iv
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    return 0


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certificate_data.json")
    with open(cert_path, "rb") as fb:
        raw_bytes = fb.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    N = cert["N"]
    R_star = cert["R_star"]
    K = cert["K_positive_roots"]
    L_shift = cert["L_shift_positive"]
    assert N == 49 and K == 183 and R_star == 2 * K + 1 == 367 and L_shift == 22

    p = cert["parameters_dyadic"]
    a_iv = dy_exact(int(p["a"]["m"]), int(p["a"]["e"]))
    g0_iv = dy_exact(int(p["gamma0"]["m"]), int(p["gamma0"]["e"]))
    alphas_iv = [dy_exact(int(x["m"]), int(x["e"])) for x in p["alphas"]]
    bs_iv = [dy_exact(int(x["m"]), int(x["e"])) for x in p["bs"]]
    alpha_top = [int(x["m"]).bit_length() + int(x["e"]) for x in p["alphas"]]
    assert alpha_top == cert["lean4_verification_hints"]["alpha_top_bits"]

    # 1. Exact positivity of all parameters + self-verify BOTH exp(1) > 2 AND exp(600) > 2^800
    assert len(alphas_iv) == N and len(bs_iv) == N
    assert a_iv[0] > 0 and g0_iv[0] > 0
    assert all(x[0] > 0 for x in alphas_iv)
    assert all(x[0] > 0 for x in bs_iv)
    e1_lo, _, e1_e = dy_exp_point_nonneg(1, 0, m_terms=16, prec=64)
    assert cmp_dyadic(e1_lo, e1_e, 2, 0) > 0, "Failed to verify exp(1) > 2!"
    e600_lo, _, e600_e = dy_exp_point_nonneg(600, 0, m_terms=80, prec=320)
    assert cmp_dyadic(e600_lo, e600_e, 1, 800) > 0, "Failed to verify exp(600) > 2^800!"
    print(
        f"[PASS 1/6] Loaded N={N} exact dyadic parameters (all > 0), SHA-256={sha256[:16]}...,\n"
        f"           self-verified exp(1) > 2 and exp(600) > 2^800."
    )

    # 2. Exact simplicity of symmetry root z = 0 in BOTH Mode A (320-bit) and Mode B (128-bit sparse)
    hp0_ref, _ = eval_Hp_interval((0, 0, 0), a_iv, g0_iv, alphas_iv, bs_iv, prec=320, m_terms=80, sparse=False)
    hp0_sp, _ = eval_Hp_interval(
        (0, 0, 0), a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=alpha_top, prec=128, m_terms=32, sparse=True
    )
    assert sign_iv(hp0_ref) == -1 and sign_iv(hp0_sp) == -1
    print("[PASS 2/6] Symmetry root z=0 is SIMPLE: exact sign(H'(0)) = -1 (verified in 320-bit & 128-bit sparse).")

    # 3. Mode A: Reference 320-bit check on ALL K = 183 disjoint non-degenerate brackets
    brackets = cert["positive_root_brackets"]
    assert len(brackets) == K
    t_ref0 = time.time()
    prev_v = None
    for idx, br in enumerate(brackets):
        um, vm, be = int(br["u_m"]), int(br["v_m"]), int(br["e"])
        assert be == -52 and um > 0 and vm == um + 2, f"Non-uniform/invalid bracket at idx={idx}"
        assert cmp_dyadic(vm, be, L_shift, 0) < 0, f"Bracket {idx} exceeds L_shift={L_shift}"
        if prev_v is not None:
            assert cmp_dyadic(prev_v[0], prev_v[1], um, be) < 0, f"Brackets {idx-1} and {idx} overlap!"
        prev_v = (vm, be)

        hu, _ = eval_H_interval((um, um, be), a_iv, g0_iv, alphas_iv, bs_iv, prec=320, m_terms=80, sparse=False)
        hv, _ = eval_H_interval((vm, vm, be), a_iv, g0_iv, alphas_iv, bs_iv, prec=320, m_terms=80, sparse=False)
        su, sv = sign_iv(hu), sign_iv(hv)
        assert su != 0 and sv != 0 and su * sv == -1, f"Mode A sign change failed at idx={idx}"
        hp_iv, _ = eval_Hp_interval((um, vm, be), a_iv, g0_iv, alphas_iv, bs_iv, prec=320, m_terms=80, sparse=False)
        shp = sign_iv(hp_iv)
        assert shp == sv, f"Mode A derivative monotonicity failed at idx={idx}"
    dt_ref = time.time() - t_ref0
    print(
        f"[PASS 3/6] Mode A (320-bit reference, 80 Taylor terms): ALL {K} disjoint non-degenerate brackets\n"
        f"           [u_k, v_k] in (0, {L_shift}) (uniform e=-52, v_m=u_m+2) verified in {dt_ref:.2f}s."
    )

    # 4. Mode B: Lean-4-aligned fast sparse 128-bit check across the 6 parallel chunks
    t_sp0 = time.time()
    chunks = cert["lean4_verification_hints"]["parallel_chunks"]
    tot_pruned = 0
    checked_total = 0
    chunk_summaries = []
    for ch in chunks:
        tc0 = time.time()
        s_idx, e_idx = ch["start_idx"], ch["end_idx_exclusive"]
        assert e_idx - s_idx == ch["count"]
        c_pruned = 0
        for idx in range(s_idx, e_idx):
            br = brackets[idx]
            um, vm, be = int(br["u_m"]), int(br["v_m"]), int(br["e"])
            hu, p1 = eval_H_interval(
                (um, um, be), a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=alpha_top, prec=128, m_terms=32, sparse=True
            )
            hv, p2 = eval_H_interval(
                (vm, vm, be), a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=alpha_top, prec=128, m_terms=32, sparse=True
            )
            hp, p3 = eval_Hp_interval(
                (um, vm, be), a_iv, g0_iv, alphas_iv, bs_iv, alpha_top=alpha_top, prec=128, m_terms=32, sparse=True
            )
            su, sv, shp = sign_iv(hu), sign_iv(hv), sign_iv(hp)
            assert su != 0 and sv != 0 and su * sv == -1 and shp == sv, f"Mode B failed at idx={idx}"
            c_pruned += p1 + p2 + p3
            checked_total += 1
        tot_pruned += c_pruned
        chunk_summaries.append(f"C{ch['chunk_id']}:{ch['count']}({time.time()-tc0:.2f}s)")
    assert checked_total == K
    dt_sp = time.time() - t_sp0
    prune_pct = 100.0 * tot_pruned / (K * 3 * 2 * N)
    print(
        f"[PASS 4/6] Mode B (Lean-4-aligned 128-bit sparse, 32 Taylor terms, pure exp(1)>2 tail cutoff):\n"
        f"           ALL {K} brackets verified in {dt_sp:.2f}s across 6 chunks [{' '.join(chunk_summaries)}],\n"
        f"           pruning {tot_pruned}/{K*3*2*N} ({prune_pct:.1f}%) exponential evaluations!\n"
        f"           By exact odd symmetry H_49(-z) = -H_49(z) + simple z=0 => R* = 2*{K} + 1 = {R_star} SIMPLE REAL ROOTS!"
    )

    # 5. Exact integer & 2-call exp verification of ALL Main Theorem numerical inequalities (ZERO floats!)
    c1 = 2 * N + 3
    rad = c1 * c1 + 8 * N
    assert c1 == 101 and rad == 10593

    # (a) Sharp rational enclosure of sqrt(10593), lambda*, eta*
    sb = cert["exponent_claim"]["lambda_star_bounds_sharp"]
    den_s = sb["den"]  # 12500
    sq_lo, sq_hi = sb["sqrt_lower_num"], sb["sqrt_upper_num"]  # 1286528, 1286529
    lam_lo_s, lam_hi_s = sb["lambda_lower_num"], sb["lambda_upper_num"]  # 2549028, 2549029
    assert lam_lo_s == c1 * den_s + sq_lo and lam_hi_s == c1 * den_s + sq_hi
    assert sq_lo * sq_lo < rad * den_s * den_s < sq_hi * sq_hi
    # eta* = (sqrt(10593) - 99)/4 in (49028/50000, 49029/50000) subset (9805/10000, 1)
    eta_lo_num, eta_hi_num, eta_den = sq_lo - 99 * den_s, sq_hi - 99 * den_s, 4 * den_s
    assert eta_lo_num == 49028 and eta_hi_num == 49029 and eta_den == 50000
    assert eta_lo_num * 10000 > 9805 * eta_den and eta_hi_num < eta_den

    # (b) Exact rational proofs of C_len < 507/100, 10*sqrt(5.07) + 20/sqrt(lambda*) < 24, 24*sqrt(lambda*) < 343
    # C_add = 796 + 8*eta* < 804, lambda* - 1 > 2029/10, eta* > 9805/10000:
    assert (lam_lo_s - den_s) * 10 > 2029 * den_s
    assert 10069 * 10000 * 100 < 507 * 2029 * 9805  # (1 + 804/202.9) / 0.9805 < 507/100
    assert 507 * 10000 < 2252 * 2252                 # sqrt(5.07) < 2.252
    assert 1428 * 1428 * den_s < lam_lo_s * 10000    # sqrt(lambda*) > 14.28
    assert 2252 * 1428 + 20 * 10000 < 2400 * 1428    # 10*2.252 + 20/14.28 < 24
    assert (24 * 24) * lam_hi_s < (343 * 343) * den_s  # 24 * sqrt(lambda*) < 343

    # (c) Sharp pure-integer witness for beta* > 2432/1095 > 2.221004
    w4 = cert["exponent_claim"]["beta_2221004_witness"]
    p4, q4 = w4["intermediate_num"], w4["intermediate_den"]  # 2432, 1095
    assert (R_star ** (2 * q4)) * (den_s ** p4) > (lam_hi_s ** p4)
    assert p4 * w4["decimal_lower_den"] > w4["decimal_lower_num"] * q4

    # (d) 2-call dyadic exp witness for beta* > 2.221004 (ZERO big powers in Lean!)
    we = cert["exponent_claim"]["beta_2221004_exp_witness"]
    L1_m, L2_m, L_e = we["L1_m"], we["L2_m"], we["exp_scale_e"]
    eL1 = dy_exp_point_nonneg(L1_m, L_e, m_terms=32, prec=128)
    eL2 = dy_exp_point_nonneg(L2_m, L_e, m_terms=32, prec=128)
    assert cmp_dyadic(eL1[1], eL1[2], R_star, 0) < 0                # exp(L1) < 367 => log(367) > L1
    assert cmp_dyadic(den_s * eL2[0], eL2[2], lam_hi_s, 0) > 0      # lambda* < lam_hi_s/den_s < exp(L2) => log(lambda*) < L2
    assert 2 * L1_m * 1000000 > 2221004 * L2_m                      # 2*L1/L2 > 2.221004

    # (e) Coarse witness for beta* > 2.221 + standard 3-block (> 2.2209) + 1-line scalar (> 2.2208)
    w1 = cert["exponent_claim"]["beta_2221_witness"]
    lam_num, lam_den = w1["lambda_upper_num"], w1["lambda_upper_den"]  # 203923, 1000
    beta_num, beta_den = w1["beta_lower_num"], w1["beta_lower_den"]    # 2221, 1000
    assert rad * (lam_den * lam_den) < (lam_num - c1 * lam_den) ** 2
    assert (R_star ** (2 * beta_den)) * (lam_den ** beta_num) > (lam_num ** beta_num)
    assert (24 * 24) * lam_num < (343 * 343) * lam_den
    assert (R_star ** 20000) > ((4 * N + 8) ** 22208)
    assert 10396 * (1000 ** 2) < (203961 - 102000) ** 2
    assert (R_star ** 20000) * (1000 ** 22209) > (203961 ** 22209)

    print(
        "[PASS 5/6] ALL exact Main Theorem arithmetic witnesses verified (ZERO floats):\n"
        "           (a) Sharp enclosure: 2549028/12500 < lambda* < 2549029/12500, 49028/50000 < eta* < 49029/50000\n"
        "           (b) Degree constants: C_len < 507/100, 10*sqrt(5.07)+20/sqrt(lambda*) < 24, 24*sqrt(lambda*) < 343\n"
        "           (c) Sharp beta* > 2.221004 (pure Z): 367^2190 * 12500^2432 > 2549029^2432 & 2432/1095 > 2.221004\n"
        "           (d) Sharp beta* > 2.221004 (2-call exp): exp(1585208500*2^-28) < 367 & lambda* < exp(1427469731*2^-28)\n"
        "           (e) Coarse beta* > 2.221: 367^2000 * 1000^2221 > 203923^2221 (plus 2.2209 & 2.2208 variants)"
    )

    dt = time.time() - t0
    print(f"[PASS 6/6] ALL EXACT RATIONAL INTERVAL & INTEGER CHECKS PASSED IN {dt:.2f}s (ZERO FLOAT, ZERO EXTERNAL DEPS).")


if __name__ == "__main__":
    main()
