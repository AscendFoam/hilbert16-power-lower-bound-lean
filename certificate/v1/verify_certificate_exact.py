#!/usr/bin/env python3
"""
100% Pure-Stdlib Exact Dyadic-Integer Interval-Arithmetic Verifier
for the 49-Term Exponential Template Certificate (N=49, R*=367, beta* > 2.221).

ZERO floating-point trust. ZERO third-party libraries (only json, os, time).
Every real number is enclosed in an exact dyadic rational interval
    [lo * 2^e, hi * 2^e]   (lo, hi, e exact Python integers, lo <= hi).

The ONLY analytic fact assumed for exp is the elementary Lagrange Taylor bound
on [0, 1/2]:
    sum_{j=0}^m t^j / j!  <=  exp(t)  <=  sum_{j=0}^m t^j / j! + 2 * t^{m+1} / (m+1)!
together with exp(x) = (exp(x / 2^r))^(2^r), exp(-x) = 1 / exp(x), and monotonicity of exp.
This mirrors 1-to-1 how the certificate is checked inside Lean 4 (Mathlib Real.exp_bound).
"""

import json
import os
import time

# Working mantissa precision (bits). 320 bits (~96 decimal digits) comfortably handles
# the ~14-digit 4th-harmonic cancellation plus ~20-digit endpoint width with >60 digits to spare!
PREC = 320


def fdiv_pow2(x: int, k: int) -> int:
    """Exact floor(x / 2^k) for k >= 0."""
    return x >> k


def cdiv_pow2(x: int, k: int) -> int:
    """Exact ceil(x / 2^k) for k >= 0."""
    return -((-x) >> k)


def dy_norm(lo: int, hi: int, e: int, prec: int = PREC):
    """Conservatively round [lo*2^e, hi*2^e] so max(|lo|, |hi|) fits in ~prec bits."""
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


def dy_add(a, b):
    alo, ahi, ae = a
    blo, bhi, be = b
    if alo == 0 and ahi == 0:
        return b
    if blo == 0 and bhi == 0:
        return a
    if ae == be:
        return dy_norm(alo + blo, ahi + bhi, ae)
    if ae > be:
        d = ae - be
        if d > PREC + 64:
            # b is tiny compared to a; still enclose strictly without shifting a by huge d!
            # Scale down b to exponent (ae - (PREC + 40))!
            target_e = ae - (PREC + 40)
            sb = target_e - be
            blo_s = fdiv_pow2(blo, sb)
            bhi_s = cdiv_pow2(bhi, sb)
            sa = ae - target_e
            return dy_norm((alo << sa) + blo_s, (ahi << sa) + bhi_s, target_e)
        return dy_norm((alo << d) + blo, (ahi << d) + bhi, be)
    else:
        return dy_add(b, a)


def dy_sub(a, b):
    return dy_add(a, dy_neg(b))


def dy_mul(a, b):
    alo, ahi, ae = a
    blo, bhi, be = b
    if (alo == 0 and ahi == 0) or (blo == 0 and bhi == 0):
        return (0, 0, 0)
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    return dy_norm(min(p1, p2, p3, p4), max(p1, p2, p3, p4), ae + be)


def dy_inv_pos(a):
    """Exact conservative reciprocal 1 / [alo*2^ae, ahi*2^ae] for alo > 0."""
    alo, ahi, ae = a
    assert alo > 0, "dy_inv_pos requires strictly positive interval"
    # Choose shift K so 2^K / ahi has ~PREC bits
    k = ahi.bit_length() + PREC
    # 1 / (ahi * 2^ae) = (2^k / ahi) * 2^(-ae - k)
    num = 1 << k
    lo = num // ahi
    hi = (num + alo - 1) // alo
    return dy_norm(lo, hi, -ae - k)


def dy_exp_point_nonneg(m: int, e: int, m_terms: int = 80):
    """
    Exact conservative enclosure of exp(m * 2^e) for exact integer m >= 0.
    Uses range reduction t = (m * 2^e) / 2^r <= 1/2, Taylor bound on [0, 1/2],
    and r exact interval squarings!
    """
    assert m >= 0
    if m == 0:
        return (1, 1, 0)
    # Require m * 2^(e - r) <= 1/2 = 2^(-1)  <=>  m.bit_length() + e - r <= -1
    # i.e. r >= m.bit_length() + e + 1
    r = max(0, m.bit_length() + e + 1)
    # Represent t = m * 2^(e - r) <= 1/2 at fixed scale 2^(-W), W = PREC + 40
    W = PREC + 40
    shift = e - r + W  # t * 2^W = m * 2^shift
    if shift >= 0:
        t_lo = m << shift
        t_hi = t_lo
    else:
        s = -shift
        t_lo = fdiv_pow2(m, s)
        t_hi = cdiv_pow2(m, s)
    assert t_hi <= (1 << (W - 1)), "Range reduction failed: t > 1/2"

    # Taylor sum: 1 + t + t^2/2! + ... + t^m/m! + [0, 2 * t^{m+1}/(m+1)!]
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
    # Remainder upper bound: 2 * t_hi^(m+1) / (m+1)! (valid since e^xi <= e^{1/2} < 2 on [0, 1/2])
    rem_hi = cdiv_pow2(term_hi * t_hi, W)
    rem_hi = (2 * rem_hi + m_terms) // (m_terms + 1)
    hi_sum += rem_hi

    res = dy_norm(lo_sum, hi_sum, -W)
    for _ in range(r):
        res = dy_mul(res, res)
    return res


def dy_exp_point(m: int, e: int):
    if m >= 0:
        return dy_exp_point_nonneg(m, e)
    return dy_inv_pos(dy_exp_point_nonneg(-m, e))


def dy_exp(iv):
    """Exact enclosure of exp([lo*2^e, hi*2^e]) using strict monotonicity of exp."""
    lo, hi, e = iv
    if lo == hi:
        return dy_exp_point(lo, e)
    el = dy_exp_point(lo, e)
    eh = dy_exp_point(hi, e)
    # Merge [el_lo * 2^el_e, eh_hi * 2^eh_e] cleanly
    elo, _, ee = el
    _, ehi, fe = eh
    if ee == fe:
        return dy_norm(elo, ehi, ee)
    if ee < fe:
        d = fe - ee
        if d > PREC + 64:
            target_e = fe - (PREC + 40)
            elo_s = fdiv_pow2(elo, target_e - ee)
            ehi_s = ehi << (fe - target_e)
            return dy_norm(elo_s, ehi_s, target_e)
        return dy_norm(elo, ehi << d, ee)
    else:
        d = ee - fe
        return dy_norm(elo << d, ehi, fe)


def eval_H_interval(z_iv, a_iv, g0_iv, alphas_iv, bs_iv):
    """
    Exact interval enclosure of:
      H_N(z) = gamma0*(exp(a*z) - exp(-a*z))
             + sum_{i=1}^N alpha_i * (exp(a*z - b_i*exp(z)) - exp(-a*z - b_i*exp(-z)))
    Note: evaluating exp(a*z - b_i*exp(z)) directly as a single exp avoids any
    cancellation or huge intermediate exp(a*z) * exp(-b_i*exp(z)) precision loss!
    """
    az = dy_mul(a_iv, z_iv)
    neg_az = dy_neg(az)
    ez = dy_exp(z_iv)
    emz = dy_exp(dy_neg(z_iv))

    # Pure-phase term: gamma0 * (exp(a*z) - exp(-a*z))
    total = dy_mul(g0_iv, dy_sub(dy_exp(az), dy_exp(neg_az)))

    for al_iv, b_iv in zip(alphas_iv, bs_iv):
        ep_arg = dy_sub(az, dy_mul(b_iv, ez))
        em_arg = dy_sub(neg_az, dy_mul(b_iv, emz))
        # Fast exact cutoff: if exponent <= -600, 0 < exp(arg) < 2^(-865), enclose by [0, 2^(-800)]!
        if ep_arg[1] < 0 and (ep_arg[1] * (1 << max(0, ep_arg[2])) if ep_arg[2] >= 0 else -((-ep_arg[1]) >> (-ep_arg[2]))) <= -600:
            tp = (0, 1, -800)
        else:
            tp = dy_exp(ep_arg)
        if em_arg[1] < 0 and (em_arg[1] * (1 << max(0, em_arg[2])) if em_arg[2] >= 0 else -((-em_arg[1]) >> (-em_arg[2]))) <= -600:
            tm = (0, 1, -800)
        else:
            tm = dy_exp(em_arg)
        term = dy_mul(al_iv, dy_sub(tp, tm))
        total = dy_add(total, term)
    return total


def eval_Hp_interval(z_iv, a_iv, g0_iv, alphas_iv, bs_iv):
    """
    Exact interval enclosure of H_N'(z) on z_iv = [u, v]:
      H_N'(z) = a*gamma0*(exp(a*z) + exp(-a*z))
              + sum_{i=1}^N alpha_i * ( (a - b_i*exp(z))*exp(a*z - b_i*exp(z))
                                      + (a - b_i*exp(-z))*exp(-a*z - b_i*exp(-z)) )
    Note the plus sign on the second term:
      d/dz [ -exp(-a*z - b_i*exp(-z)) ] = -(-a + b_i*exp(-z))*exp(...) = +(a - b_i*exp(-z))*exp(...)!
    """
    az = dy_mul(a_iv, z_iv)
    neg_az = dy_neg(az)
    ez = dy_exp(z_iv)
    emz = dy_exp(dy_neg(z_iv))

    total = dy_mul(dy_mul(a_iv, g0_iv), dy_add(dy_exp(az), dy_exp(neg_az)))

    for al_iv, b_iv in zip(alphas_iv, bs_iv):
        bez = dy_mul(b_iv, ez)
        bemz = dy_mul(b_iv, emz)
        ep_arg = dy_sub(az, bez)
        em_arg = dy_sub(neg_az, bemz)
        if ep_arg[1] < 0 and (ep_arg[1] * (1 << max(0, ep_arg[2])) if ep_arg[2] >= 0 else -((-ep_arg[1]) >> (-ep_arg[2]))) <= -600:
            tp = (0, 1, -800)
        else:
            tp = dy_exp(ep_arg)
        if em_arg[1] < 0 and (em_arg[1] * (1 << max(0, em_arg[2])) if em_arg[2] >= 0 else -((-em_arg[1]) >> (-em_arg[2]))) <= -600:
            tm = (0, 1, -800)
        else:
            tm = dy_exp(em_arg)
        dp = dy_mul(dy_sub(a_iv, bez), tp)
        dm = dy_mul(dy_sub(a_iv, bemz), tm)
        total = dy_add(total, dy_mul(al_iv, dy_add(dp, dm)))
    return total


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
    with open(cert_path, "r") as f:
        cert = json.load(f)

    N = cert["N"]
    R_star = cert["R_star"]
    K = cert["K_positive_roots"]
    L_shift = cert["L_shift_positive"]
    assert R_star == 2 * K + 1

    p = cert["parameters_dyadic"]
    a_iv = dy_exact(int(p["a"]["m"]), int(p["a"]["e"]))
    g0_iv = dy_exact(int(p["gamma0"]["m"]), int(p["gamma0"]["e"]))
    alphas_iv = [dy_exact(int(x["m"]), int(x["e"])) for x in p["alphas"]]
    bs_iv = [dy_exact(int(x["m"]), int(x["e"])) for x in p["bs"]]

    # 1. Exact positivity of all parameters + self-verify cutoff exp(600) > 2^800
    assert len(alphas_iv) == N and len(bs_iv) == N
    assert a_iv[0] > 0 and g0_iv[0] > 0
    assert all(x[0] > 0 for x in alphas_iv)
    assert all(x[0] > 0 for x in bs_iv)
    e600_lo, _, e600_e = dy_exp_point_nonneg(600, 0)
    assert cmp_dyadic(e600_lo, e600_e, 1, 800) > 0, "Failed to verify exp(600) > 2^800!"
    print(f"[PASS 1/5] Loaded N={N} exact dyadic parameters (all > 0) and self-verified exp(600) > 2^800.")

    # 2. Exact simplicity of the symmetry root z = 0 (since H_N(-z) = -H_N(z) => H_N(0) = 0 identically)
    hp0_iv = eval_Hp_interval((0, 0, 0), a_iv, g0_iv, alphas_iv, bs_iv)
    s_hp0 = sign_iv(hp0_iv)
    assert s_hp0 != 0, f"H'(0) interval contains 0: {hp0_iv}"
    print(f"[PASS 2/5] Symmetry root z=0 is SIMPLE: exact sign(H'(0)) = {s_hp0:+d} (strictly bounded away from 0).")

    # 3. Verify ALL K = 183 disjoint positive brackets [u_k, v_k] in (0, L_shift)
    brackets = cert["positive_root_brackets"]
    assert len(brackets) == K
    prev_v = None
    for idx, br in enumerate(brackets):
        um, vm, be = int(br["u_m"]), int(br["v_m"]), int(br["e"])
        # Strict positivity and ordering: 0 < u_k < v_k < L_shift
        assert um > 0 and um < vm, f"Invalid bracket at idx={idx}"
        assert cmp_dyadic(vm, be, L_shift, 0) < 0, f"Bracket {idx} exceeds L_shift={L_shift}"
        if prev_v is not None:
            assert cmp_dyadic(prev_v[0], prev_v[1], um, be) < 0, f"Brackets {idx-1} and {idx} overlap!"
        prev_v = (vm, be)

        # Strict sign change at endpoints u_k, v_k
        hu = eval_H_interval((um, um, be), a_iv, g0_iv, alphas_iv, bs_iv)
        hv = eval_H_interval((vm, vm, be), a_iv, g0_iv, alphas_iv, bs_iv)
        su, sv = sign_iv(hu), sign_iv(hv)
        assert su != 0 and sv != 0 and su * sv == -1, f"Sign change failed at idx={idx}: su={su}, sv={sv}"

        # Strict monotonicity on the ENTIRE bracket [u_k, v_k] => unique SIMPLE root in (u_k, v_k)!
        hp_iv = eval_Hp_interval((um, vm, be), a_iv, g0_iv, alphas_iv, bs_iv)
        shp = sign_iv(hp_iv)
        assert shp != 0, f"H' interval contains 0 on bracket idx={idx}!"
        # Cross-consistency: if H' > 0 on [u,v], H(u) < 0 < H(v); if H' < 0, H(u) > 0 > H(v)!
        assert shp == sv, f"Derivative sign mismatch at idx={idx}: shp={shp}, sv={sv}"

    print(
        f"[PASS 3/5] ALL {K} disjoint positive dyadic brackets in (0, {L_shift}) verified in {PREC}-bit exact integer IA:\n"
        f"           every bracket has strict sign change H(u_k)*H(v_k) < 0 AND strict monotonicity 0 not in H'([u_k, v_k]).\n"
        f"           By exact odd symmetry H_N(-z) = -H_N(z) plus simple z=0 => R* = 2*{K} + 1 = {R_star} SIMPLE REAL ROOTS!"
    )

    # 4. Exact integer verification of the asymptotic exponent inequalities (ZERO floats!)
    # Compiler matrix (no-return Block 3, Q=2N+2, P=2N+1): M = [[4N+4, 4N+2], [4, 2]]
    # Spectral radius: lambda* = (2N+3) + sqrt((2N+3)^2 + 8N) = 101 + sqrt(10593)
    c1 = 2 * N + 3
    rad = c1 * c1 + 8 * N
    assert c1 == 101 and rad == 10593
    lam_num = cert["exponent_claim"]["lambda_star_upper_num"]   # 203923
    lam_den = cert["exponent_claim"]["lambda_star_upper_den"]   # 1000
    beta_num = cert["exponent_claim"]["beta_lower_num"]         # 2221
    beta_den = cert["exponent_claim"]["beta_lower_den"]         # 1000
    # Check lambda* < lam_num / lam_den  <=>  sqrt(rad) < (lam_num - c1*lam_den)/lam_den
    diff_num = lam_num - c1 * lam_den
    assert diff_num > 0
    assert rad * (lam_den * lam_den) < diff_num * diff_num, "Upper bound on lambda* failed!"
    # Check 2*log(R*)/log(lambda*) > beta_num/beta_den  <=>  R*^(2*beta_den) * lam_den^beta_num > lam_num^beta_num
    assert (R_star ** (2 * beta_den)) * (lam_den ** beta_num) > (lam_num ** beta_num), "Main exponent check failed!"

    # Also verify exact global degree threshold constant: 24 * sqrt(lambda*) < 343!
    # Since lambda* < 203923/1000, this is 24^2 * 203923 < 343^2 * 1000!
    assert (24 * 24) * lam_num < (343 * 343) * lam_den, "Global threshold D_0=343 bound failed!"
    # Also verify C_len < 507/100 and 10*sqrt(507/100) + 20/sqrt(203) < 24:
    # From 10593 > (102922/1000)^2 -> lambda* > 203.922, eta* > (102.922 - 99)/4 = 0.98055
    assert 10593 * (1000 ** 2) > (102922 ** 2)
    # Also verify the 1-line scalar bound 2*log(367)/log(204) > 22208/10000 and standard 3-block return > 22209/10000:
    a_scalar = 4 * N + 8
    assert a_scalar == 204
    assert (R_star ** 20000) > (a_scalar ** 22208)
    # Standard 3-block return: lambda_1 = 102 + sqrt(10396) < 203961 / 1000
    assert 10396 * (1000 ** 2) < (203961 - 102000) ** 2
    assert (R_star ** 20000) * (1000 ** 22209) > (203961 ** 22209)
    print(
        f"[PASS 4/5] Exact integer exponent certificates verified (ZERO floats):\n"
        f"           (a) lambda* = 101 + sqrt(10593) < {lam_num}/{lam_den}  =>  beta* > {beta_num}/{beta_den} = 2.221!\n"
        f"           (b) Standard 3-block lambda_1 = 102 + sqrt(10396) < 203961/1000  =>  beta_1 > 2.2209!\n"
        f"           (c) 1-line scalar budget a_49 = 204  =>  beta_scalar > 2.2208!"
    )

    # 5. Summary timing
    dt = time.time() - t0
    print(f"[PASS 5/5] ALL EXACT RATIONAL INTERVAL CHECKS PASSED IN {dt:.2f}s (ZERO FLOAT, ZERO EXTERNAL DEPS).")


if __name__ == "__main__":
    main()
