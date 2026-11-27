import Paper.Certificate.IntervalProgram
import Paper.Certificate.WitnessData
import Paper.Certificate.OriginIndexRegimes
import Paper.Certificate.OriginActiveBalance
import Mathlib.Algebra.BigOperators.Fin

/-!
# Negative scalar upper sum at the origin

Source: `literature/source/verify_template.py`, lines 17–28, 43–81, and 99–108 at
the singleton origin in derivative mode; fixed inputs are the fields `a`, `gamma`,
and `pairs` in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_OriginScalarUpperNegative`.

This module states a closed integer inequality on the existing independent 960-bit
witness. The raw-data index regimes and the active-term comparison are separate proof
obligations, `R02_OriginIndexRegimes` and `R02_OriginActiveBalance`. No successful
external execution, real derivative inequality, or new evaluator is a premise.
-/

namespace Hilbert16.Certificate

/-- The exact scalar sum of the fixed origin derivative upper endpoints is negative.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, decoder
lines 21–28, multiplication lines 43–45, `exp_at` lines 48–75, and derivative terms
lines 99–108; raw inputs in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_OriginScalarUpperNegative`. The exact conversion from the interval
accumulator to this scalar expression is in `R02_OriginTermSumNegative`.
The independent witness provenance is specified in `coord/PROOF_ROUTE.md`.

Proof. Write IP for `IntervalProgram` and WD for `WitnessData`. Retain the local
quantities S, M, a0, k0, c_i, b_i, E_i, p_i, q_i, d_i, and h_i in the statement.
All quotients are Euclidean integer division and all power exponents are natural.

1. The unconditional theorem `R02_OriginIndexRegimes` gives b_i > 0 for every
i in Fin 49. If i.val < 18 then b_i >= 960*S; otherwise b_i < 960*S.
If i.val < 24 then a0 < b_i; otherwise b_i < a0. These are conclusions about
the existing raw table, not hypotheses added to this theorem. Split the original
ordered indices into values 0–17, 18–23, and 24–48, of sizes 18, 6, and 25.

2. Fix i.val < 18. Positivity of b_i makes -b_i nonzero. The cutoff comparison
gives -b_i <= -(bits : Int)*S because bits = 960. In IP.expAt the zero branch
is skipped and the inclusive cutoff branch returns E_i = (0,1). Hence
min(E_i.low,E_i.high) = 0 and p_i = (c_i*0)/S = 0. Also i.val < 24, so
d_i = a0-b_i < 0 and the endpoint selector in h_i chooses p_i. Thus
h_i = IP.ceilDiv (0*d_i) S = IP.ceilDiv 0 S = 0.
This does not replace the cutoff interval (0,1) by zero. The upper endpoint q_i
may be nonzero; it is unused because the derivative factor is negative.

3. Fix 18 <= i.val < 49. Now 0 < b_i < 960*S, so -b_i is nonzero, negative,
and greater than -960*S. Both initial expAt branches fail, and its reciprocal
branch is selected. Put u_i = b_i.toNat. Since b_i is nonnegative, the defining
sign cases for integer absolute value and toNat give (-b_i).natAbs = u_i.
Let X_i = IP.reducedTaylorInterval u_i (IP.reductionDenominator u_i) and
F_i = IP.squareIterate (IP.reductionSteps u_i) (IP.reciprocal X_i).
Unfolding the selected expAt branches yields E_i = F_i. The reconstruction still
uses exactly 48 guarded Taylor updates, one upper-tail unit, a reciprocal before
the directed squares, and the original reductionSteps. This identity of total
programs needs no real enclosure, positivity of X_i, or loop-halting assumption.

4. For j in Fin 6, let i_minus(j) be the Fin 49 index of value 18+j.val.
It lies in 18–23, so d_i < 0. Put
p_star_i = (c_i*min(F_i.low,F_i.high))/S and
L_j = (p_star_i*(b_i-a0))/S at i = i_minus(j).
By step 3, p_star_i = p_i. Put n = p_star_i*(b_i-a0); then
p_i*(a0-b_i) = -n. The definition of ceilDiv gives
IP.ceilDiv (-n) S = -((-(-n))/S) = -(n/S).
Therefore h_(i_minus(j)) = -L_j. This equality is valid for every signed n,
without divisibility assumptions, and retains both the division in p_star_i
and the division in L_j. It is not the generally false identity with
-IP.ceilDiv n S in place of -(n/S).

5. For j in Fin 25, let i_plus(j) be the index of value 24+j.val, lying in
24–48. Now b_i < a0, so d_i > 0 and the endpoint selector chooses q_i.
Put q_star_i = IP.ceilDiv (c_i*max(F_i.low,F_i.high)) S and
R_j = IP.ceilDiv (q_star_i*(a0-b_i)) S at i = i_plus(j).
Step 3 gives q_star_i = q_i, hence h_(i_plus(j)) = R_j. The inner and outer
ceilings are kept separately. No order assumption on F_i is made; max remains
in the formula, just as min remains in the formula of step 4.

6. The list List.ofFn h is the concatenation of the three ordered index blocks.
Both sides have length 18+6+25 = 49. At a natural position below 18 the entries
coincide directly. At positions 18–23 use i_minus(position-18), and at positions
24–48 use i_plus(position-24). These indices have the same value as the original
index and hence are equal. Equality of all entries proves the list identity.
The sum of a concatenation is the sum of the component sums: prove this by
induction, with zero for the empty list and associativity in the cons step.
Step 2 makes the first block sum zero. Step 4 makes the second block sum
-(List.ofFn L).sum; this follows by induction on the sum of negated entries.
Step 5 identifies the third block sum as (List.ofFn R).sum. Consequently
k0 + (List.ofFn h).sum = k0 - (List.ofFn L).sum + (List.ofFn R).sum.
Only exact integer additions are regrouped, with no change to rounded operations.

7. The unconditional theorem `R02_OriginActiveBalance` gives
k0 + (List.ofFn R).sum < (List.ofFn L).sum
for exactly these raw scalar quantities and reconstruction expressions.
Subtract the right side and use integer associativity and commutativity to get
k0 - (List.ofFn L).sum + (List.ofFn R).sum < 0. Step 6 identifies this with
the required expression. Both arithmetic children still require proofs checked
by Lean; no external result or child conclusion is added as a hypothesis here.

Edge cases: the cutoff boundary is inclusive at b_i = 960*S, whereas the active
range is strict. The index boundaries 17/18 and 23/24 are certified by the regime
theorem. If d_i = 0 the displayed nonnegative branch gives a zero term, although
the fixed-data regimes exclude equality b_i = a0. Signed exponents are added to
960 before conversion to Nat. Both min/max arguments are retained, so no unproved
endpoint ordering is assumed. k0 occurs once, and no reflected factor of two or
outer scaled-unit multiplication is included. A zero total would not meet the
strict conclusion. This named theorem is the module's only proof placeholder.
-/
theorem origin_scalar_upper_negative :
    let S : ℤ := scale
    let M : ℤ := WitnessData.aRaw.1
    let a0 : ℤ := M * (2 : ℤ) ^ (852 : ℕ)
    let k0 : ℤ := M * (2 : ℤ) ^ (492 : ℕ)
    let c : Fin 49 → ℤ := fun i ↦
      (WitnessData.pairRaw i).1.1 *
        (2 : ℤ) ^ ((WitnessData.pairRaw i).1.2 + 960).toNat
    let b : Fin 49 → ℤ := fun i ↦
      (WitnessData.pairRaw i).2.1 *
        (2 : ℤ) ^ ((WitnessData.pairRaw i).2.2 + 960).toNat
    let E : Fin 49 → ScaledInterval := fun i ↦ IntervalProgram.expAt (-(b i))
    let p : Fin 49 → ℤ := fun i ↦ (c i * min (E i).1 (E i).2) / S
    let q : Fin 49 → ℤ := fun i ↦ IntervalProgram.ceilDiv (c i * max (E i).1 (E i).2) S
    let d : Fin 49 → ℤ := fun i ↦ a0 - b i
    let h : Fin 49 → ℤ := fun i ↦
      IntervalProgram.ceilDiv ((if 0 ≤ d i then q i else p i) * d i) S
    k0 + (List.ofFn (fun i : Fin 49 ↦ h i)).sum < 0 := by
  let S : ℤ := scale
  let M : ℤ := WitnessData.aRaw.1
  let a0 : ℤ := M * (2 : ℤ) ^ (852 : ℕ)
  let k0 : ℤ := M * (2 : ℤ) ^ (492 : ℕ)
  let c : Fin 49 → ℤ := fun i ↦
    (WitnessData.pairRaw i).1.1 * (2 : ℤ) ^ ((WitnessData.pairRaw i).1.2 + 960).toNat
  let b : Fin 49 → ℤ := fun i ↦
    (WitnessData.pairRaw i).2.1 * (2 : ℤ) ^ ((WitnessData.pairRaw i).2.2 + 960).toNat
  let E : Fin 49 → ScaledInterval := fun i ↦ IntervalProgram.expAt (-(b i))
  let p : Fin 49 → ℤ := fun i ↦ (c i * min (E i).1 (E i).2) / S
  let q : Fin 49 → ℤ := fun i ↦ IntervalProgram.ceilDiv (c i * max (E i).1 (E i).2) S
  let d : Fin 49 → ℤ := fun i ↦ a0 - b i
  let h : Fin 49 → ℤ := fun i ↦
    IntervalProgram.ceilDiv ((if 0 ≤ d i then q i else p i) * d i) S
  change k0 + (List.ofFn h).sum < 0
  have regimes : ∀ i : Fin 49, 0 < b i ∧
      (if i.val < 18 then 960 * S ≤ b i else b i < 960 * S) ∧
      (if i.val < 24 then a0 < b i else b i < a0) := origin_index_regimes
  let u : Fin 49 → ℕ := fun i ↦ (b i).toNat
  let X : Fin 49 → ScaledInterval := fun i ↦
    IntervalProgram.reducedTaylorInterval (u i) (IntervalProgram.reductionDenominator (u i))
  let F : Fin 49 → ScaledInterval := fun i ↦
    IntervalProgram.squareIterate (IntervalProgram.reductionSteps (u i))
      (IntervalProgram.reciprocal (X i))
  let pF : Fin 49 → ℤ := fun i ↦ (c i * min (F i).1 (F i).2) / S
  let qF : Fin 49 → ℤ := fun i ↦ IntervalProgram.ceilDiv (c i * max (F i).1 (F i).2) S
  let iMinus : Fin 6 → Fin 49 := fun j ↦ ⟨18 + j.val, by omega⟩
  let iPlus : Fin 25 → Fin 49 := fun j ↦ ⟨24 + j.val, by omega⟩
  let L : Fin 6 → ℤ := fun j ↦ (pF (iMinus j) * (b (iMinus j) - a0)) / S
  let R : Fin 25 → ℤ := fun j ↦
    IntervalProgram.ceilDiv (qF (iPlus j) * (a0 - b (iPlus j))) S
  have balance : k0 + (List.ofFn R).sum < (List.ofFn L).sum := origin_active_balance
  have cutoff (i : Fin 49) (hi : i.val < 18) : h i = 0 := by
    have hb := (regimes i).1
    have hc : 960 * S ≤ b i := by simpa only [ite_eq_left hi] using (regimes i).2.1
    have hi24 : i.val < 24 := by omega
    have ha : a0 < b i := by simpa only [ite_eq_left hi24] using (regimes i).2.2
    have he : E i = (0, 1) := by
      change IntervalProgram.expAt (-b i) = (0, 1)
      rw [IntervalProgram.expAt, ite_eq_right (neg_ne_zero.mpr (ne_of_gt hb))]
      have hc' : -b i ≤ -(bits : ℤ) * scale := by
        change -b i ≤ -(960 : ℤ) * S
        simpa only [neg_mul, neg_le_neg_iff] using hc
      rw [ite_eq_left hc']
    have hd : ¬ 0 ≤ d i := by change ¬ 0 ≤ a0 - b i; omega
    dsimp only [h]
    rw [ite_eq_right hd]
    dsimp only [p]
    rw [he]
    simp only [min_eq_left (show (0 : ℤ) ≤ 1 by omega), mul_zero, zero_mul, Int.zero_ediv,
      IntervalProgram.ceilDiv, neg_zero]
  have active (i : Fin 49) (hi : 18 ≤ i.val) : E i = F i := by
    have hb := (regimes i).1
    have hc : b i < 960 * S := by
      simpa only [ite_eq_right (show ¬ i.val < 18 by omega)] using (regimes i).2.1
    have hc' : ¬ -b i ≤ -(bits : ℤ) * scale := by
      change ¬ -b i ≤ -(960 : ℤ) * S
      simpa only [neg_mul, neg_le_neg_iff, not_le] using hc
    have hn : -b i < 0 := neg_neg_of_pos hb
    have hu : (-b i).natAbs = (b i).toNat := by omega
    change IntervalProgram.expAt (-b i) = F i
    rw [IntervalProgram.expAt, ite_eq_right (ne_of_lt hn), ite_eq_right hc']
    simp only [hu, ite_eq_left hn]
    rfl
  have minus (j : Fin 6) : h (iMinus j) = -L j := by
    have hi : (iMinus j).val < 24 := by dsimp only [iMinus]; omega
    have ha : a0 < b (iMinus j) := by
      simpa only [ite_eq_left hi] using (regimes (iMinus j)).2.2
    have hd : ¬ 0 ≤ d (iMinus j) := by change ¬ 0 ≤ a0 - b (iMinus j); omega
    have he := active (iMinus j) (by dsimp only [iMinus]; omega)
    have hp : p (iMinus j) = pF (iMinus j) := by
      dsimp only [p, pF]
      rw [he]
    dsimp only [h]
    rw [ite_eq_right hd, hp]
    dsimp only [d, L, IntervalProgram.ceilDiv]
    rw [← mul_neg, neg_sub]
  have plus (j : Fin 25) : h (iPlus j) = R j := by
    have hi : ¬ (iPlus j).val < 24 := by dsimp only [iPlus]; omega
    have ha : b (iPlus j) < a0 := by
      simpa only [ite_eq_right hi] using (regimes (iPlus j)).2.2
    have hd : 0 ≤ d (iPlus j) := by change 0 ≤ a0 - b (iPlus j); omega
    have he := active (iPlus j) (by dsimp only [iPlus]; omega)
    have hq : q (iPlus j) = qF (iPlus j) := by
      dsimp only [q, qF]
      rw [he]
    dsimp only [h]
    rw [ite_eq_left hd, hq]
  have hs : (List.ofFn h).sum = -(List.ofFn L).sum + (List.ofFn R).sum := by
    simp only [List.sum_ofFn]
    rw [Fin.sum_univ_add (a := 24) (b := 25), Fin.sum_univ_add (a := 18) (b := 6)]
    have hzero : (∑ j : Fin 18, h ((j.castAdd 6).castAdd 25)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact cutoff _ j.isLt
    have hminus : (∑ j : Fin 6, h ((Fin.natAdd 18 j).castAdd 25)) =
        -(∑ j : Fin 6, L j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact minus j
    have hplus : (∑ j : Fin 25, h (Fin.natAdd 24 j)) = ∑ j : Fin 25, R j := by
      apply Finset.sum_congr rfl
      intro j _
      exact plus j
    rw [hzero, hminus, hplus, zero_add]
  rw [hs]
  omega

end Hilbert16.Certificate
