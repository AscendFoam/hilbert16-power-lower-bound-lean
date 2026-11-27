import Paper.Certificate.TemplateProgram
import Paper.Certificate.BracketValueResidueMargins
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Endpoint value separation for the fixed witness

Source: `literature/source/verify_template.py`, lines 99–112 and 122–125, with fixed
inputs from `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketValueSeparation`. The independent 960-bit witness is authorized
in `coord/PROOF_ROUTE.md`.

This module states unconditional integer comparisons on the four original value-mode
evaluations at each bracket's endpoints and their reflected intervals. Both crossing
orientations are allowed. The nonpositive-lower guards retain the positive-first order
of `IntervalProgram.strictSign`, even without an interval-orderedness hypothesis.
The proof is postponed to stage 3; the fixed finite arithmetic remains the separate
obligation `R02_BracketValueResidueMargins`.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- The endpoint value intervals of every fixed bracket have opposite strict signs.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, exact addition
lines 31–32, four-corner multiplication lines 43–45, `strict_sign` lines 84–89,
value-mode `evaluate_f`/`evaluate_h` lines 99–112, and endpoint tests lines 122–125.
The fixed data are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketValueSeparation`.

Proof. Fix k in Fin 183. Put L = `leftInterval k`, U = `rightInterval k`,
A = `aInterval`, G = `gammaInterval`, C = `coefficientInterval`, and
B = `exponentInterval`. Write E(Z) = `evalF 49 A G C B Z false`.
For Z equal to L or U, set P_Z = E(Z) and Q_Z = E(`IntervalProgram.neg Z`).
All these are the existing integer outputs, not newly chosen data. The scale
S = `scale` = 2^960 is positive: 2^0 = 1 > 0 and multiplication by 2 preserves
positivity. Below, mul, neg, expInterval, and ceilDiv denote the original
`IntervalProgram` operations, including neg Z = (-Z.high, -Z.low).

For each of the four inputs Z = L, neg L, U, neg U, set e_Z = expInterval Z,
t_i(Z) = mul (B i) e_Z, and q_i(Z) = mul (C i) (expInterval (neg (t_i(Z)))).
Let T_Z.low = G.low + (List.ofFn (fun i : Fin 49 => (q_i(Z)).low)).sum and
T_Z.high = G.high + (List.ofFn (fun i : Fin 49 => (q_i(Z)).high)).sum.
These are integer sums of already rounded term endpoints; the initializer is G.

The value-mode fold in evalF is exactly T_Z. Indeed, the coefficient list is the
map i -> (C i, B i) of `List.ofFn (fun i : Fin 49 => i)`, by equality of indexed
entries. Unfolding foldl on nil and cons replaces this fold by the index-list fold
adding q_i(Z). For any index list l and initial pair X, that fold returns the pair
whose endpoints are X.low plus the sum of the low endpoints over l, and X.high
plus the sum of the high endpoints over l. Induct on l, generalizing X. For nil,
the fold returns X and the sums vanish. For i::l, the first update adds q_i(Z)
componentwise; apply the induction hypothesis to the tail with this new initial
pair and use associativity and sum_cons. Mapping the endpoint functions across
the full index list gives the two List.ofFn sums. Taking X = G proves the claim.
No rounded multiplication is commuted or reassociated.

Set V_Z = expInterval (mul A Z). Form the four integer products
p00 = T_Z.low * V_Z.low, p01 = T_Z.low * V_Z.high,
p10 = T_Z.high * V_Z.low, and p11 = T_Z.high * V_Z.high.
Put m_Z = min (min p00 p01) (min p10 p11) and
M_Z = max (max p00 p01) (max p10 p11). The last operation of evalF is mul T_Z V_Z,
so unfolding just this multiplication gives E(Z).low = m_Z / S and
E(Z).high = ceilDiv M_Z S. All four corner products remain explicit; these
identities need neither ordered endpoints nor assumptions about coefficient signs.

For any integer n write r(n) = n % S, its Euclidean remainder. The identity
n = (n / S) * S + r(n) gives S * (n / S) = n - r(n).
Apply this identity to -n and use ceilDiv n S = -((-n) / S) to obtain
S * ceilDiv n S = n + r(-n). Thus lo_Z = m_Z - r(m_Z) equals S * E(Z).low,
and hi_Z = M_Z + r(-M_Z) equals S * E(Z).high, for each of the four inputs.
This includes negative numerators and numerators divisible by S.

For Z equal to L or U define dLo(Z) = lo_Z - hi_(neg Z) and
dHi(Z) = hi_Z - lo_(neg Z). Substitution and distributivity give
dLo(Z) = S * (P_Z.low - Q_Z.high) and
dHi(Z) = S * (P_Z.high - Q_Z.low).
Since S > 0, positive multiplication reflects signs. Consequently dLo(Z) > 0
is equivalent to Q_Z.high < P_Z.low, dLo(Z) <= 0 is equivalent to
P_Z.low <= Q_Z.high, and dHi(Z) < 0 is equivalent to P_Z.high < Q_Z.low.

Apply `R02_BracketValueResidueMargins` at k. If dLo(U) > 0, its first branch
gives dLo(L) <= 0 and dHi(L) < 0. The preceding equivalences give
P_L.low <= Q_L.high, P_L.high < Q_L.low, and Q_U.high < P_U.low.
These are the three conjuncts of the first alternative. If dLo(U) > 0 fails,
linear order gives dLo(U) <= 0, while the child's second branch gives
dLo(L) > 0 and dHi(U) < 0. Hence Q_L.high < P_L.low,
P_U.low <= Q_U.high, and P_U.high < Q_U.low, the second alternative.
The two cases exhaust the comparison with zero. Since k was arbitrary, the
universal conclusion follows without any uniform orientation or parity assumption.
The child is an open theorem requiring kernel-checked finite arithmetic, not a
hypothesis added here. No real enclosure or successful external run is used.

Edge cases: a difference pairs a low endpoint with the reflected high endpoint
and vice versa. On the raw pair (1,-1), strictSign returns some 1, so every
negative branch needs its nonpositive-lower guard as well as a negative upper
endpoint. Equality Q_U.high = P_U.low excludes the first alternative but still
requires P_U.high < Q_U.low in the second. An ordered interval merely touching
zero fails the strict test. The residue corrections cannot be dropped: at scale
4, raw numerator difference 3-2 is positive but its lower-minus-upper rounded
numerator is (3-3)-(2+2) = -4; similarly 2-3 is negative but its upper-minus-lower
rounded numerator is (2+2)-(3-3) = 4. For negative n, Euclidean rather than
truncation-toward-zero division is essential. No derivative check is asserted.
-/
theorem bracket_value_separation :
    ∀ k : Fin 183,
      let L := leftInterval k
      let U := rightInterval k
      let E := evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
      let PL := E L false
      let QL := E (IntervalProgram.neg L) false
      let PU := E U false
      let QU := E (IntervalProgram.neg U) false
      (PL.1 ≤ QL.2 ∧ PL.2 < QL.1 ∧ QU.2 < PU.1) ∨
        (QL.2 < PL.1 ∧ PU.1 ≤ QU.2 ∧ PU.2 < QU.1) := by
  intro k
  let A := aInterval
  let G := gammaInterval
  let C := coefficientInterval
  let B := exponentInterval
  let L := leftInterval k
  let U := rightInterval k
  let E := evalF 49 A G C B
  let term := fun (Z : ScaledInterval) (p : ScaledInterval × ScaledInterval) ↦
    IntervalProgram.mul p.1 (IntervalProgram.expInterval
      (IntervalProgram.neg (IntervalProgram.mul p.2 (IntervalProgram.expInterval Z))))
  let T := fun Z ↦
    (G.1 + (List.ofFn (fun i : Fin 49 ↦ (term Z (C i, B i)).1)).sum,
     G.2 + (List.ofFn (fun i : Fin 49 ↦ (term Z (C i, B i)).2)).sum)
  let V := fun Z ↦ IntervalProgram.expInterval (IntervalProgram.mul A Z)
  let m := fun Z ↦ min (min ((T Z).1 * (V Z).1) ((T Z).1 * (V Z).2))
    (min ((T Z).2 * (V Z).1) ((T Z).2 * (V Z).2))
  let M := fun Z ↦ max (max ((T Z).1 * (V Z).1) ((T Z).1 * (V Z).2))
    (max ((T Z).2 * (V Z).1) ((T Z).2 * (V Z).2))
  let dLo := fun Z ↦ (m Z - Int.emod (m Z) scale) -
    (M (IntervalProgram.neg Z) + Int.emod (-(M (IntervalProgram.neg Z))) scale)
  let dHi := fun Z ↦ (M Z + Int.emod (-(M Z)) scale) -
    (m (IntervalProgram.neg Z) - Int.emod (m (IntervalProgram.neg Z)) scale)
  have hfold (Z : ScaledInterval) (l : List (ScaledInterval × ScaledInterval))
      (J : ScaledInterval) :
      l.foldl (fun total p ↦ IntervalProgram.add total (term Z p)) J =
        (J.1 + (l.map (fun p ↦ (term Z p).1)).sum,
         J.2 + (l.map (fun p ↦ (term Z p).2)).sum) := by
    induction l generalizing J with
    | nil => simp
    | cons p l ih =>
        simpa only [List.foldl_cons, List.map_cons, List.sum_cons,
          IntervalProgram.add, add_assoc] using ih (IntervalProgram.add J (term Z p))
  have htotal (Z : ScaledInterval) :
      (List.ofFn (fun i : Fin 49 ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term Z p)) G = T Z := by
    simpa only [List.map_ofFn, Function.comp_def] using
      hfold Z (List.ofFn (fun i : Fin 49 ↦ (C i, B i))) G
  have hE (Z : ScaledInterval) :
      E Z false = (m Z / scale, IntervalProgram.ceilDiv (M Z) scale) := by
    change evalF 49 A G C B Z false = _
    unfold evalF
    simp only [Bool.false_eq_true, ↓reduceIte]
    change IntervalProgram.mul
      ((List.ofFn (fun i : Fin 49 ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term Z p)) G) (V Z) = _
    rw [htotal]
    rfl
  have hfloor (n : ℤ) : scale * (n / scale) = n - Int.emod n scale :=
    eq_sub_of_add_eq (Int.mul_ediv_add_emod n scale)
  have hceil (n : ℤ) : scale * IntervalProgram.ceilDiv n scale =
      n + Int.emod (-n) scale := by
    rw [IntervalProgram.ceilDiv, mul_neg, hfloor]
    ring
  have hlo (Z : ScaledInterval) :
      scale * ((E Z false).1 - (E (IntervalProgram.neg Z) false).2) = dLo Z := by
    rw [hE Z, hE (IntervalProgram.neg Z), mul_sub, hfloor, hceil]
  have hhi (Z : ScaledInterval) :
      scale * ((E Z false).2 - (E (IntervalProgram.neg Z) false).1) = dHi Z := by
    rw [hE Z, hE (IntervalProgram.neg Z), mul_sub, hceil, hfloor]
  have hmargin : if 0 < dLo U then dLo L ≤ 0 ∧ dHi L < 0
      else 0 < dLo L ∧ dHi U < 0 := by
    set_option maxRecDepth 2048 in
      exact bracket_value_residue_margins k
  rw [← hlo U, ← hlo L, ← hhi L, ← hhi U] at hmargin
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) _
  have hpos (x y : ℤ) : 0 < scale * (x - y) ↔ y < x := by
    rw [mul_pos_iff_of_pos_left hS, sub_pos]
  have hle (x y : ℤ) : scale * (x - y) ≤ 0 ↔ x ≤ y := by
    rw [← mul_zero scale, mul_le_mul_iff_right₀ hS, sub_nonpos]
  have hneg (x y : ℤ) : scale * (x - y) < 0 ↔ x < y := by
    rw [← mul_zero scale, mul_lt_mul_iff_right₀ hS, sub_neg]
  simp only [hpos, hle, hneg] at hmargin
  change ((E L false).1 ≤ (E (IntervalProgram.neg L) false).2 ∧
      (E L false).2 < (E (IntervalProgram.neg L) false).1 ∧
      (E (IntervalProgram.neg U) false).2 < (E U false).1) ∨
    ((E (IntervalProgram.neg L) false).2 < (E L false).1 ∧
      (E U false).1 ≤ (E (IntervalProgram.neg U) false).2 ∧
      (E U false).2 < (E (IntervalProgram.neg U) false).1)
  split at hmargin
  · rename_i hc
    exact Or.inl ⟨hmargin.1, hmargin.2, hc⟩
  · rename_i hc
    exact Or.inr ⟨hmargin.1, le_of_not_gt hc, hmargin.2⟩

end Hilbert16.Certificate
