import Paper.Certificate.TemplateProgram
import Paper.Certificate.BracketDerivativeResidueMargins
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Whole-bracket derivative alignment for the fixed witness

Source: `literature/source/verify_template.py`, lines 99–112 and 123–125, with literal
inputs from `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketDerivativeAlignment`. The independent 960-bit witness is authorized
in `coord/PROOF_ROUTE.md`.

This module states the exact integer comparisons needed for the derivative sign to match
the right endpoint's value sign. The condition selecting the branch is computed from the
existing right-endpoint evaluator outputs. It is part of the conclusion, not an assumption.
The proof is postponed to stage 3; the finite comparisons in
`R02_BracketDerivativeResidueMargins` remain a separate open obligation.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- The whole-hull derivative outputs have the orientation selected by the right value output.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, exact addition
lines 31–32, four-corner multiplication lines 43–45, `evaluate_f`/`evaluate_h` lines
99–112, and derivative/right-sign tests lines 123–125. The fixed data are in
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_BracketDerivativeAlignment`.

Proof. Fix k in Fin 183, L = `leftInterval k`, U = `rightInterval k`, and
W = (L.low, U.high). Write Wminus = `IntervalProgram.neg W` = (-W.high, -W.low).
Abbreviate A = `aInterval`, G = `gammaInterval`, C = `coefficientInterval`, and
B = `exponentInterval`. Let E(Z,d) = `evalF 49 A G C B Z d`, P = E(U,false),
Q = E(`IntervalProgram.neg U`,false), J = E(W,true), and K = E(Wminus,true).
All are the original integer program's outputs. Put S = `scale` = 2^960. This is
positive, since 2^0 = 1 is positive and multiplication by 2 preserves positivity.

For Z equal to W or Wminus, let e_Z = `IntervalProgram.expInterval Z`,
t_i(Z) = `IntervalProgram.mul (B i) e_Z`, and
q_i(Z) = mul (mul (C i) (expInterval (neg (t_i(Z))))) (sub A (t_i(Z))),
where mul, expInterval, neg, and sub are precisely the `IntervalProgram` operations.
The derivative initializer is I = mul G A. Define
T_Z.low = I.low + (List.ofFn (fun i : Fin 49 => (q_i(Z)).low)).sum and
T_Z.high = I.high + (List.ofFn (fun i : Fin 49 => (q_i(Z)).high)).sum.
Both sums are integer sums of already rounded term endpoints.

The derivative-mode fold is exactly T_Z. To prove this, write the coefficient list as
the map i -> (C i, B i) of `List.ofFn (fun i : Fin 49 => i)`; both lists have the same
length and indexed entries. Unfolding foldl on nil and cons changes this into the index
fold that adds q_i(Z). More generally, for any index list l and initial pair X, this
fold returns (X.low + sum of the low endpoints in l, X.high + sum of the high endpoints
in l). Induct on l. The empty list returns X and the sums are zero. For i::l, the first
update adds q_i(Z) componentwise; apply the induction hypothesis to the tail with that
new initial pair and use associativity and sum_cons. At the full list, mapping either
endpoint function across the index list gives its List.ofFn list. Taking X = I proves
the claim. No rounded multiplication is moved or reassociated in this identity.

Let V_Z = expInterval (mul A Z). The final evalF operation is mul T_Z V_Z.
Form its four integer products a_Z = T_Z.low * V_Z.low, b_Z = T_Z.low * V_Z.high,
d_Z = T_Z.high * V_Z.low, and e_Z' = T_Z.high * V_Z.high. Put
m_Z = min (min a_Z b_Z) (min d_Z e_Z') and
M_Z = max (max a_Z b_Z) (max d_Z e_Z'). The source multiplication returns
(m_Z / S, ceilDiv M_Z S). In particular,
J.low = m_W / S, K.low = m_Wminus / S,
J.high = ceilDiv M_W S, and K.high = ceilDiv M_Wminus S.
Every corner product is retained; no orderedness or sign hypothesis is used.

For any integer n, write r(n) = n % S for its Euclidean remainder. The identity
n = S * (n / S) + r(n) gives S * (n / S) = n - r(n), including negative n.
Apply the same identity to -n and use ceilDiv n S = -((-n) / S) to obtain
S * ceilDiv n S = n + r(-n). Hence, by distributivity and the preceding endpoint
formulas, Dlo = m_W + m_Wminus - (r(m_W) + r(m_Wminus)) equals
S * (J.low + K.low), while Dhi = M_W + M_Wminus + r(-M_W) + r(-M_Wminus)
equals S * (J.high + K.high). Both individual rounding residues are kept.

Apply `R02_BracketDerivativeResidueMargins` at k. Its branch condition is exactly
Q.high < P.low, using the same value-mode calls as this statement. When it holds,
the child gives Dlo > 0, so S * (J.low + K.low) > 0. Since S > 0, the lower endpoint
sum is positive. When the condition fails, the child gives Dlo <= 0 and Dhi < 0.
The two equalities and positive scaling give J.low + K.low <= 0 and
J.high + K.high < 0. Multiplication by a positive integer reflects each of these
comparisons: a nonpositive factor cannot have positive product, a positive factor
cannot have nonpositive product, and a nonnegative factor cannot have negative product.

This proves both branches for arbitrary k. The finite margin theorem must itself be
proved by kernel-checked arithmetic; it is not an added hypothesis. No real enclosure,
successful external run, right-value sign theorem, or root-count result is assumed.

Edge cases: the derivative input is the entire outward hull and its reflected interval,
not a midpoint or two endpoint calls. At Q.high = P.low the else branch is required.
Its nonpositive-lower condition is retained because strictSign tests positivity first.
A zero endpoint at a strict boundary does not suffice. Signed Euclidean residues and
the remainder of the negated upper numerator are essential: for scale 4, lower
numerators 1 and 1 give floor-sum zero, while upper numerators -1 and -1 give
ceiling-sum zero, despite the strict signs of their unrounded sums. This module's only
placeholder is this named theorem; no fixed numerical sign is claimed as already checked.
-/
theorem bracket_derivative_alignment :
    ∀ k : Fin 183,
      let L := leftInterval k
      let U := rightInterval k
      let W : ScaledInterval := (L.1, U.2)
      let E := evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
      let P := E U false
      let Q := E (IntervalProgram.neg U) false
      let J := E W true
      let K := E (IntervalProgram.neg W) true
      if Q.2 < P.1 then 0 < J.1 + K.1 else J.1 + K.1 ≤ 0 ∧ J.2 + K.2 < 0 := by
  intro k
  let A := aInterval
  let G := gammaInterval
  let C := coefficientInterval
  let B := exponentInterval
  let I := IntervalProgram.mul G A
  let W : ScaledInterval := ((leftInterval k).1, (rightInterval k).2)
  let E := evalF 49 A G C B
  let term := fun (Z : ScaledInterval) (p : ScaledInterval × ScaledInterval) ↦
    let t := IntervalProgram.mul p.2 (IntervalProgram.expInterval Z)
    IntervalProgram.mul
      (IntervalProgram.mul p.1 (IntervalProgram.expInterval (IntervalProgram.neg t)))
      (IntervalProgram.sub A t)
  let T := fun Z ↦
    (I.1 + (List.ofFn (fun i : Fin 49 ↦ (term Z (C i, B i)).1)).sum,
     I.2 + (List.ofFn (fun i : Fin 49 ↦ (term Z (C i, B i)).2)).sum)
  let V := fun Z ↦ IntervalProgram.expInterval (IntervalProgram.mul A Z)
  let m := fun Z ↦ min (min ((T Z).1 * (V Z).1) ((T Z).1 * (V Z).2))
    (min ((T Z).2 * (V Z).1) ((T Z).2 * (V Z).2))
  let M := fun Z ↦ max (max ((T Z).1 * (V Z).1) ((T Z).1 * (V Z).2))
    (max ((T Z).2 * (V Z).1) ((T Z).2 * (V Z).2))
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
        (fun total p ↦ IntervalProgram.add total (term Z p)) I = T Z := by
    simpa only [List.map_ofFn, Function.comp_def] using
      hfold Z (List.ofFn (fun i : Fin 49 ↦ (C i, B i))) I
  have hE (Z : ScaledInterval) :
      E Z true = (m Z / scale, IntervalProgram.ceilDiv (M Z) scale) := by
    change evalF 49 A G C B Z true = _
    unfold evalF
    simp only [↓reduceIte]
    change IntervalProgram.mul
      ((List.ofFn (fun i : Fin 49 ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term Z p)) I) (V Z) = _
    rw [htotal]
    rfl
  have hfloor (n : ℤ) : scale * (n / scale) = n - Int.emod n scale :=
    eq_sub_of_add_eq (Int.mul_ediv_add_emod n scale)
  have hceil (n : ℤ) : scale * IntervalProgram.ceilDiv n scale = n + Int.emod (-n) scale := by
    rw [IntervalProgram.ceilDiv, mul_neg, hfloor]
    ring
  have hlo : scale * ((E W true).1 + (E (IntervalProgram.neg W) true).1) =
      m W + m (IntervalProgram.neg W) -
        (Int.emod (m W) scale + Int.emod (m (IntervalProgram.neg W)) scale) := by
    rw [hE W, hE (IntervalProgram.neg W), mul_add, hfloor, hfloor]
    ring
  have hhi : scale * ((E W true).2 + (E (IntervalProgram.neg W) true).2) =
      M W + M (IntervalProgram.neg W) +
        Int.emod (-(M W)) scale + Int.emod (-(M (IntervalProgram.neg W))) scale := by
    rw [hE W, hE (IntervalProgram.neg W), mul_add, hceil, hceil]
    ring
  have hmargin :
      if (E (IntervalProgram.neg (rightInterval k)) false).2 <
          (E (rightInterval k) false).1 then
        0 < m W + m (IntervalProgram.neg W) -
          (Int.emod (m W) scale + Int.emod (m (IntervalProgram.neg W)) scale)
      else
        m W + m (IntervalProgram.neg W) -
          (Int.emod (m W) scale + Int.emod (m (IntervalProgram.neg W)) scale) ≤ 0 ∧
        M W + M (IntervalProgram.neg W) +
          Int.emod (-(M W)) scale + Int.emod (-(M (IntervalProgram.neg W))) scale < 0 := by
    set_option maxRecDepth 2048 in
      exact bracket_derivative_residue_margins k
  rw [← hlo, ← hhi] at hmargin
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) _
  change if (E (IntervalProgram.neg (rightInterval k)) false).2 <
      (E (rightInterval k) false).1 then
    0 < (E W true).1 + (E (IntervalProgram.neg W) true).1 else
    (E W true).1 + (E (IntervalProgram.neg W) true).1 ≤ 0 ∧
      (E W true).2 + (E (IntervalProgram.neg W) true).2 < 0
  split at hmargin
  · rename_i hc
    rw [ite_eq_left hc]
    exact (mul_pos_iff_of_pos_left hS).mp hmargin
  · rename_i hc
    rw [ite_eq_right hc]
    constructor
    · exact (mul_le_mul_iff_right₀ hS).mp (by simpa only [mul_zero] using hmargin.1)
    · exact (mul_lt_mul_iff_right₀ hS).mp (by simpa only [mul_zero] using hmargin.2)

end Hilbert16.Certificate
