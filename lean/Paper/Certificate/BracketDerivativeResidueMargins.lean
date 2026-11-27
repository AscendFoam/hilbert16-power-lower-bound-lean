import Paper.Certificate.TemplateProgram
import Paper.Certificate.BracketDerivativeNumeratorMargins

/-!
# Residue-corrected whole-bracket derivative margins

Source: `literature/source/verify_template.py`, lines 17–18, 31–45, 99–112 and 123–125;
literal inputs: `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketDerivativeResidueMargins`.

This module states the fixed integer margins after expanding the derivative accumulator
and clearing its final directed divisions. Both reflected rounding corrections remain
explicit. All inner operations use the existing 960-bit program, and the branch condition
uses its actual right-endpoint value-mode outputs. No certificate acceptance or real-sign
hypothesis is added. The proof is postponed to stage 3; the stronger finite comparisons in
`R02_BracketDerivativeNumeratorMargins` remain a separate open obligation.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- The exact residue-corrected derivative margins have the right endpoint's orientation.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, exact addition
lines 31–32, four-corner multiplication lines 43–45, `evaluate_f`/`evaluate_h` lines
99–112, and the whole-hull derivative/right-sign tests lines 123–125. Literal inputs:
`literature/source/hilbert16_367_roots.json`. DAG node:
`R02_BracketDerivativeResidueMargins`.

Proof in six steps, using the local expressions in the statement without changing them.

1. Fix k in Fin 183. The interval W is (L.low, U.high), and Wminus is its complete
reflection (-W.high, -W.low). P and Q are the original value-mode outputs at U and
its reflection. The expressions e, t, q, T and V retain every inner rounded operation;
T sums the already rounded term endpoints with initializer I = mul G A. In particular,
no rounded multiplication is distributed over this sum or reassociated. The integer
S = scale = 2^960 is positive: 2^0 = 1 > 0 and multiplying by 2 preserves positivity.
Write aSum = m W + m Wminus and bSum = M W + M Wminus.

2. For every signed integer n, Euclidean division by positive S gives
0 <= r n < S, using Int.emod_nonneg and Int.emod_lt_of_pos. Apply this separately
at m W, m Wminus, -(M W), and -(M Wminus). Hence
Rlo = r (m W) + r (m Wminus) and Rhi = r (-(M W)) + r (-(M Wminus))
both satisfy 0 <= Rlo < 2*S and 0 <= Rhi < 2*S. The displayed margins are exactly
Dlo = aSum - Rlo and Dhi = bSum + Rhi. These bounds retain both individual
corrections, including the negative arguments in the upper corrections.

3. For either reflected input Z, the four arbitrary integer products satisfy
m Z = min (min (a Z) (b Z)) (min (d Z) (eprod Z))
    <= min (a Z) (b Z) <= a Z <= max (a Z) (b Z)
    <= max (max (a Z) (b Z)) (max (d Z) (eprod Z)) = M Z.
Each inequality is min_le_left or le_max_left. Add the chains for W and Wminus
to obtain aSum <= bSum. No order or sign assumptions on the input pairs are used.

4. Suppose Q.high < P.low. The positive branch of the unconditional theorem
`R02_BracketDerivativeNumeratorMargins`, at exactly this k and these expressions,
gives 2*S <= aSum. Thus Rlo < 2*S <= aSum, and Dlo = aSum - Rlo > 0.
Equality at the sufficient reserve threshold is allowed because Rlo < 2*S is strict.

5. Suppose Q.high < P.low is false. The same child's negative branch gives
bSum <= -(2*S). Hence Dhi = bSum + Rhi < bSum + 2*S <= 0.
Moreover, Dlo = aSum - Rlo <= aSum <= bSum <= -(2*S) < 0, using Rlo >= 0
and S > 0. In particular Dlo <= 0, yielding both required negative-branch claims.
This proves the nonpositive-lower guard without assuming ordered output endpoints.
The equality Q.high = P.low is included in this branch.

6. Split on the actual comparison Q.high < P.low and use steps 4 and 5. Since k
was arbitrary, quantify over all Fin 183. The child is an open proof obligation,
not an extra hypothesis of this theorem. Its fixed-data comparisons require their own
kernel-checked proof connecting every value to the original program. A Python output,
candidate integer table, analytic enclosure or downstream acceptance is not a premise.

Edge cases: the derivative terms use the whole hull and its reflection, not endpoint
samples. Negative numerators use nonnegative Euclidean remainders; for S=4, (-1)%S=3.
For lower numerators 1 and 1 at S=4 the positive raw sum has corrected margin zero;
for upper numerators -1 and -1 the negative raw sum also has corrected margin zero.
Thus neither correction can be dropped. Divisible numerators have remainder zero.
The child reserve is sufficient, not necessary: lower numerators 4 and 0 at S=4
have Dlo=4>0 but sum 4<2*S, and upper numerators -4 and 0 have Dhi=-4<0 but
sum -4>-(2*S). The original conclusion here is not strengthened to those reserves.
This named theorem is the module's only proof placeholder.
-/
theorem bracket_derivative_residue_margins :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let I := IntervalProgram.mul G A
      let L := leftInterval k
      let U := rightInterval k
      let W : ScaledInterval := (L.1, U.2)
      let Wminus := IntervalProgram.neg W
      let P := evalF 49 A G C B U false
      let Q := evalF 49 A G C B (IntervalProgram.neg U) false
      let e : ScaledInterval → ScaledInterval := fun Z ↦ IntervalProgram.expInterval Z
      let t : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (B i) (e Z)
      let q : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul
          (IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t Z i))))
          (IntervalProgram.sub A (t Z i))
      let T : ScaledInterval → ScaledInterval := fun Z ↦
        (I.1 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).1)).sum,
         I.2 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).2)).sum)
      let V : ScaledInterval → ScaledInterval := fun Z ↦
        IntervalProgram.expInterval (IntervalProgram.mul A Z)
      let a : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).1
      let b : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).2
      let d : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).1
      let eprod : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).2
      let m : ScaledInterval → ℤ := fun Z ↦ min (min (a Z) (b Z)) (min (d Z) (eprod Z))
      let M : ScaledInterval → ℤ := fun Z ↦ max (max (a Z) (b Z)) (max (d Z) (eprod Z))
      let r : ℤ → ℤ := fun n ↦ Int.emod n S
      let Dlo := m W + m Wminus - (r (m W) + r (m Wminus))
      let Dhi := M W + M Wminus + r (-(M W)) + r (-(M Wminus))
      if Q.2 < P.1 then 0 < Dlo else Dlo ≤ 0 ∧ Dhi < 0 := by
  intro k S A G C B I L U W Wminus P Q e t q T V a b d eprod m M r Dlo Dhi
  have hS : 0 < S := pow_pos (by decide : (0 : ℤ) < 2) _
  have hr (n : ℤ) : 0 ≤ r n ∧ r n < S :=
    ⟨Int.emod_nonneg _ hS.ne', Int.emod_lt_of_pos _ hS⟩
  have hsum (x y : ℤ) : r x + r y < 2 * S := calc
    r x + r y < S + S := add_lt_add (hr x).2 (hr y).2
    _ = 2 * S := (two_mul S).symm
  have hminmax (Z : ScaledInterval) : m Z ≤ M Z := calc
    m Z ≤ min (a Z) (b Z) := min_le_left _ _
    _ ≤ a Z := min_le_left _ _
    _ ≤ max (a Z) (b Z) := le_max_left _ _
    _ ≤ M Z := le_max_left _ _
  have hmargin : if Q.2 < P.1 then 2 * S ≤ m W + m Wminus
      else M W + M Wminus ≤ -(2 * S) := by
    set_option maxRecDepth 2048 in
      exact bracket_derivative_numerator_margins k
  split at hmargin
  · rename_i hc
    rw [ite_eq_left hc]
    exact sub_pos.mpr (lt_of_lt_of_le (hsum (m W) (m Wminus)) hmargin)
  · rename_i hc
    rw [ite_eq_right hc]
    constructor
    · change m W + m Wminus - (r (m W) + r (m Wminus)) ≤ 0
      calc
        _ ≤ m W + m Wminus := sub_le_self _ (add_nonneg (hr _).1 (hr _).1)
        _ ≤ M W + M Wminus := add_le_add (hminmax W) (hminmax Wminus)
        _ ≤ -(2 * S) := hmargin
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (by decide : (0 : ℤ) ≤ 2) hS.le)
    · change M W + M Wminus + r (-(M W)) + r (-(M Wminus)) < 0
      calc
        _ = (M W + M Wminus) + (r (-(M W)) + r (-(M Wminus))) := add_assoc _ _ _
        _ < -(2 * S) + 2 * S :=
          add_lt_add_of_le_of_lt hmargin (hsum (-(M W)) (-(M Wminus)))
        _ = 0 := neg_add_cancel _

end Hilbert16.Certificate
