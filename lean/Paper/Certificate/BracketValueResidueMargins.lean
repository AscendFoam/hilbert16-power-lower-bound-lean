import Paper.Certificate.TemplateProgram
import Paper.Certificate.BracketValueNumeratorMargins

/-!
# Residue-corrected endpoint value margins

Source: `literature/source/verify_template.py`, lines 17–18, 31–45, 99–112 and 122–125;
literal inputs: `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketValueResidueMargins`.

This module states the exact integer margins for the four original value-mode inputs
L, neg L, U and neg U. The sums contain already rounded terms, and both separate
terminal residues remain in each reflected difference. The actual positive-right
comparison selects the branch; no sign table, accepted-certificate premise, real sign
or orderedness assumption is added. The stronger finite numerator margins remain the
open obligation `R02_BracketValueNumeratorMargins`. The proof is postponed to stage 3.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- The exact residue-corrected endpoint values have opposite strict signs.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, exact addition
lines 31–32, four-corner multiplication lines 43–45, value-mode `evaluate_f` and
`evaluate_h` lines 99–112, and endpoint sign tests lines 122–125. Fixed inputs:
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_BracketValueResidueMargins`.

Proof in eight steps, preserving the local expressions in the statement.

1. Fix k in Fin 183. Use exactly L, U, neg L and neg U, with reflection
neg Z = (-Z.high, -Z.low). The expressions e, t, q, T and V retain all original
inner rounded operations. The initializer in T is G, with no derivative factor.
The outer products multiply the entire T by V, without distributing or reassociating
rounded multiplication. S = scale = 2^960 is positive, since 2^0 = 1 > 0 and
multiplication by 2 preserves positivity.

2. Euclidean division by positive S gives 0 <= r n < S for every signed integer n,
using Int.emod_nonneg and Int.emod_lt_of_pos. For Z = L or U put
Rlo(Z) = r (m Z) + r (-(M (neg Z))) and
Rhi(Z) = r (-(M Z)) + r (m (neg Z)). Apply the bounds separately to all four
signed numerators. Adding gives 0 <= Rlo(Z) < 2*S and 0 <= Rhi(Z) < 2*S.
This retains both individual corrections, including the negative maximum arguments.

3. Put a_Z = m Z - M (neg Z) and b_Z = M Z - m (neg Z). Expanding only integer
addition and subtraction gives dLo Z = a_Z - Rlo(Z) and dHi Z = b_Z + Rhi(Z).
In particular, dLo subtracts the reflected upper endpoint and dHi subtracts the
reflected lower endpoint. These are exact identities, not real-exponential bounds.

4. For every one of the four inputs, min_le_left and le_max_left give
m Z <= min (p00 Z) (p01 Z) <= p00 Z <= max (p00 Z) (p01 Z) <= M Z.
Consequently b_Z - a_Z = (M Z - m Z) + (M (neg Z) - m (neg Z)) >= 0.
Together with step 2, this yields
dHi Z - dLo Z = (b_Z - a_Z) + Rhi(Z) + Rlo(Z) >= 0.
Thus dLo Z <= dHi Z, without assuming that any raw input pair is ordered.

5. If 2*S <= a_Z, then dLo Z = a_Z - Rlo(Z) > a_Z - 2*S >= 0.
If b_Z <= -(2*S), then dHi Z = b_Z + Rhi(Z) < b_Z + 2*S <= 0.
In the latter case step 4 also gives dLo Z <= dHi Z < 0, hence dLo Z <= 0.
The signs remain strict at equality in either sufficient reserve threshold.

6. Apply the unconditional theorem `R02_BracketValueNumeratorMargins` at this k.
Its first alternative is 2*S <= a_U and b_L <= -(2*S), so step 5 gives
dLo U > 0, dLo L <= 0 and dHi L < 0. Its second alternative is
2*S <= a_L and b_U <= -(2*S), so step 5 gives dLo L > 0, dHi U < 0
and dLo U <= 0. This child is the sole non-elementary proof input. It remains
an open finite arithmetic obligation, not an extra hypothesis of this theorem.

7. Split on the original comparison 0 < dLo U. In its positive case, the second
orientation from step 6 contradicts dLo U > 0; the first gives dLo L <= 0 and
dHi L < 0. If the comparison fails, the first orientation is impossible and the
second gives dLo L > 0 and dHi U < 0. The else case includes dLo U = 0;
no strict upper sign follows from this equality alone. The stronger child excludes
equality through the inequalities above, but this exclusion is not an assumption.

8. The cases prove the original conditional for arbitrary k, hence for all Fin 183.
No source operation, scale, index, residue, sign guard or conclusion has changed.
The child's 2*S reserves are an agent-written sufficient strengthening, not a claim
quoted from the source or a consequence of an external successful checker run.
Each actual fixed row must still be connected to the original integer program and
certified. In particular the derivative preparation report does not certify the
left-endpoint value-mode computations. No candidate table or downstream theorem is
used as a premise, and this statement does not assert whole-bracket derivative signs.

Edge cases: signed residues are Euclidean, so (-1)%4=3. At S=4, raw lower difference
3-2 is positive but (3-3)-(2+2)=-4; raw upper difference 2-3 is negative but
(2+2)-(3-3)=4. Thus neither correction can be omitted. A reserve of only S is
insufficient: m_Z=5 and M_negZ=1 give dLo=0 at S=4, and M_Z=1 and m_negZ=5
give dHi=0. A divisible numerator has zero residue. The sufficient 2*S reserve is
not necessary: at S=4, singleton numerator pairs U=4, neg U=0, L=0, neg L=4
give strict margins of magnitude 4 while failing that stronger reserve. The original
conclusion here is not strengthened. The positive-first strictSign on (1,-1) returns
some 1, so the negative branch's nonpositive-lower guard must be retained.
This named theorem is the module's only proof placeholder.
-/
theorem bracket_value_residue_margins :
    ∀ k : Fin 183,
      let S : ℤ := scale
      let A := aInterval
      let G := gammaInterval
      let C := coefficientInterval
      let B := exponentInterval
      let L := leftInterval k
      let U := rightInterval k
      let e : ScaledInterval → ScaledInterval := fun Z ↦ IntervalProgram.expInterval Z
      let t : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (B i) (e Z)
      let q : ScaledInterval → Fin 49 → ScaledInterval := fun Z i ↦
        IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t Z i)))
      let T : ScaledInterval → ScaledInterval := fun Z ↦
        (G.1 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).1)).sum,
         G.2 + (List.ofFn (fun i : Fin 49 ↦ (q Z i).2)).sum)
      let V : ScaledInterval → ScaledInterval := fun Z ↦
        IntervalProgram.expInterval (IntervalProgram.mul A Z)
      let p00 : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).1
      let p01 : ScaledInterval → ℤ := fun Z ↦ (T Z).1 * (V Z).2
      let p10 : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).1
      let p11 : ScaledInterval → ℤ := fun Z ↦ (T Z).2 * (V Z).2
      let m : ScaledInterval → ℤ := fun Z ↦ min (min (p00 Z) (p01 Z)) (min (p10 Z) (p11 Z))
      let M : ScaledInterval → ℤ := fun Z ↦ max (max (p00 Z) (p01 Z)) (max (p10 Z) (p11 Z))
      let r : ℤ → ℤ := fun n ↦ Int.emod n S
      let lo : ScaledInterval → ℤ := fun Z ↦ m Z - r (m Z)
      let hi : ScaledInterval → ℤ := fun Z ↦ M Z + r (-(M Z))
      let dLo : ScaledInterval → ℤ := fun Z ↦ lo Z - hi (IntervalProgram.neg Z)
      let dHi : ScaledInterval → ℤ := fun Z ↦ hi Z - lo (IntervalProgram.neg Z)
      if 0 < dLo U then dLo L ≤ 0 ∧ dHi L < 0 else 0 < dLo L ∧ dHi U < 0 := by
  intro k S A G C B L U e t q T V p00 p01 p10 p11 m M r lo hi dLo dHi
  have hS : 0 < S := pow_pos (by decide : (0 : ℤ) < 2) bits
  have hr (n : ℤ) : 0 ≤ r n ∧ r n < S :=
    ⟨Int.emod_nonneg n (ne_of_gt hS), Int.emod_lt_of_pos n hS⟩
  have horder (Z : ScaledInterval) : m Z ≤ M Z :=
    (min_le_left _ _).trans ((min_le_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hlower (Z : ScaledInterval) (h : 2 * S ≤ m Z - M (IntervalProgram.neg Z)) :
      0 < dLo Z := by
    change 0 < (m Z - r (m Z)) -
      (M (IntervalProgram.neg Z) + r (-(M (IntervalProgram.neg Z))))
    have h₁ := (hr (m Z)).2
    have h₂ := (hr (-(M (IntervalProgram.neg Z)))).2
    omega
  have hupper (Z : ScaledInterval) (h : M Z - m (IntervalProgram.neg Z) ≤ -(2 * S)) :
      dHi Z < 0 := by
    change (M Z + r (-(M Z))) -
      (m (IntervalProgram.neg Z) - r (m (IntervalProgram.neg Z))) < 0
    have h₁ := (hr (-(M Z))).2
    have h₂ := (hr (m (IntervalProgram.neg Z))).2
    omega
  have hordered (Z : ScaledInterval) : dLo Z ≤ dHi Z := by
    change (m Z - r (m Z)) -
      (M (IntervalProgram.neg Z) + r (-(M (IntervalProgram.neg Z)))) ≤
      (M Z + r (-(M Z))) -
      (m (IntervalProgram.neg Z) - r (m (IntervalProgram.neg Z)))
    have h₁ := (hr (m Z)).1
    have h₂ := (hr (-(M (IntervalProgram.neg Z)))).1
    have h₃ := (hr (-(M Z))).1
    have h₄ := (hr (m (IntervalProgram.neg Z))).1
    have h₅ := horder Z
    have h₆ := horder (IntervalProgram.neg Z)
    omega
  have hmargins :
      (2 * S ≤ m U - M (IntervalProgram.neg U) ∧
        M L - m (IntervalProgram.neg L) ≤ -(2 * S)) ∨
      (2 * S ≤ m L - M (IntervalProgram.neg L) ∧
        M U - m (IntervalProgram.neg U) ≤ -(2 * S)) :=
    bracket_value_numerator_margins k
  rcases hmargins with ⟨hU, hL⟩ | ⟨hL, hU⟩
  · rw [ite_eq_left (hlower U hU)]
    exact ⟨(hordered L).trans (le_of_lt (hupper L hL)), hupper L hL⟩
  · have hUneg : ¬0 < dLo U := not_lt_of_ge ((hordered U).trans (le_of_lt (hupper U hU)))
    rw [ite_eq_right hUneg]
    exact ⟨hlower L hL, hupper U hU⟩

end Hilbert16.Certificate
