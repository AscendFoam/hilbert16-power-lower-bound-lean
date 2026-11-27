import Paper.Certificate.Replay.Values.Definitions

/-!
# Certified prefix and exhaustive coverage for endpoint numerator reserves

Source: `literature/source/verify_template.py:99-125` and the independent witness.
The certified prefix is exactly indices 0 and 1. The remaining premise explicitly
covers 2 through 182; it is not supplied here. No full finite result is asserted.
-/
namespace Hilbert16.Certificate.Replay.Values

/-- The two individual row certificates exhaust the prefix of length two. -/
theorem first_two (h0 : Margins ⟨0, by decide⟩) (h1 : Margins ⟨1, by decide⟩)
    (k : Fin 183) (hk : k.val < 2) : Margins k := by
  rcases k with ⟨k, hk183⟩
  change k < 2 at hk
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with rfl | rfl
  · exact h0
  · exact h1

/-- Exhaustive Fin 183 elimination: the two proved rows and precisely the remaining rows.
This is a conditional assembly lemma, not the full numerator-margin theorem. -/
theorem all_of_remaining (h0 : Margins ⟨0, by decide⟩) (h1 : Margins ⟨1, by decide⟩)
    (remaining : ∀ k : Fin 183, 2 ≤ k.val → Margins k) :
    ∀ k : Fin 183, Margins k := by
  intro k
  by_cases hk : k.val < 2
  · exact first_two h0 h1 k hk
  · exact remaining k (Nat.le_of_not_gt hk)

open TemplateProgram

/-- The compact predicate is definitionally the exact original local-let statement.
This checks the initializer, every inner rounded operation and all four corners. -/
theorem margins_iff_original (k : Fin 183) : Margins k ↔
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
      (2*S ≤ m U - M (IntervalProgram.neg U) ∧
        M L - m (IntervalProgram.neg L) ≤ -(2*S)) ∨
      (2*S ≤ m L - M (IntervalProgram.neg L) ∧
        M U - m (IntervalProgram.neg U) ≤ -(2*S)) := Iff.rfl

end Hilbert16.Certificate.Replay.Values
