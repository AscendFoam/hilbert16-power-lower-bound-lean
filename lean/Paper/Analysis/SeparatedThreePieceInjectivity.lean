import Paper.Analysis.ContinuousEndpointUniqueness
import Mathlib.Analysis.ODE.Transform
import Mathlib.Tactic.Linarith

/-! # Injectivity of a separated three-piece autonomous trajectory
Source: manuscript §2.4, endpoint comparison; expansion of ODE uniqueness.
-/

open Set

namespace Hilbert16

/-- An autonomous trajectory with an injective middle piece and disjoint outer pieces
is injective on its entire closed time interval. Source: §2.4, endpoint comparison.

If two times differ by a positive `δ` and have equal values, ODE uniqueness propagates
the equality to every pair of times separated by `δ`. If `δ` is no larger than the
middle interval, apply this at its left endpoint, contradicting middle injectivity.
Otherwise apply it at `max 0 (exit - δ)`: the two equal points belong to the disjoint
outer pieces. No first-hit property for a transverse section is used.
-/
theorem integralCurveOn_injOn_of_separated_pieces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {path : ℝ → E} {L entry exit : ℝ} {incoming outgoing : Set E}
    (hode : IsIntegralCurveOn path (fun _ ↦ X) (Icc 0 L))
    (he : 0 ≤ entry) (hex : entry ≤ exit) (hxL : exit ≤ L)
    (hin : MapsTo path (Icc 0 entry) incoming)
    (hout : MapsTo path (Icc exit L) outgoing)
    (hsep : Disjoint incoming outgoing)
    (hmid : InjOn path (Icc entry exit)) : InjOn path (Icc 0 L) := by
  have hnotlt (a b : ℝ) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
      (hab : path a = path b) : ¬ a < b := by
    intro hlt
    let δ := b - a
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hδL : δ ≤ L := by dsimp [δ]; linarith [ha.1, hb.2]
    have hleft : IsIntegralCurveOn path (fun _ ↦ X) (Icc 0 (L - δ)) :=
      hode.mono (Icc_subset_Icc_right (by linarith))
    have hright : IsIntegralCurveOn (fun t ↦ path (t + δ)) (fun _ ↦ X)
        (Icc 0 (L - δ)) := by
      apply (hode.comp_add δ).mono
      intro t ht
      rw [mem_vadd_set_iff_neg_vadd_mem]
      change 0 ≤ -(-δ) + t ∧ -(-δ) + t ≤ L
      constructor <;> linarith [ht.1, ht.2]
    have hshift : EqOn path (fun t ↦ path (t + δ)) (Icc 0 (L - δ)) := by
      apply continuousEndpointUniqueness univ X isOpen_univ hX.contDiffOn
        (Icc 0 (L - δ)) inferInstance a
        ⟨ha.1, by dsimp [δ]; linarith [hb.2]⟩
        path (fun t ↦ path (t + δ)) hleft.continuousOn hright.continuousOn
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
        (fun t ht ↦ (hleft t (interior_subset ht)).hasDerivAt
          (mem_interior_iff_mem_nhds.mp ht))
        (fun t ht ↦ (hright t (interior_subset ht)).hasDerivAt
          (mem_interior_iff_mem_nhds.mp ht))
      simpa only [δ, add_sub_cancel] using hab
    by_cases hsmall : δ ≤ exit - entry
    · have hsame := hshift ⟨he, by linarith⟩
      have htimes := hmid ⟨le_rfl, hex⟩
        (show entry + δ ∈ Icc entry exit from ⟨by linarith, by linarith⟩) hsame
      linarith
    · have hlarge : exit - entry < δ := lt_of_not_ge hsmall
      let t := max 0 (exit - δ)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hte : t ≤ entry := max_le he (by linarith)
      have htL : t ≤ L - δ := max_le (by linarith) (by linarith)
      have hxt : exit ≤ t + δ := by
        have := le_max_right (0 : ℝ) (exit - δ)
        dsimp [t]
        linarith
      have hp := hin ⟨ht0, hte⟩
      rw [hshift ⟨ht0, htL⟩] at hp
      exact Set.disjoint_left.mp hsep hp (hout ⟨hxt, by linarith⟩)
  intro a ha b hb hab
  exact le_antisymm (le_of_not_gt (hnotlt b a hb ha hab.symm))
    (le_of_not_gt (hnotlt a b ha hb hab))

end Hilbert16
