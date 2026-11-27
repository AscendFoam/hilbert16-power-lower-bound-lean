import Paper.Geometry.HostCyclicPassage
import Paper.Geometry.HostEdgeIncidence
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Legal closed input strips lie in the next incoming closure

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G11_ClosedInputStripInIncomingClosure`.

This is an elementary expansion of the source's joined forward transitions, not a separately
printed lemma. The supplied common open input strip lies in the next incoming neighborhood.
Continuity of the original section gives closure membership at its legal endpoints. No claim
about the total extension outside the section interval or about first-return uniqueness is made.
-/

namespace Hilbert16.HostCyclicPassage

open Set HostSourceFamily
open scoped Topology

/-- Every legal point of the closed common input strip lies in the closure of the next
incoming neighborhood. Source: §2.4, lines 253–280, expanded as DAG node
`G11_ClosedInputStripInIncomingClosure`.

Proof: Fix `p ∈ D.parameters` and `k`, and put `j = ChebyshevGeometry.next k`.
For each `a ∈ (0, ε)`, the domain identity lets us apply `R.realizes` at `(j, p, a)`.
The transition's incoming phase includes time zero, since its entry time is positive.
Its starting-point equation and `HostSourceFamily.previous_next` therefore put
`centeredParametrization D p k a` in `N.incoming j`. The same transition also gives
`a ∈ centeredInterval D p k`.

Write `c = movingCenter D p k`, `r = (D.localData k).crossSection.radius`,
`J = (-r-c, r-c)` and `f(a) = (D.localData k).crossSection.parametrization (c+a)`.
The original `stable_hit` gives `-r < c < r`, hence `0 ∈ J`. The section's
`parametrization_smooth` and continuity of translation show that `f` is continuous on `J`.
Set `b = ε/2`. Then `0 < b < ε`, and the preceding transition argument gives `b ∈ J`.

For `0 < z < ε`, the incoming membership already obtained implies the desired closure
membership. For `z = 0`, the interval property of `J` gives `[0,b] ⊆ J`.
Since `closure (0,b) = [0,b]`, `ContinuousOn.image_closure` puts `f(0)` in
`closure (f '' (0,b))`. Every point in that image belongs to `N.incoming j`, so closure
monotonicity proves the claim. For `z = ε`, the explicit legality premise gives `ε ∈ J`;
thus `[b,ε] ⊆ J`. Apply the same argument to `(b,ε)` to get the claim at `ε`.
These cases exhaust the legal points in `[0,ε]`, including the cyclic last/first seam.
Neither continuity of the chosen transition maps nor a transition at either endpoint is used. -/
theorem closedInputStripInIncomingClosure
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (ε : ℝ) (R : TransitionMaps D N)
    (hε : 0 < ε)
    (hdom : ∀ e, R.domain e = D.parameters ×ˢ Ioo (0 : ℝ) ε) :
    ∀ p ∈ D.parameters, ∀ k z,
      z ∈ HostSectionGaps.centeredInterval D p k → z ∈ Icc 0 ε →
      HostSectionGaps.centeredParametrization D p k z ∈
        closure (N.incoming (ChebyshevGeometry.next k)) := by
  intro p hp k z hz hzε
  let J := HostSectionGaps.centeredInterval D p k
  let f := HostSectionGaps.centeredParametrization D p k
  have hopen : ∀ a ∈ Ioo (0 : ℝ) ε,
      a ∈ J ∧ f a ∈ N.incoming (ChebyshevGeometry.next k) := by
    intro a ha
    have ht := R.realizes (ChebyshevGeometry.next k) (p, a) (by
      rw [hdom]
      exact ⟨hp, ha⟩)
    rcases ht with ⟨_, _, hin, _, _, _, hstart, _, entry, exit, he, _, _, hi, _, _⟩
    constructor
    · simpa only [previous_next] using hin
    · have hmem := hi 0 ⟨le_rfl, he.le⟩
      simpa only [hstart, previous_next] using hmem
  have hf : ContinuousOn f J := by
    apply (D.localData k).crossSection.parametrization_smooth.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn
    intro a ha
    change -(D.localData k).crossSection.radius < HostSectionGaps.movingCenter D p k + a ∧
      HostSectionGaps.movingCenter D p k + a < (D.localData k).crossSection.radius
    change -(D.localData k).crossSection.radius - HostSectionGaps.movingCenter D p k < a ∧
      a < (D.localData k).crossSection.radius - HostSectionGaps.movingCenter D p k at ha
    constructor <;> linarith [ha.1, ha.2]
  have hclosed {a b w : ℝ} (hab : a < b) (ha : a ∈ J) (hb : b ∈ J)
      (ha0 : 0 ≤ a) (hbε : b ≤ ε) (hw : w ∈ Icc a b) :
      f w ∈ closure (N.incoming (ChebyshevGeometry.next k)) := by
    have hsub : Icc a b ⊆ J := by
      intro t ht
      exact ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hc : ContinuousOn f (closure (Ioo a b)) := by
      rw [closure_Ioo hab.ne]
      exact hf.mono hsub
    have himage : f '' Ioo a b ⊆ N.incoming (ChebyshevGeometry.next k) := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hopen t ⟨lt_of_le_of_lt ha0 ht.1, lt_of_lt_of_le ht.2 hbε⟩).2
    apply closure_mono himage
    apply hc.image_closure
    exact ⟨w, by rwa [closure_Ioo hab.ne], rfl⟩
  have hb : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have hbJ := (hopen (ε / 2) hb).1
  by_cases hz0 : z = 0
  · subst z
    exact hclosed hb.1 hz hbJ le_rfl hb.2.le ⟨le_rfl, hb.1.le⟩
  by_cases hze : z = ε
  · subst z
    exact hclosed hb.2 hbJ hz hb.1.le le_rfl ⟨hb.2.le, le_rfl⟩
  exact subset_closure (hopen z
    ⟨lt_of_le_of_ne hzε.1 (Ne.symm hz0), lt_of_le_of_ne hzε.2 hze⟩).2

end Hilbert16.HostCyclicPassage
