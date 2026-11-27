import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Exclusion of the finite upper boundary of a flow tube

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A continuous curve with tube time equal to physical time before the finite
upper boundary cannot still belong to the tube target at that boundary.

Source: manuscript §2.4, regular transport; DAG `G11_FlowTubeBoundary`.
Proof: if the endpoint were in the target, continuity of the inverse chart would
make its time coordinate the left limit `hi`. But every source point has time
coordinate strictly smaller than `hi`. The hypothesis `0 < hi` makes the left
limit nontrivial. No assertion is made about later reentry into the tube.
-/
theorem flowTube_upperBoundary_not_mem_target
    {Q E : Type*} [TopologicalSpace Q] [TopologicalSpace E]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × E))
    (p : Q) (hi : ℝ) (hhi : 0 < hi)
    (hbound : ∀ z ∈ e.source, z.2.1 < hi)
    (γ : ℝ → E) (hγ : ContinuousWithinAt γ (Icc 0 hi) hi)
    (hclock : ∀ t ∈ Ico 0 hi, (e.symm (p, γ t)).2.1 = t) :
    (p, γ hi) ∉ e.target := by
  intro hhit
  have : NeBot (𝓝[Ico (0 : ℝ) hi] hi) := right_nhdsWithin_Ico_neBot hhi
  have hpath : Tendsto (fun t ↦ (p, γ t)) (𝓝[Ico 0 hi] hi) (𝓝 (p, γ hi)) :=
    tendsto_const_nhds.prodMk_nhds (hγ.mono Ico_subset_Icc_self)
  have hinv := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hhit)).tendsto
  have htime : Tendsto (fun t ↦ (e.symm (p, γ t)).2.1)
      (𝓝[Ico 0 hi] hi) (𝓝 (e.symm (p, γ hi)).2.1) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hinv.comp hpath))
  have heq : (fun t ↦ (e.symm (p, γ t)).2.1) =ᶠ[𝓝[Ico 0 hi] hi] id :=
    eventually_nhdsWithin_of_forall hclock
  have hlimit : (e.symm (p, γ hi)).2.1 = hi :=
    tendsto_nhds_unique htime (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto hi) |>.congr' heq.symm)
  exact (hbound _ (e.map_target hhit)).ne hlimit

end Hilbert16
