import Paper.Analysis.ContinuousEndpointUniqueness
import Mathlib.Analysis.ODE.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Identifying a supplied half-orbit inside a flow tube

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

open Set

namespace Hilbert16

/-- A forward half-orbit starting on a time-zero tube slice agrees with that tube's
time line throughout its positive time domain. No containment of the supplied curve
in a separately chosen regular support is required.

Source: manuscript §2.4, regular transport; DAG `G11_FlowTubeHalfOrbit`.
Proof: both curves solve the same C¹ autonomous ODE on `[0,hi)` and agree at zero.
Endpoint uniqueness gives equality on that interval. Preservation of the parameter
and the chart's left inverse then give the complete inverse coordinates `(p,(t,r))`.
The strict positivity of `hi` includes the initial point in the comparison interval;
no assertion is made at or after the excluded upper endpoint.
-/
theorem integralCurve_eq_flowTube
    {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × E))
    (p : Q) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hi r : ℝ) (hhi : 0 < hi)
    (hsource : ∀ t ∈ Ico 0 hi, (p, (t, r)) ∈ e.source)
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1)
    (hode : ∀ t ∈ Ico 0 hi,
      HasDerivAt (fun a ↦ (e (p, (a, r))).2) (X (e (p, (t, r))).2) t)
    (γ : ℝ → E) (hγ : IsIntegralCurveOn γ (fun _ ↦ X) (Ici 0))
    (hγ0 : γ 0 = (e (p, (0, r))).2) :
    ∀ t ∈ Ico 0 hi,
      γ t = (e (p, (t, r))).2 ∧ e.symm (p, γ t) = (p, (t, r)) := by
  have hsub : Ico (0 : ℝ) hi ⊆ Ici 0 := fun _ ht ↦ ht.1
  have heq := continuousEndpointUniqueness univ X isOpen_univ hX.contDiffOn
    (Ico 0 hi) ordConnected_Ico 0 ⟨le_rfl, hhi⟩ γ
    (fun t ↦ (e (p, (t, r))).2) (hγ.mono hsub).continuousOn
    (fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hγ.mono hsub t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))
    (fun t ht ↦ hode t (interior_subset ht)) hγ0
  intro t ht
  refine ⟨heq ht, ?_⟩
  have he : e (p, (t, r)) = (p, γ t) :=
    Prod.ext (hparam _ (hsource t ht)) (heq ht).symm
  rw [← he]
  exact e.left_inv (hsource t ht)

end Hilbert16
