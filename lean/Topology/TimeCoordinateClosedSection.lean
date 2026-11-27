import Topology.TimeCoordinateSection

/-! # Avoiding the closure of a section inside a larger flow tube

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The larger transverse interval supplies the endpoint continuity needed here.
-/

namespace OpenPartialHomeomorph

/-- A section extending continuously through both endpoints has the expected compact
closure. If this closed extension lies in the time-zero slice of a flow tube, the
affine clock law excludes its entire closure after departure and before arrival.

Source: manuscript §2.4, regular flight identification; DAG
`G11_TimeCoordinateClosedSection`. Proof: continuity on the closed interval puts its
image in the closure of the open-interval image. Compactness makes the closed-interval
image closed, giving the reverse inclusion. Apply the time-coordinate avoidance lemma
to the closed interval. The strict inequality between the endpoints is necessary for
the closure identity; no restriction on the sign of the flight duration is needed. -/
theorem timeCoordinate_closedSection_avoidance {Q X : Type*}
    [TopologicalSpace Q] [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × X))
    (p : Q) (σ : ℝ → X) (a b : ℝ) (hab : a < b)
    (hσ : ContinuousOn σ (Set.Icc a b))
    (hsource : ∀ r ∈ Set.Icc a b, (p, (0, r)) ∈ e.source)
    (hsection : ∀ r ∈ Set.Icc a b, e (p, (0, r)) = (p, σ r)) :
    closure (σ '' Set.Ioo a b) = σ '' Set.Icc a b ∧
    ∀ (path : ℝ → X) (L : ℝ),
      (∀ t ∈ Set.Icc 0 L,
        (e.symm (p, path t)).2.1 = (e.symm (p, path 0)).2.1 + t) →
      (path 0 ∈ closure (σ '' Set.Ioo a b) →
        ∀ t ∈ Set.Ioc 0 L, path t ∉ closure (σ '' Set.Ioo a b)) ∧
      (path L ∈ closure (σ '' Set.Ioo a b) →
        ∀ t ∈ Set.Ico 0 L, path t ∉ closure (σ '' Set.Ioo a b)) := by
  have hclosure : closure (σ '' Set.Ioo a b) = σ '' Set.Icc a b := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono Set.Ioo_subset_Icc_self)
        (isCompact_Icc.image_of_continuousOn hσ).isClosed
    · have hc : ContinuousOn σ (closure (Set.Ioo a b)) := by
        simpa only [closure_Ioo hab.ne] using hσ
      simpa only [closure_Ioo hab.ne] using hc.image_closure
  refine ⟨hclosure, ?_⟩
  intro path L hclock
  simpa only [hclosure] using
    e.timeCoordinate_section_avoidance p σ (Set.Icc a b) hsource hsection path L hclock

end OpenPartialHomeomorph
