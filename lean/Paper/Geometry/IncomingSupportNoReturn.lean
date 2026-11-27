import Paper.Geometry.NominalSupportGeometry
import Paper.Geometry.HostEdgeIncidence
import Topology.FiniteCompactTube
import Analysis.ODE.TubeCoordinates
import Topology.TimeCoordinateSection

/-! # No repeated section hit on a supported incoming leg

Source: §2.4, lines 269–280; the regular factors of the return map.
-/

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Every supported incoming leg starting on the retained section avoids that whole
section at all later times, uniformly for nearby parameters.

Source: §2.4, lines 269–280. Compactness keeps the entire incoming support in the
preceding tube target. Its inverse time coordinate increases by elapsed physical
time, whereas every point of the retained section has inverse time zero. -/
theorem incomingSupportNoReturn {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀) (k : Edge s) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ G.D.parameters ∧ ∀ p ∈ W, ∀ L : ℝ, 0 ≤ L → ∀ path : ℝ → Plane,
      IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
      (∀ t ∈ Icc 0 L, path t ∈ G.K.incoming k) →
      path 0 ∈ (G.D.localData (previous k)).crossSection.image →
      ∀ t ∈ Ioc 0 L, path t ∉ (G.D.localData (previous k)).crossSection.image := by
  obtain ⟨hl, hh, hw, hsource, _, hti, hf, _, hbase, hstart, hode⟩ :=
    G.tubes (previous k)
  obtain ⟨W, O, hW, h0W, hWD, hO⟩ := finiteCompactTube
    (0 : Parameters s) G.D.parameters G.parameters_open G.zero_mem
    (fun _ : Unit ↦ G.K.incoming k) (fun _ ↦ G.K.incoming_compact k)
    (fun _ : Unit ↦ (G.tube (previous k)).target) (fun _ ↦ (G.tube _).open_target)
    (fun _ z hz ↦ hbase z (Or.inr (by simpa only [next_previous] using hz)))
  refine ⟨W, hW, h0W, hWD, ?_⟩
  intro p hp L hL path hpath hcontained hzero
  let S := (G.D.localData (previous k)).crossSection
  have hclock := (G.tube (previous k)).tubeCoordinates_integralCurve
    G.D.parameters (Ioo (G.lo (previous k)) (G.hi (previous k)))
    (Ioo (-G.width (previous k)) (G.width (previous k))) isOpen_Ioo hsource hf
    (hti.differentiableOn (by simp)) (parameterField d T) hode p (Icc 0 L)
    (convex_Icc 0 L) path hpath
    (fun t ht ↦ (hO ()).2.2 ⟨hp, (hO ()).2.1 (hcontained t ht)⟩)
  have hwidth (r : ℝ) (hr : r ∈ Ioo (-S.radius) S.radius) :
      r ∈ Ioo (-G.width (previous k)) (G.width (previous k)) :=
    ⟨lt_trans (neg_lt_neg (G.widths (previous k)).1) hr.1,
      lt_trans hr.2 (G.widths (previous k)).1⟩
  apply ((G.tube (previous k)).timeCoordinate_section_avoidance p S.parametrization
    (Ioo (-S.radius) S.radius) (fun r hr ↦ ?_) (fun r hr ↦ ?_) path L
    (fun t ht ↦ ?_)).1 hzero
  · rw [hsource]
    exact ⟨hWD hp, ⟨hl, hh⟩, hwidth r hr⟩
  · apply Prod.ext
    · apply hf
      rw [hsource]
      exact ⟨hWD hp, ⟨hl, hh⟩, hwidth r hr⟩
    · exact hstart p (hWD hp) r (hwidth r hr)
  · simpa only [sub_zero] using congrArg Prod.fst (hclock 0 ⟨le_rfl, hL⟩ t ht)

end Hilbert16.HostCyclicPassage
