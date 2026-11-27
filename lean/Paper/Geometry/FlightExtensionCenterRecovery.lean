import Paper.Geometry.HostCyclicPassage
import Paper.Geometry.HostEdgeIncidence
import Paper.Geometry.MovingCenterRecovery

/-! # Recovering supplied centers from the full finite-flight conclusion
Source: manuscript §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The exact complete flight-extension conclusion forces joint smoothness of every
original center on the entire parameter domain.

Source: §2.4, moving coordinates; DAG G11_FlightExtensionCenterRecovery.
Proof: fix p and edge e, take corner next(e) and x=epsilon/2. The common strip gives
an extension at (p,x); its positive duration and closed-interval inclusion put zero
in its open time domain. Restrict the smooth solution to ((q,x),0). Openness supplies
the original initial-point identity and centered-interval membership near p. Recover
the center using the unchanged smooth inverse section coordinate, and use previous_next.
The implication uses only initial-time clauses but retains the full original conclusion
as its premise. It does not assume continuity of R.path or add endpoint separation. -/
theorem movingCenters_contDiffOn_of_flightExtensions {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
    (ε : ℝ) (hε : 0 < ε)
    (hdomains : ∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε)
    (hext :
    ∀ k, ∀ z ∈ R.domain k,
      ∃ (U : Set (Parameters s × ℝ)) (f g : Parameters s × ℝ → ℝ)
        (c : (Parameters s × ℝ) → ℝ → Plane) (J : Set ℝ),
        IsOpen U ∧ z ∈ U ∧ U ⊆ R.domain k ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧ IsOpen J ∧
        ContDiffOn ℝ ∞ (fun q : (Parameters s × ℝ) × ℝ ↦ c q.1 q.2) (U ×ˢ J) ∧
        g z = R.flight k z.1 z.2 ∧
        (∀ t ∈ Icc 0 (R.flight k z.1 z.2), c z t = R.path k z.1 z.2 t) ∧
        ∀ w ∈ U,
          Icc 0 (g w) ⊆ J ∧ w.1 ∈ D.parameters ∧
          0 < w.2 ∧ w.2 ∈ HostSectionGaps.centeredInterval D w.1 (previous k) ∧
          f w ∈ HostSectionGaps.centeredInterval D w.1 k ∧
          0 < g w ∧
          IsIntegralCurveOn (c w) (fun _ ↦ parameterField d T w.1) (Icc 0 (g w)) ∧
          c w 0 = HostSectionGaps.centeredParametrization D w.1 (previous k) w.2 ∧
          c w (g w) = HostSectionGaps.centeredParametrization D w.1 k (f w)) :
    ∀ e, ContDiffOn ℝ ∞ (fun p ↦ movingCenter D p e) D.parameters := by
  intro e p hp
  let k := ChebyshevGeometry.next e
  let x := ε / 2
  have hz : (p, x) ∈ R.domain k := by
    rw [hdomains k]
    exact ⟨hp, half_pos hε, half_lt_self hε⟩
  obtain ⟨U, f, g, c, J, hU, hzU, _, _, _, hJ, hc, _, _, hstart⟩ :=
    hext k (p, x) hz
  obtain ⟨htime, _, _, _, _, hgpos, _⟩ := hstart (p, x) hzU
  have h0J : (0 : ℝ) ∈ J := htime ⟨le_rfl, hgpos.le⟩
  have hcAt : ContDiffAt ℝ ∞
      (fun q : (Parameters s × ℝ) × ℝ ↦ c q.1 q.2) ((p, x), 0) :=
    hc.contDiffAt ((hU.prod hJ).mem_nhds ⟨hzU, h0J⟩)
  have hslice : ContDiffAt ℝ ∞ (fun q : Parameters s ↦ ((q, x), (0 : ℝ))) p :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  have hin : ∀ᶠ q : Parameters s in 𝓝 p, (q, x) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hzU)
  have hcc : ContDiffAt ℝ ∞ (fun q ↦ c (q, x) 0) p := by
    simpa only [Function.comp_def] using hcAt.comp p hslice
  have hcenter := movingCenter_contDiffAt_of_initialPoint D (previous k) p x
    (fun q ↦ c (q, x) 0) hcc (hin.mono fun q hq ↦ by
      obtain ⟨_, _, _, hx, _, _, _, hzero, _⟩ := hstart (q, x) hq
      exact ⟨hx, hzero⟩)
  simpa only [k, previous_next] using hcenter.contDiffWithinAt

end Hilbert16.HostCyclicPassage
