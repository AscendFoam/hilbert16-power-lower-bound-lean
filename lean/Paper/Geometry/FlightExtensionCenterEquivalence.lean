import Paper.Geometry.FlightExtensionCenterRecovery
import Paper.Geometry.FlightExtensionOfSmoothCenters

/-! # The exact smooth-center obligation of finite flight extension
Source: manuscript §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- With the original section hypotheses and the common nonempty positive input
strip, the full unchanged flight extension conclusion is equivalent to smoothness of
all supplied centers on the whole parameter domain.

Source: §2.4, moving coordinates and regular passage;
DAG G11_FlightExtensionCenterEquivalence. The forward direction recovers the centers
from the initial-time restriction of the extension. The reverse direction applies
flightExtensionOfSmoothCenters to the same D,N,R and original fiberwise sections.
Every ODE, interval, endpoint, time and reference-path clause is retained verbatim.
This equivalence neither proves centers smooth from separated geometry nor identifies
lower-endpoint avoidance as a necessary condition. -/
theorem flightExtensions_iff_contDiffOn_centers {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
    (ε : ℝ) (hε : 0 < ε)
    (hdomains : ∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε)
    (hsections :
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0)) :
    (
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
          c w (g w) = HostSectionGaps.centeredParametrization D w.1 k (f w)) ↔
      ∀ e, ContDiffOn ℝ ∞ (fun p ↦ movingCenter D p e) D.parameters := by
  constructor
  · exact movingCenters_contDiffOn_of_flightExtensions D N R ε hε hdomains
  · intro hcenters
    exact flightExtensionOfSmoothCenters D N R hcenters hsections

end Hilbert16.HostCyclicPassage
