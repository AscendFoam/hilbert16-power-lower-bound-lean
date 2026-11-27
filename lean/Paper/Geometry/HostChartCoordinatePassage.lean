import Paper.Geometry.HostNominalSaddleChartData

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- A finite coordinate passage in an existing source chart. This is the coordinate
part of `ForwardDulac.IsForwardPassage`, with speeds written as `A,B`.
Source: §2.4, corrected Lemma 2.3. DAG: D_HostChartCoordinatePassage. -/
def HostNominalSaddleChartData.IsCoordinatePassage
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    {k : Edge s} (C : HostNominalSaddleChartData D₀ k) (p : Parameters s)
    (u v t z S : ℝ) (path : ℝ → ℝ × ℝ) : Prop :=
  0 < S ∧ path 0 = (u, t) ∧ path S = (z, v) ∧ 0 < z ∧ z < u ∧
    (∀ r ∈ Ico 0 S, 0 < (path r).1 ∧ (path r).1 ≤ u ∧
      0 < (path r).2 ∧ (path r).2 < v) ∧
    (∀ r ∈ Icc 0 S, HasDerivAt path
      (-(path r).1 * C.A p (path r), (path r).2 * C.B p (path r)) r)


end Hilbert16.HostCyclicPassage
