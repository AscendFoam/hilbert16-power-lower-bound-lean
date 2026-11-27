import Paper.Geometry.EdgeSamples
import Paper.Geometry.HostSourceFamily

/-! Exact source sampler identification, §2.3, lines 219–231. -/
noncomputable section
namespace Hilbert16.HostSourceFamily
open Set SamplingData EdgeSampling

/-- On a grid of source samples, interpolating edge-sample membership is the same as
interpolating edge membership. Expand the ordinary Lagrange sum, without squaring bases. -/
theorem samplerOnRows_eq_indicator {n : ℕ} (s : ℕ) (h : Fin n → ℝ)
    (R : Fin n → Finset ℝ) (E : Set (ℝ × ℝ))
    (hgrid : ∀ i, ∀ x ∈ R i, (x, h i) ∈ samples s) :
    samplerOnRows s h R E = indicatorPolynomial h R E := by
  classical
  unfold samplerOnRows indicatorPolynomial
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [edgeSamples, mem_inter_iff, hgrid i x hx, and_true]

end Hilbert16.HostSourceFamily
