import Paper.Geometry.EdgeSamples
import Paper.Geometry.HostInterpolationBounds
import Algebra.Polynomial.FiniteZeroSet

/-! Exact source sampler identification, §2.3, lines 219–231. -/
noncomputable section
namespace Hilbert16.HostSourceFamily
open Set SamplingData EdgeSampling

/-- The root finsets in the source family are exactly the rows supplied by G04. -/
theorem sourceRows_eq {s : ℕ} (S : Specification s) :
    (∀ i, rowRoots (APolynomial s) (SamplingData.d s i) = S.rowA i) ∧
    (∀ i, rowRoots (BPolynomial s) (SamplingData.e s i) = S.rowB i) := by
  constructor
  · intro i
    apply Polynomial.roots_toFinset_eq_of_zero_set
    intro x
    rw [(sourceSlice_eval _ _ _).1]
    exact S.rowA_iff i x
  · intro i
    apply Polynomial.roots_toFinset_eq_of_zero_set
    intro x
    rw [(sourceSlice_eval _ _ _).2]
    exact S.rowB_iff i x

end Hilbert16.HostSourceFamily
