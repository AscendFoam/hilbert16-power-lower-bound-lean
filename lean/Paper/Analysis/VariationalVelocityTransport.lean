import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Transport of velocity by an autonomous variational equation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
the final sentence of `thm:host` at line 280; `coord/PROOF_ROUTE.md`,
Section 2, item 5. DAG node: `G14B2_VariationalVelocityTransport`.

The source omits the analytic bridge from return multipliers to the divergence
integral. This module states the velocity-transport step used in
`G14B_ReturnMultiplierIdentity`. The argument compares two solutions of the same
linear variational equation and uses uniqueness on the compact time interval.
-/

open scoped ContDiff

namespace Hilbert16

/-- The normalized variational solution of an autonomous C¹ vector field transports
the initial velocity to the actual velocity along the reference solution.
If the reference solution closes at time `T`, its initial velocity is fixed by `J T`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
last sentence of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
The source does not supply this analytic step. The following is the complete
agent expansion recorded in DAG node `G14B2_VariationalVelocityTransport`.

The functions are total, with regularity and the differential equations required
only on the stated open domains. The derivative of `J` is in operator norm, with
composition in the order `Df(x(t)) ∘ J(t)`. No inverse of `J`, global flow,
global Lipschitz condition, or nonzero velocity is assumed.

Proof (to be formalized in stage 3):

1. Set `I = [0,T]`, `v₀ = f(x(0))`, and `A(t) = fderiv ℝ f (x(t))`.
   The given derivative of `x` implies continuity on `L` by
   `M_G03_DerivativeContinuousAt`, hence on `I`. Since `U` is open and
   `x(t) ∈ U`, C¹ regularity on `U` gives C¹ regularity at `x(t)`.
   `M_G11E_C1DifferentiableAt` then gives differentiability, whose derivative
   is the actual `fderiv`, so `HasFDerivAt f (A(t)) (x(t))`.
   `M_G01Q_ContinuousFDerivOn` gives continuity of `fderiv ℝ f` on `U`.
   Composition with `x`, using its maps-to hypothesis, gives continuity of
   `A` on `L` and on `I`. These are ambient derivatives, including at the
   endpoints of `I`, because the hypotheses hold on open neighborhoods.

2. To use the scalar symmetric-interval leaf `M_G10_CompactContinuousBound`
   exactly as stated, define `b(s) = ‖A(|s|)‖`. For `s ∈ [-T,T]`,
   `|s| ∈ [0,T]`, so continuity of absolute value, `A`, and norm makes
   `b` continuous on `[-T,T]`. The leaf gives a real `M` with `|b(s)| ≤ M`
   there. For `t ∈ I`, also `t ∈ [-T,T]`, and `|t| = t`; nonnegativity
   of the norm therefore gives `‖A(t)‖ ≤ M`. Set `K = max(M,0)`, viewed
   as a nonnegative real number. Then `‖A(t)‖ ≤ K` on `I`. The reflected
   argument always lies in `I`; no regularity at times outside `L` is used.
   This construction also applies when `T = 0`.

3. For each `t ∈ I`, `M_G14B2_OperatorNormLipschitz` converts this bound
   into `LipschitzWith K (A(t))`. Restricting to the whole state space gives
   `LipschitzOnWith K (A(t)) Set.univ`. Thus `V(t,y) = A(t)(y)` has one
   state Lipschitz constant for every time in `Ico 0 T`. This only bounds
   the linearized coefficient along the compact reference segment.

4. Put `h(t) = f(x(t))`. For `t ∈ L`, apply `M_C11_CurveChainRule`
   to the derivative of `f` from step 1 and the given equation for `x`.
   This gives `HasDerivAt h (A(t)(h(t))) t`. Autonomy ensures that no
   explicit partial-time derivative of the vector field occurs.

5. Put `k(t) = J(t)(v₀)` and, at a fixed `t ∈ L`, put
   `B = A(t).comp(J(t))`. The given `HasDerivAt J B t` is the Frechet
   derivative `Jprime(r) = r • B` on the scalar domain. The constant curve
   with value `v₀` has zero derivative by `M_G14D_ConstantFDeriv`.
   `M_C11_CLMEvaluationDerivative` gives Frechet derivative
   `J(t).comp(0) + Jprime.flip(v₀)` for `k`. Evaluating this at scalar `1`
   gives `B(v₀) = A(t)(J(t)(v₀)) = A(t)(k(t))`, hence
   `HasDerivAt k (A(t)(k(t))) t`. This preserves the order of composition;
   it uses neither commutativity nor invertibility of these operators.

6. Steps 4 and 5 and `M_G03_DerivativeContinuousAt` give continuity of
   `h` and `k` on `I`. For `t ∈ Ico 0 T`, the ordinary derivatives above
   restrict to right derivatives within `Ici t`. Apply
   `M_G14_ODEUniqueOnClosedInterval` with `a = 0`, `b = T`,
   `v(t,y) = A(t)(y)`, and `s(t) = Set.univ`. Step 3 gives the uniform
   Lipschitz premise; state membership is automatic. The initial condition
   `J(0) = Id` gives `h(0) = v₀ = k(0)`. Uniqueness gives equality of
   `h` and `k` on `I`. This leaf requires no strict inequality `0 < T`;
   for `T = 0`, the same equality is already the initial identity.

7. Reverse that equality to obtain `J(t)(f(x(0))) = f(x(t))` for every
   `t ∈ I`. Since `T ≥ 0`, the endpoint `T` lies in `I`. If `x(T) = x(0)`,
   substitution gives `J(T)(f(x(0))) = f(x(0))`, the second conclusion.
   A later caller must separately establish nonzero velocity before calling
   this a nonzero eigenvector with eigenvalue one.

The assumptions allow equilibria, zero-dimensional spaces, and `T = 0`.
No first-return or least-period hypothesis is needed for the endpoint conclusion.
-/
theorem variationalVelocityTransport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (f : E → E) (hU_open : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (T : ℝ) (hT : 0 ≤ T)
    (L : Set ℝ) (hL_open : IsOpen L) (hL_interval : Set.OrdConnected L)
    (hsegment : Set.Icc 0 T ⊆ L)
    (x : ℝ → E) (hx_mem : Set.MapsTo x L U)
    (hx_deriv : ∀ t ∈ L, HasDerivAt x (f (x t)) t)
    (J : ℝ → (E →L[ℝ] E)) (hJ_zero : J 0 = ContinuousLinearMap.id ℝ E)
    (hJ_deriv : ∀ t ∈ L,
      HasDerivAt J ((fderiv ℝ f (x t)).comp (J t)) t) :
    (∀ t ∈ Set.Icc 0 T, J t (f (x 0)) = f (x t)) ∧
      (x T = x 0 → J T (f (x 0)) = f (x 0)) := by
  let A : ℝ → (E →L[ℝ] E) := fun t ↦ fderiv ℝ f (x t)
  have hx_cont : ContinuousOn x L := fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Icc 0 T) :=
    ((hf.continuousOn_fderiv_of_isOpen hU_open le_rfl).comp hx_cont hx_mem).mono hsegment
  have hbound_cont : ContinuousOn (fun s : ℝ ↦ ‖A |s|‖) (Set.Icc (-T) T) :=
    (hA_cont.comp continuous_abs.continuousOn (fun s hs ↦
      ⟨abs_nonneg s, abs_le.mpr hs⟩)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbound_cont
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hbound : ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ (K : ℝ) := by
    intro t ht
    have ht' : t ∈ Set.Icc (-T) T := ⟨(neg_nonpos.mpr hT).trans ht.1, ht.2⟩
    have hb : ‖A t‖ ≤ M := by simpa [abs_of_nonneg ht.1] using hM t ht'
    exact hb.trans (le_max_left _ _)
  have hvelocity : ∀ t ∈ L,
      HasDerivAt (fun s ↦ f (x s)) (A t (f (x t))) t := by
    intro t ht
    have hf' := (hf.contDiffAt (hU_open.mem_nhds (hx_mem ht))).differentiableAt_one
    exact hf'.hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
  have htransport : ∀ t ∈ L,
      HasDerivAt (fun s ↦ J s (f (x 0))) (A t (J t (f (x 0)))) t := by
    intro t ht
    simpa [A] using ((hJ_deriv t ht).hasFDerivAt.clm_apply
      (hasFDerivAt_const (f (x 0)) t)).hasDerivAt
  have heq : Set.EqOn (fun t ↦ J t (f (x 0))) (fun t ↦ f (x t)) (Set.Icc 0 T) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t y ↦ A t y) (s := fun _ ↦ Set.univ) (K := K)
    · intro t ht
      exact (ContinuousLinearMap.opNorm_le_iff_lipschitz.mp
        (hbound t (Set.Ico_subset_Icc_self ht))).lipschitzOnWith
    · exact fun t ht ↦ (htransport t (hsegment ht)).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (htransport t (hsegment (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
    · exact fun _ _ ↦ Set.mem_univ _
    · exact fun t ht ↦ (hvelocity t (hsegment ht)).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hvelocity t (hsegment (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
    · exact fun _ _ ↦ Set.mem_univ _
    · simp [hJ_zero]
  refine ⟨fun t ht ↦ heq ht, fun hclosed ↦ ?_⟩
  simpa [hclosed] using heq (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩)

end Hilbert16
