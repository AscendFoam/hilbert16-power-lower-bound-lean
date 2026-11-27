import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Liouville's determinant formula for a planar variational equation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
the final sentence of `thm:host` at line 280; `coord/PROOF_ROUTE.md`,
Section 2, item 5. DAG node: `G14B1_PlanarLiouville`.

The source omits the determinant calculation in the bridge from return multipliers
to the divergence integral. This module states the generic matrix identity used by
`G14B_ReturnMultiplierIdentity`. Its agent-written proof plan uses the two-by-two
determinant and a scalar integrating factor, with the original time variable.
-/

namespace Hilbert16

/-- A normalized planar variational matrix has determinant equal to the positive
exponential of the integral of its coefficient's trace.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
last sentence of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
The source does not supply this analytic bridge. The following is the complete
agent expansion recorded in DAG node `G14B1_PlanarLiouville`.

The functions are total but their regularity is required only on the open interval
`L`. The equation uses ordinary matrix multiplication, and the conclusion uses
Mathlib's determinant, trace, real exponential, and Lebesgue interval integral.
The coefficient may depend on time. Invertibility of `J` is a consequence, not
a hypothesis. The conclusion includes both endpoints, including the case `T = 0`.

Proof (to be formalized in stage 3):

1. For `t ∈ L`, write `jᵢⱼ(s) = J(s) i j` and `aᵢⱼ(s) = A(s) i j`.
   Apply `hasDerivAt_pi` twice to the matrix derivative hypothesis. Expanding
   matrix multiplication over `Fin 2` gives
   `jᵢⱼ'(t) = aᵢ₀(t) * j₀ⱼ(t) + aᵢ₁(t) * j₁ⱼ(t)`.
   Thus each entry is differentiable and continuous on `L`.

2. Put `d(s) = det J(s)` and `b(s) = trace A(s)`. By `Matrix.det_fin_two`,
   `d = j₀₀ * j₁₁ - j₀₁ * j₁₀`. The product and subtraction rules give
   `d' = (a₀₀*j₀₀+a₀₁*j₁₀)*j₁₁ + j₀₀*(a₁₀*j₀₁+a₁₁*j₁₁)
       - (a₀₀*j₀₁+a₀₁*j₁₁)*j₁₀ - j₀₁*(a₁₀*j₀₀+a₁₁*j₁₀)`.
   Here all entries are evaluated at the same time. Commutativity cancels
   the two terms involving `a₀₁` and the two involving `a₁₀`, leaving
   `(a₀₀+a₁₁)*(j₀₀*j₁₁-j₀₁*j₁₀) = b*d`. This is the actual derivative
   of `d`, with no division by `d` or `J`. Also `J(0) = 1` gives `d(0) = 1`.

3. Coordinate continuity of `A` and the two-term trace formula give continuity
   of `b` on `L`. For `t ∈ [0,T]`, restrict it to `[0,t] ⊆ L` and apply
   `ContinuousOn.intervalIntegrable_of_Icc` to obtain interval integrability
   from `0` to `t`. Openness of `L` gives continuity at `t`. The exact lemma
   `ContinuousOn.stronglyMeasurableAtFilter` gives strong measurability at
   the neighborhood filter of `t`. These three facts hold also at the endpoints;
   no regularity or measurability of `b` outside `L` is required.

4. Define `B(t) = ∫ s in 0..t, b(s)` using the original coefficient.
   Apply `intervalIntegral.integral_hasDerivAt_right` with the three premises
   from step 3. For every `t ∈ [0,T]`, it gives `B'(t) = b(t)` and hence
   continuity at `t`. The same-endpoint integral gives `B(0) = 0`.
   Its derivative at zero is `b(0)`, which need not vanish. No extension of
   the integrand or change of time variable occurs.

5. Set `H(t) = d(t) * exp(-B(t))`. Negation and the scalar chain rule,
   using `Real.hasDerivAt_exp`, give derivative `exp(-B(t)) * (-b(t))`
   for its second factor. The product rule then gives
   `H'(t) = (b(t)*d(t))*exp(-B(t)) + d(t)*(exp(-B(t))*(-b(t))) = 0`
   for every `t ∈ [0,T]`. These derivative statements also imply continuity
   of `H` on every closed subinterval `[0,t]` of `[0,T]`.

6. Fix `t ∈ [0,T]`. At `t = 0`, the initial value and `Real.exp_zero`
   give `d(0) = exp(B(0))` and `H(0) = 1`. If `t > 0`, apply
   `exists_hasDerivAt_eq_slope` to `H` on `[0,t]`, with derivative function
   identically zero. It gives `0 = (H(t)-H(0))/(t-0)`. Since `t ≠ 0`,
   multiplication gives `H(t) = H(0) = 1`. The mean-value theorem is never
   applied to a degenerate interval, so this covers `T = 0` as well.

7. From `d(t)*exp(-B(t)) = 1`, use `Real.exp_neg` and multiply by
   `exp(B(t))`, which is nonzero by `Real.exp_pos`. It follows that
   `d(t) = exp(B(t))`. Positivity follows again from `Real.exp_pos`.
   Substituting `d`, `B`, and `b` gives precisely the claimed formula.
   Matrices at different times need not commute; no matrix exponential
   solution formula or previously known inverse of `J` was used.
-/
theorem planarLiouville
    (T : ℝ) (hT : 0 ≤ T)
    (L : Set ℝ) (hL_open : IsOpen L) (hL_interval : Set.OrdConnected L)
    (hsegment : Set.Icc 0 T ⊆ L)
    (A J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ContinuousOn A L) (hJ_zero : J 0 = 1)
    (hJ_deriv : ∀ t ∈ L, HasDerivAt J (A t * J t) t) :
    ∀ t ∈ Set.Icc 0 T,
      Matrix.det (J t) = Real.exp (∫ s in (0 : ℝ)..t, Matrix.trace (A s)) ∧
        0 < Matrix.det (J t) := by
  let b : ℝ → ℝ := fun t ↦ Matrix.trace (A t)
  let d : ℝ → ℝ := fun t ↦ Matrix.det (J t)
  have hd : ∀ t ∈ L, HasDerivAt d (b t * d t) t := by
    intro t ht
    have hc : ∀ i j : Fin 2,
        HasDerivAt (fun s ↦ J s i j) ((A t * J t) i j) t :=
      fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp (hJ_deriv t ht) i) j
    have hdet := ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    convert hdet using 1
    · simp only [d, Matrix.det_fin_two, Pi.mul_def, Pi.sub_def]
    · simp only [b, d, Matrix.det_fin_two, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hb : ContinuousOn b L := by
    have hc : ∀ i j : Fin 2, ContinuousOn (fun t ↦ A t i j) L :=
      fun i j ↦ (continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hA)
    simpa only [b, Matrix.trace_fin_two, Pi.add_def] using (hc 0 0).add (hc 1 1)
  let B : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b s
  have hB : ∀ t ∈ Set.Icc 0 T, HasDerivAt B (b t) t := by
    intro t ht
    have hbt : ContinuousOn b (Set.Icc 0 t) :=
      hb.mono (hL_interval.out (hsegment ⟨le_rfl, hT⟩) (hsegment ht))
    exact intervalIntegral.integral_hasDerivAt_right
      (hbt.intervalIntegrable_of_Icc ht.1)
      (hb.stronglyMeasurableAtFilter hL_open t (hsegment ht))
      (hb.continuousAt (hL_open.mem_nhds (hsegment ht)))
  let H : ℝ → ℝ := fun t ↦ d t * Real.exp (-B t)
  have hH : ∀ t ∈ Set.Icc 0 T, HasDerivAt H 0 t := by
    intro t ht
    have hexp := (Real.hasDerivAt_exp (-B t)).comp t (hB t ht).neg
    convert (hd t (hsegment ht)).mul hexp using 1
    · simp only [H, Pi.mul_def, Pi.neg_def, Function.comp_def]
    · simp only [Function.comp_apply, Pi.neg_apply]
      ring
  have hH0 : H 0 = 1 := by simp [H, d, B, hJ_zero]
  intro t ht
  have hHt : H t = 1 := by
    by_cases ht0 : t = 0
    · simpa only [ht0] using hH0
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hcont : ContinuousOn H (Set.Icc 0 t) := by
        intro s hs
        exact (hH s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) htpos hcont
        (fun s hs ↦ hH s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have heq : H t - H 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr htpos.ne')
      exact (sub_eq_zero.mp heq).trans hH0
  have hformula : d t = Real.exp (B t) := by
    have hexp_ne := ne_of_gt (Real.exp_pos (B t))
    have heq : d t / Real.exp (B t) = 1 := by
      simpa only [H, Real.exp_neg, div_eq_mul_inv] using hHt
    exact (div_eq_one_iff_eq hexp_ne).mp heq
  refine ⟨hformula, ?_⟩
  change 0 < d t
  rw [hformula]
  exact Real.exp_pos (B t)

end Hilbert16
