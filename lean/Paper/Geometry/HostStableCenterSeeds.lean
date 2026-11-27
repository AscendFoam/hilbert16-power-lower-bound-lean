import Paper.Geometry.HalfOrbitSaddleSeeds
import Paper.Geometry.HostSectionGaps
import Paper.Geometry.HostSourceSmoothness
import Paper.Analysis.ContinuousEndpointUniqueness

/-! # Smooth seeds on each supplied host stable half-orbit
Source: manuscript §2.3 lines 232–250 and §2.4 lines 265–280.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostSectionGaps
open HostSourceFamily
open Hilbert16Target (Plane)

/-- At any allowed parameter, the supplied stable half-orbit admits a smooth family
of seeds with forward tails inside its original section-free ball.

Source: manuscript §2.3 lines 232–250 and §2.4 lines 265–280.
DAG: G11_HostStableCenterSeeds.

Proof: the positive unit multiples in incoming_direction force one constant ray.
Take the actual stable_hit witness. Uniqueness against a constant equilibrium
curve proves its field never vanishes, since its initial point lies in the regular
corridor. Translate the base parameter to zero and apply the forward half-orbit
seed theorem in the prescribed incoming ball. Translate parameters back. The
new tails avoid the entire original section by the ball-disjointness field.
This only constructs seeds: identifying the transported smooth hit with the
supplied center still requires control of the finite leg and section endpoints.
-/
theorem hostStableCenterSeeds {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T) (e : Edge s) (p : Parameters s) (hp : p ∈ D.parameters) :
    ∃ (γ : ℝ → Plane) (W : Set (Parameters s)) (L : ℝ)
      (b : Parameters s → Plane) (ζ : Parameters s → ℝ → Plane),
      IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Ici 0) ∧
      γ 0 = (D.localData e).crossSection.parametrization (movingCenter D p e) ∧
      (∀ t > 0, γ t ∉ (D.localData e).crossSection.image) ∧
      IsOpen W ∧ p ∈ W ∧ W ⊆ D.parameters ∧ 0 < L ∧
      ContDiffOn ℝ ∞ b W ∧ b p = γ L ∧
      (∀ t ≥ 0, parameterField d T p (γ t) ≠ 0) ∧
      ∀ q ∈ W, ζ q 0 = b q ∧
        (∀ t ≥ 0, HasDerivAt (ζ q) (parameterField d T q (ζ q t)) t) ∧
        (∀ t ≥ 0,
          ζ q t ∈ Metric.ball (vertexPoint d (ChebyshevGeometry.next e))
            (D.localData e).incoming.radius ∧
          ζ q t ≠ vertexPoint d (ChebyshevGeometry.next e) ∧
          ζ q t ∉ (D.localData e).crossSection.image) ∧
        Tendsto (ζ q) atTop (𝓝 (vertexPoint d (ChebyshevGeometry.next e))) ∧
        Tendsto (fun t ↦ ‖ζ q t - vertexPoint d (ChebyshevGeometry.next e)‖⁻¹ •
          (ζ q t - vertexPoint d (ChebyshevGeometry.next e))) atTop
          (𝓝 ((D.localData e).incoming.ray q)) := by
  let B := (D.localData e).incoming
  let a := vertexPoint d (ChebyshevGeometry.next e)
  have hend (q : Parameters s) (hq : q ∈ D.parameters) : B.equilibrium q = a :=
    D.incoming_endpoint e q hq
  have hzero (q : Parameters s) (hq : q ∈ D.parameters) : parameterField d T q a = 0 := by
    rw [← hend q hq]
    exact B.equilibrium_zero q hq
  have hnormalize (q : Parameters s) (hq : q ∈ D.parameters) :
      B.ray q = ‖-deriv (edgePoint d e) 1‖⁻¹ • (-deriv (edgePoint d e) 1) := by
    obtain ⟨c, hc, he⟩ := D.incoming_direction e q hq
    have hn : c * ‖-deriv (edgePoint d e) 1‖ = 1 := by
      simpa only [B, he, norm_smul, Real.norm_eq_abs, abs_of_pos hc] using B.ray_unit q hq
    have hv : ‖-deriv (edgePoint d e) 1‖ ≠ 0 := by intro hz; simp [hz] at hn
    have hc' : c = ‖-deriv (edgePoint d e) 1‖⁻¹ := (mul_eq_one_iff_eq_inv₀ hv).mp hn
    simpa only [hc'] using he
  have hrayConst (q : Parameters s) (hq : q ∈ D.parameters) : B.ray q = B.ray p :=
    (hnormalize q hq).trans (hnormalize p hp).symm
  obtain ⟨_, τ, γ, hτ, hγ, hstart, hlim, hray, _, hcorridor, havoid⟩ :=
    (D.localData e).stable_hit p hp
  have hreg (t : ℝ) (ht : 0 ≤ t) : parameterField d T p (γ t) ≠ 0 := by
    intro heq
    have hc : EqOn γ (fun _ ↦ γ t) (Ici 0) :=
      continuousEndpointUniqueness univ (parameterField d T p) isOpen_univ
        (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).of_le
          (by simp)).contDiffOn (Ici 0) inferInstance t ht γ (fun _ ↦ γ t)
        hγ.continuousOn continuousOn_const (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
        (fun x hx ↦ (hγ x (interior_subset hx)).hasDerivAt
          (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset))
        (fun x _ ↦ by simpa only [heq] using hasDerivAt_const x (γ t)) rfl
    have hτpos : 0 ≤ τ := B.timeMin_pos.le.trans hτ.1.le
    exact B.corridor_regular p hp (γ 0) (hcorridor 0 ⟨le_rfl, hτpos⟩)
      ((congrArg (parameterField d T p) (hc (by simp))).trans heq)
  let U : Set (Parameters s) := {q | p + q ∈ D.parameters}
  have hU : IsOpen U := (D.localData e).parameters_open.preimage
    (continuous_const.add continuous_id)
  have h0U : (0 : Parameters s) ∈ U := by simpa [U] using hp
  let X : Parameters s → Plane → Plane := fun q z ↦ parameterField d T (p + q) z
  have hX : ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ X z.1 z.2) (U ×ˢ univ) :=
    ((parameterField_contDiff d T).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).contDiffOn
  have heigen (q : Parameters s) (hq : q ∈ U) :
      fderiv ℝ (X q) a (B.ray p) = B.rate (p + q) • B.ray p := by
    have h := B.eigenvector (p + q) hq
    rw [hend (p + q) hq, hrayConst (p + q) hq] at h
    exact h
  have hopp (q : Parameters s) (hq : q ∈ U) : ∃ (r : ℝ) (w : Plane),
      0 < r ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w := by
    obtain ⟨r, w, hr, hw, he⟩ := B.opposite_eigenvalue (p + q) hq
    have hn := (D.localData e).incoming_rate_neg (p + q) hq
    have hrpos : 0 < r := (mul_neg_iff.mp hr).resolve_left (fun h ↦ (not_lt_of_ge hn.le) h.1) |>.2
    refine ⟨r, w, hrpos, hw, ?_⟩
    rwa [hend (p + q) hq] at he
  obtain ⟨W₀, L, b₀, ζ₀, hW₀, h0W₀, hW₀U, hL, hb₀, hb₀0, _, hζ₀⟩ :=
    SeparatrixGap.prescribedBallStableSeedsOn U hU h0U X hX a
      (fun q hq ↦ hzero (p + q) hq) (B.ray p) (B.ray_unit p hp)
      (fun q ↦ B.rate (p + q))
      (B.rate_continuous.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hq ↦ hq))
      (fun q hq ↦ (D.localData e).incoming_rate_neg (p + q) hq) heigen hopp γ
      (by simpa only [X, add_zero] using hγ)
      (by simpa only [X, add_zero] using hreg)
      (by simpa only [D.incoming_endpoint e p hp] using hlim)
      (by simpa only [D.incoming_endpoint e p hp] using hray) B.radius B.radius_pos
  let W : Set (Parameters s) := {q | q - p ∈ W₀}
  refine ⟨γ, W, L, fun q ↦ b₀ (q - p), fun q ↦ ζ₀ (q - p), hγ, hstart,
    havoid, hW₀.preimage (continuous_id.sub continuous_const), ?_, ?_, hL,
    hb₀.comp (contDiff_id.sub contDiff_const).contDiffOn (fun _ hq ↦ hq),
    by simpa using hb₀0, hreg, ?_⟩
  · simpa [W] using h0W₀
  · intro q hq
    simpa only [U, mem_ofPred_eq, add_sub_cancel] using hW₀U hq
  · intro q hq
    obtain ⟨hζ0, hζode, hζball, hζlim, hζray⟩ := hζ₀ (q - p) hq
    have hqD : q ∈ D.parameters := by
      simpa only [U, mem_ofPred_eq, add_sub_cancel] using hW₀U hq
    refine ⟨hζ0, ?_, ?_, hζlim, ?_⟩
    · simpa only [X, add_sub_cancel] using hζode
    · intro t ht
      obtain ⟨hball, hne⟩ := hζball t ht
      refine ⟨hball, hne, ?_⟩
      exact Set.disjoint_left.mp (B.ball_avoids_section q hqD)
        (by simpa only [hend q hqD] using hball)
    · change Tendsto (fun t ↦ ‖ζ₀ (q - p) t - a‖⁻¹ • (ζ₀ (q - p) t - a))
        atTop (𝓝 (B.ray q))
      rw [hrayConst q hqD]
      exact hζray

end Hilbert16.HostSectionGaps
