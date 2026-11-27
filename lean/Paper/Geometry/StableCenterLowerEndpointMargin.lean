import Paper.Analysis.CompactHitLowerBoundary
import Paper.Geometry.StableFlightSectionBoundaryAvoidance

/-! # The precise lower-endpoint obstruction for transported stable hits

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The section and its lower endpoint are unchanged. The first result is conditional:
lower-endpoint avoidance of the base finite leg is exposed as a hypothesis, not
inferred from avoidance of the open section. Its contrapositive locates the remaining
obstruction. No continuity of the supplied center is assumed.
-/

open Set Filter
open scoped Topology
namespace Hilbert16

/-- Avoiding just the original lower endpoint on the early compact part of the base
reversed leg gives a local lower margin for all supplied hits.

Source: §2.4, finite transport into the stable saddle; DAG
G11_StableCenterLowerEndpointMargin. Let K=[0,L-gap/2]. Joint continuity and compactness
make c(q,t) different from sigma(y), uniformly for t in K and (q,y) close to (p,-R).
Choose a strictly between -R and both the upper end of this coordinate neighborhood
and h(p). Continuity keeps h(q)>a and tau(q)<L+gap/2. A supplied coordinate below a
cannot equal h(q); the competing-hit alternative then puts its hit in K and its
coordinate in the forbidden endpoint neighborhood, a contradiction.

This uses no upper margin and no continuity of m. Empty early intervals are allowed.
-/
theorem stableCenter_lowerMargin_of_endpoint_avoidance
    {Q E : Type*} [TopologicalSpace Q] [MetricSpace E]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (L δ R gap : ℝ) (hδ : 0 < δ) (hgap : 0 < gap)
    (c : Q → ℝ → E) (σ : ℝ → E) (τ m h : Q → ℝ)
    (hc : ContinuousOn (fun z : Q × ℝ ↦ c z.1 z.2) (U ×ˢ Ioo (-δ) (L + δ)))
    (hσ : ContinuousAt σ (-R)) (hτ : ContinuousAt τ p) (hτp : τ p = L)
    (hh : ContinuousAt h p) (hhp : -R < h p)
    (hm : ∀ q ∈ U, -R < m q)
    (hcompare : ∀ q ∈ U, m q = h q ∨ ∃ t ∈ Ioo 0 (τ q),
      gap ≤ τ q - t ∧ c q t = σ (m q))
    (hendpoint : ∀ t ∈ Icc 0 (L - gap / 2), c p t ≠ σ (-R)) :
    ∃ a : ℝ, -R < a ∧ ∀ᶠ q in 𝓝 p, a ≤ m q := by
  have havoid : ∀ᶠ z : Q × ℝ in 𝓝 (p, -R),
      ∀ t ∈ Icc 0 (L - gap / 2), c z.1 t ≠ σ z.2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hct : ContinuousAt (fun w : (Q × ℝ) × ℝ ↦ c w.1.1 w.2) ((p, -R), t) :=
      (hc.continuousAt ((hU.prod isOpen_Ioo).mem_nhds
        ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)).comp
          (continuous_fst.fst.prodMk continuous_snd).continuousAt
    have hst : ContinuousAt (fun w : (Q × ℝ) × ℝ ↦ σ w.1.2) ((p, -R), t) :=
      hσ.comp (f := fun w : (Q × ℝ) × ℝ ↦ w.1.2) (x := ((p, -R), t))
        continuous_fst.snd.continuousAt
    exact (hct.ne_iff_eventually_ne hst).mp (hendpoint t ht)
  obtain ⟨V, hV, I, hI, hVI⟩ := mem_nhds_prod_iff.mp havoid
  obtain ⟨l, u, hlu, hIu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  obtain ⟨a, ha, hau⟩ := exists_between (lt_min hlu.2 hhp)
  have hnearTime : ∀ᶠ q in 𝓝 p, τ q < L + gap / 2 :=
    hτ.eventually (isOpen_Iio.mem_nhds
      (show τ p < L + gap / 2 by rw [hτp]; linarith))
  have hnearHit : ∀ᶠ q in 𝓝 p, a < h q :=
    hh.eventually (isOpen_Ioi.mem_nhds (hau.trans_le (min_le_right _ _)))
  refine ⟨a, ha, ?_⟩
  filter_upwards [hU.mem_nhds hp, hV, hnearTime, hnearHit] with q hq hqV hqt hqh
  by_contra! hqa
  rcases hcompare q hq with heq | ⟨t, ht, htime, heq⟩
  · linarith
  · have hcoord : m q ∈ I := hIu
      ⟨hlu.1.trans (hm q hq), hqa.trans (hau.trans_le (min_le_left _ _))⟩
    exact hVI (show (q, m q) ∈ V ×ˢ I from ⟨hqV, hcoord⟩) t
      ⟨ht.1.le, by linarith⟩ heq

/-- Failure of a local lower margin forces an actual contact with the original lower
endpoint on the base finite leg. Source: §2.4. This is the contrapositive of the
compact endpoint-avoidance argument. It asserts a base contact, rather than merely
the possibility that coordinates approach the endpoint. It does not rule out that
contact using the frozen host geometry.
-/
theorem stableCenter_lowerEndpoint_contact_of_no_margin
    {Q E : Type*} [TopologicalSpace Q] [MetricSpace E]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (L δ R gap : ℝ) (hδ : 0 < δ) (hgap : 0 < gap)
    (c : Q → ℝ → E) (σ : ℝ → E) (τ m h : Q → ℝ)
    (hc : ContinuousOn (fun z : Q × ℝ ↦ c z.1 z.2) (U ×ˢ Ioo (-δ) (L + δ)))
    (hσ : ContinuousAt σ (-R)) (hτ : ContinuousAt τ p) (hτp : τ p = L)
    (hh : ContinuousAt h p) (hhp : -R < h p)
    (hm : ∀ q ∈ U, -R < m q)
    (hcompare : ∀ q ∈ U, m q = h q ∨ ∃ t ∈ Ioo 0 (τ q),
      gap ≤ τ q - t ∧ c q t = σ (m q))
    (hno : ¬ ∃ a : ℝ, -R < a ∧ ∀ᶠ q in 𝓝 p, a ≤ m q) :
    ∃ t ∈ Icc 0 (L - gap / 2), c p t = σ (-R) := by
  by_contra! havoid
  exact hno (stableCenter_lowerMargin_of_endpoint_avoidance U p hU hp L δ R gap
    hδ hgap c σ τ m h hc hσ hτ hτp hh hhp hm hcompare havoid)

/-- The accepted compact-escape conclusion makes the local lower margin equivalent
to local identification with the smooth selected hit. Source: §2.4. The forward
direction excludes the escape disjunct; the reverse uses continuity of h and its
strict interior base value. Thus assuming a lower margin at the final parent step
would assume precisely the identification still needing a geometric proof.
-/
theorem stableCenter_lowerMargin_iff_eventuallyEq
    {Q : Type*} [TopologicalSpace Q] (p : Q) (R : ℝ) (m h : Q → ℝ)
    (hh : ContinuousAt h p) (hhp : -R < h p)
    (hescape : ∀ a : ℝ, -R < a → ∀ᶠ q in 𝓝 p, m q = h q ∨ m q < a) :
    (∃ a : ℝ, -R < a ∧ ∀ᶠ q in 𝓝 p, a ≤ m q) ↔ m =ᶠ[𝓝 p] h := by
  constructor
  · rintro ⟨a, ha, hnear⟩
    filter_upwards [hescape a ha, hnear] with q hq hqa
    exact hq.resolve_right (not_lt_of_ge hqa)
  · intro heq
    obtain ⟨a, ha, hah⟩ := exists_between hhp
    refine ⟨a, ha, ?_⟩
    filter_upwards [heq, hh.eventually (isOpen_Ioi.mem_nhds hah)] with q hq hqa
    exact hq ▸ hqa.le

/-- The accepted compact boundary alternative and lower-endpoint avoidance together
identify the supplied hit with the smooth selector. Source: §2.4. All extra endpoint
information is in the last hypothesis; neither the supplied center nor the positive
input transition path is assumed continuous. The section is continuous on the wider
interval solely to include its original lower endpoint.
-/
theorem stableCenter_eventuallyEq_of_endpoint_avoidance
    {Q E : Type*} [TopologicalSpace Q] [MetricSpace E]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (L δ R ε gap width : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hgap : 0 < gap)
    (hwidth : R < width)
    (c : Q → ℝ → E) (σ : ℝ → E) (τ m h : Q → ℝ)
    (hc : ContinuousOn (fun z : Q × ℝ ↦ c z.1 z.2) (U ×ˢ Ioo (-δ) (L + δ)))
    (hσ : ContinuousOn σ (Ioo (-width) width))
    (hτ : ContinuousAt τ p) (hτp : τ p = L)
    (hm : ∀ q ∈ U, -R < m q) (hupper : ∀ q ∈ U, m q + ε ≤ R)
    (hbase : ∀ t ∈ Ico 0 L, ∀ y ∈ Ioo (-R) R, c p t ≠ σ y)
    (hcompare : ∀ q ∈ U, m q = h q ∨ ∃ t ∈ Ioo 0 (τ q),
      gap ≤ τ q - t ∧ c q t = σ (m q))
    (hendpoint : ∀ t ∈ Icc 0 (L - gap / 2), c p t ≠ σ (-R)) :
    m =ᶠ[𝓝 p] h := by
  rcases compactHitLowerBoundaryAlternative U p hU hp L δ R ε gap hδ hε hgap
      c σ τ m h hc (fun y hy ↦ hσ.continuousAt (isOpen_Ioo.mem_nhds
        ⟨(neg_lt_neg hwidth).trans_le hy.1, hy.2.trans hwidth⟩)) hτ hτp
      (fun q hq ↦ ⟨hm q hq, hupper q hq⟩) hbase hcompare with heq | ⟨t, ht, heq⟩
  · exact heq
  · exact False.elim (hendpoint t ht heq)

namespace SeparatrixGap
open Hilbert16Target (Plane)

/-- A contact with the lower endpoint forces every negative-time probe through that
same endpoint into the original incoming corridor. Source: §2.4. Apply the accepted
endpoint-corridor localization, then use injectivity of the wider tube to identify
its endpoint coordinate with -S.radius. Hence a single excluded lower probe at the
base parameter suffices; upper probes and nearby-parameter probe separation are not
needed for the lower-margin argument.
-/
theorem stableHalfOrbit_lowerEndpoint_backward_corridor
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)}
    {S : SignedSection} (B : BranchRoute U V Ω S) (p : Q) (hp : p ∈ U)
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × Plane))
    (hX : ContDiff ℝ 1 (V p)) (lo hi r : ℝ) (hlo : lo < 0) (hhi : 0 < hi)
    (hr : r ∈ Ioo (-S.radius) S.radius)
    (hsource : ∀ t ∈ Ioo lo hi, ∀ a ∈ Icc (-S.radius) S.radius,
      (p, (t, a)) ∈ e.source)
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1)
    (hsection : ∀ a ∈ Icc (-S.radius) S.radius,
      (e (p, (0, a))).2 = S.parametrization a)
    (hode : ∀ t ∈ Ioo lo hi, ∀ a ∈ Icc (-S.radius) S.radius,
      HasDerivAt (fun b ↦ (e (p, (b, a))).2) (V p (e (p, (t, a))).2) t)
    (hclosure : closure S.image = S.parametrization '' Icc (-S.radius) S.radius)
    (γ : ℝ → Plane) (hγ : IsIntegralCurveOn γ (fun _ ↦ V p) (Ici 0))
    (hstart : γ 0 = S.parametrization r) (τ : ℝ)
    (htail : ∀ t, τ ≤ t → γ t ∈ Metric.ball (B.equilibrium p) B.radius)
    (hcorridor : ∀ t ∈ Icc 0 τ, γ t ∈ B.corridor)
    (havoid : ∀ t > 0, γ t ∉ S.image) :
    ∀ t > 0, γ t = S.parametrization (-S.radius) →
      t ∈ Ico (hi - lo) τ ∧ ∀ b ∈ Ioo lo 0,
        (e (p, (b, -S.radius))).2 ∈ B.corridor := by
  intro t ht hcontact
  have hleft : -S.radius ∈ Icc (-S.radius) S.radius :=
    ⟨le_rfl, by linarith [S.radius_pos]⟩
  have hclosed : γ t ∈ closure S.image := by
    rw [hclosure]
    exact ⟨-S.radius, hleft, hcontact.symm⟩
  obtain ⟨htime, a, ha, heq, hseg⟩ := stableHalfOrbit_endpoint_backward_corridor
    B p hp e hX lo hi r hlo hhi hr hsource hparam hsection hode hclosure
    γ hγ hstart τ htail hcorridor havoid t ht hclosed
  have haS : a ∈ Icc (-S.radius) S.radius := by
    rcases ha with rfl | rfl
    · exact hleft
    · exact ⟨by linarith [S.radius_pos], le_rfl⟩
  have he : e (p, (0, a)) = e (p, (0, -S.radius)) :=
    Prod.ext ((hparam _ (hsource 0 ⟨hlo, hhi⟩ a haS)).trans
      (hparam _ (hsource 0 ⟨hlo, hhi⟩ (-S.radius) hleft)).symm)
      ((hsection a haS).trans (heq.symm.trans
        (hcontact.trans (hsection (-S.radius) hleft).symm)))
  have hai : a = -S.radius := congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.2)
    (e.injOn (hsource 0 ⟨hlo, hhi⟩ a haS)
      (hsource 0 ⟨hlo, hhi⟩ (-S.radius) hleft) he)
  subst a
  exact ⟨htime, fun b hb ↦ (hseg b hb).2⟩

end SeparatrixGap

end Hilbert16
