import Paper.Geometry.StableHalfOrbitBoundaryObstruction
import Paper.Analysis.FlowTubeReturnTime

/-! # Backward tube segments forced by stable section-boundary contacts

Source: manuscript §2.3, lines 239–250, and §2.4, lines 253–280;
PROOF_ROUTE Section 2, items 3–5. The original section and incoming corridor are retained.
The main result is a necessary condition for a boundary contact, not an unconditional
exclusion. The final corollaries explicitly expose the extra geometric separation needed.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Every closed-section contact forces the entire negative-time tube segment through
one endpoint into the actual incoming corridor.

Source: §2.4, finite regular transport. The return-time bound gives `hi-lo ≤ t`.
The section-free tail and open-section avoidance identify an endpoint and give `t < τ`.
For `lo < b < 0`, the interval `[t+b,t]` lies in `[0,τ]`. Compare the supplied curve
backwards from time `t` with the tube line through the contacted endpoint, using ODE
uniqueness. Thus even the fixed probe at `b = lo/2` must belong to the corridor.
This is stronger than requiring just the endpoint itself to be in that corridor.
No containment of the corridor in the tube target is assumed.
-/
theorem stableHalfOrbit_endpoint_backward_corridor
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
    ∀ t > 0, γ t ∈ closure S.image →
      t ∈ Ico (hi - lo) τ ∧ ∃ a : ℝ,
        (a = -S.radius ∨ a = S.radius) ∧ γ t = S.parametrization a ∧
        ∀ b ∈ Ioo lo 0, γ (t + b) = (e (p, (b, a))).2 ∧
          (e (p, (b, a))).2 ∈ B.corridor := by
  have hreturn (t : ℝ) (ht : 0 < t) (hc : γ t ∈ closure S.image) : hi - lo ≤ t := by
    rw [hclosure] at hc
    obtain ⟨a, ha, heq⟩ := hc
    have hpair (c : ℝ) (hc : c ∈ ({r, a} : Set ℝ)) :
        c ∈ Icc (-S.radius) S.radius := by
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨hr.1.le, hr.2.le⟩
      · exact Set.mem_singleton_iff.mp hc ▸ ha
    exact integralCurve_flowTube_return_time e p (V p) hX lo hi r a hlo hhi
      (fun t ht c hc ↦ hsource t ht c (hpair c hc)) hparam
      (fun t ht c hc ↦ hode t ht c (hpair c hc)) γ hγ
      (hstart.trans (hsection r ⟨hr.1.le, hr.2.le⟩).symm) t ht
      (heq.symm.trans (hsection a ha).symm)
  have hboundary := stableHalfOrbitBoundaryObstruction B p hp γ τ hi htail hcorridor
    havoid hclosure (by
      intro t ht hc
      have := hreturn t ht.1 hc
      linarith [ht.2])
  intro t ht hc
  obtain ⟨htime, _, hend⟩ := hboundary t ht hc
  have hbound := hreturn t ht hc
  have haExists : ∃ a : ℝ, (a = -S.radius ∨ a = S.radius) ∧
      a ∈ Icc (-S.radius) S.radius ∧ γ t = S.parametrization a := by
    rcases hend with he | he
    · exact ⟨-S.radius, Or.inl rfl, ⟨le_rfl, by linarith [S.radius_pos]⟩, he⟩
    · exact ⟨S.radius, Or.inr rfl, ⟨by linarith [S.radius_pos], le_rfl⟩, he⟩
  obtain ⟨a, haend, ha, he⟩ := haExists
  refine ⟨⟨hbound, htime.2⟩, a, haend, he, ?_⟩
  intro b hb
  have htb : 0 < t + b := by linarith [hb.1]
  have hbt : t + b ≤ t := by linarith [hb.2]
  have hshift (w : ℝ) (hw : w ∈ Icc (t + b) t) : w - t ∈ Ioo lo hi :=
    ⟨by linarith [hw.1, hb.1], by linarith [hw.2]⟩
  have hd (w : ℝ) (hw : w ∈ Icc (t + b) t) :
      HasDerivAt (fun v ↦ (e (p, (v - t, a))).2)
        (V p (e (p, (w - t, a))).2) w := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hode (w - t) (hshift w hw) a ha).scomp w ((hasDerivAt_id w).sub_const t)
  have hsub : Icc (t + b) t ⊆ Ici 0 := fun _ hw ↦ htb.le.trans hw.1
  have hback := continuousEndpointUniqueness univ (V p) isOpen_univ hX.contDiffOn
    (Icc (t + b) t) ordConnected_Icc t ⟨hbt, le_rfl⟩ γ
    (fun w ↦ (e (p, (w - t, a))).2) (hγ.mono hsub).continuousOn
    (fun w hw ↦ (hd w hw).continuousAt.continuousWithinAt)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun w hw ↦ (hγ.mono hsub w (interior_subset hw)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hw))
    (fun w hw ↦ hd w (interior_subset hw))
    (by simpa only [sub_self] using he.trans (hsection a ha).symm)
  have heq : γ (t + b) = (e (p, (b, a))).2 := by
    simpa only [add_sub_cancel_left] using hback ⟨le_rfl, hbt⟩
  exact ⟨heq, heq ▸ hcorridor (t + b) ⟨htb.le, hbt.trans htime.2.le⟩⟩

/-- A single missing negative-time tube point at each endpoint rules out all contacts.

Source: §2.4. Apply the preceding necessary condition at the excluded probe. The
geometric separation is an explicit hypothesis; the frozen parent does not supply it.
The two probe times may be different, and no whole-corridor support inclusion is needed.
-/
theorem closedSection_avoidance_of_endpoint_probes
    {Q : Type*} [TopologicalSpace Q] (S : SignedSection) (C : Set Plane)
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × Plane)) (p : Q)
    (γ : ℝ → Plane) (lo : ℝ)
    (hforced : ∀ t > 0, γ t ∈ closure S.image →
      ∃ a : ℝ, (a = -S.radius ∨ a = S.radius) ∧
        ∀ b ∈ Ioo lo 0, (e (p, (b, a))).2 ∈ C)
    (hprobes : ∀ a : ℝ, a = -S.radius ∨ a = S.radius →
      ∃ b ∈ Ioo lo 0, (e (p, (b, a))).2 ∉ C) :
    ∀ t > 0, γ t ∉ closure S.image := by
  intro t ht hc
  obtain ⟨a, ha, hmem⟩ := hforced t ht hc
  obtain ⟨b, hb, hnot⟩ := hprobes a ha
  exact hnot (hmem b hb)

/-- Negative-time probes miss the forward nominal core of the same injective tube.

Source: §2.3–2.4, choosing the incoming compact corridor around a finite reference
arc. The tube gives inverse time `b < 0` at the probe and nonnegative inverse time
on the reference core, so equality is impossible. The compact thickening step can
therefore be performed in the complement of the two probes. This lemma does not
assert that an already supplied corridor was chosen with that restriction.
-/
theorem negative_probe_not_mem_forward_core
    {Q : Type*} [TopologicalSpace Q]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × Plane)) (p : Q)
    (b a L r : ℝ) (hb : b < 0) (hprobe : (p, (b, a)) ∈ e.source)
    (hcore : ∀ t ∈ Icc 0 L, (p, (t, r)) ∈ e.source)
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1) :
    (e (p, (b, a))).2 ∉ (fun t ↦ (e (p, (t, r))).2) '' Icc 0 L := by
  rintro ⟨t, ht, he⟩
  have heq : e (p, (b, a)) = e (p, (t, r)) :=
    Prod.ext ((hparam _ hprobe).trans (hparam _ (hcore t ht)).symm) he.symm
  have hc := congrArg e.symm heq
  rw [e.left_inv hprobe, e.left_inv (hcore t ht)] at hc
  have htime := congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.1) hc
  dsimp at htime
  linarith [ht.1]

/-- Exclusion of the two fixed endpoint probes persists near a parameter.

Source: §2.3–2.4, shrinking parameter neighborhoods in the regular corridor
construction. A compact corridor is closed. Continuity of the two tube evaluations
preserves membership in its open complement; intersect the two resulting neighborhoods.
The nominal exclusions still have to be established when choosing that corridor.
-/
theorem endpoint_probes_avoid_corridor_near
    {Q : Type*} [TopologicalSpace Q] (S : SignedSection) (C : Set Plane)
    (hC : IsClosed C) (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × Plane))
    (p : Q) (b : ℝ)
    (hcont : ∀ a : ℝ, a = -S.radius ∨ a = S.radius →
      ContinuousAt (fun q ↦ (e (q, (b, a))).2) p)
    (havoid : ∀ a : ℝ, a = -S.radius ∨ a = S.radius →
      (e (p, (b, a))).2 ∉ C) :
    ∃ W : Set Q, IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W, ∀ a : ℝ, a = -S.radius ∨ a = S.radius →
        (e (q, (b, a))).2 ∉ C := by
  have hleft : ∀ᶠ q in 𝓝 p, (e (q, (b, -S.radius))).2 ∉ C :=
    (hcont _ (Or.inl rfl)).preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds (havoid _ (Or.inl rfl)))
  have hright : ∀ᶠ q in 𝓝 p, (e (q, (b, S.radius))).2 ∉ C :=
    (hcont _ (Or.inr rfl)).preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds (havoid _ (Or.inr rfl)))
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp (hleft.and hright)
  refine ⟨W, hW, hpW, ?_⟩
  intro q hq a ha
  rcases ha with rfl | rfl
  · exact (hWsub hq).1
  · exact (hWsub hq).2

end Hilbert16.SeparatrixGap
