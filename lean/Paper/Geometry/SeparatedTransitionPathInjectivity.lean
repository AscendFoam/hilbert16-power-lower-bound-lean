import Paper.Geometry.SeparatedTransitionSectorMonotonicity
import Paper.Geometry.TransitionPathUniqueness
import Paper.Analysis.SeparatedThreePieceInjectivity

/-! # Full supported-path injectivity and uniqueness for equal outputs
Source: manuscript §2.4, endpoint comparison; PROOF_ROUTE Section 2 items 4–5.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Under exactly the original separated geometry, every supported transition is
injective on its full flight interval. Two transitions with the same input AND output
therefore have equal durations. Source: §2.4, endpoint comparison expanded here.

Sector monotonicity gives middle-piece injectivity. Incoming/outgoing separation at
the same corner follows from the cyclic successor having no fixed point. Propagating
any repeated point by autonomous uniqueness then contradicts one of these properties.
For equal outputs, common-path uniqueness puts the two endpoints at the same point
on the longer path; its injectivity identifies the times. This does not identify
outputs of different transitions, and does not prove whole-section avoidance.
-/
theorem separatedTransition_path_injective {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (ε buffer : ℝ) (R : TransitionMaps D N)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ)
    (hgeom :
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (closure (N.incoming k)) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ N.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ N.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) ∧
      (∀ e, ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) →
        ∀ t ∈ Icc 0 L,
          ((tube e).symm (p, path t)).2.1 = ((tube e).symm (p, path 0)).2.1 + t ∧
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2)) :
    (∀ p ∈ D.parameters, ∀ k x y L path,
      IsTransition D N p k x y L path → InjOn path (Icc 0 L)) ∧
    (∀ p ∈ D.parameters, ∀ k x y L₁ L₂ α β,
      IsTransition D N p k x y L₁ α →
      IsTransition D N p k x y L₂ β → L₁ = L₂) := by
  have hall : ∀ p ∈ D.parameters, ∀ k x y L path,
      IsTransition D N p k x y L path → InjOn path (Icc 0 L) := by
    intro p hp k x y L path ht
    obtain ⟨_, _, _, _, _, hode, _, _, entry, exit, he, hex, hxL, hin, hmid, hout⟩ := ht
    have hsub : Icc entry exit ⊆ Icc (0 : ℝ) L :=
      fun t ht ↦ ⟨he.le.trans ht.1, ht.2.trans hxL.le⟩
    have hinj := (separatedTransition_sector_monotonicity D₀ D N ε buffer R H
      u v speed A B tube lo hi width hgeom p hp k path entry exit
      (hode.mono hsub) hmid).2.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hinout, _⟩ := hgeom
    have hnext : k ≠ ChebyshevGeometry.next k := by
      intro heq
      have hh := congrArg Fin.val heq
      change k.val = (k.val + 1) % ChebyshevGeometry.size s at hh
      have hs : 2 ≤ ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
      have hk := k.isLt
      by_cases hlt : k.val + 1 < ChebyshevGeometry.size s
      · rw [Nat.mod_eq_of_lt hlt] at hh
        omega
      · have heq : k.val + 1 = ChebyshevGeometry.size s := by omega
        rw [heq, Nat.mod_self] at hh
        omega
    have hX : ContDiff ℝ 1 (parameterField d T p) :=
      (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp))
    exact integralCurveOn_injOn_of_separated_pieces hX hode he.le hex.le hxL.le
      (fun t ht ↦ hin t ht) (fun t ht ↦ hout t ht)
      ((hinout k k hnext).mono subset_closure subset_closure) hinj
  refine ⟨hall, ?_⟩
  intro p hp k x y L₁ L₂ α β h₁ h₂
  have hcompare {La Lb : ℝ} {a b : ℝ → Plane}
      (ha : IsTransition D N p k x y La a)
      (hb : IsTransition D N p k x y Lb b) (hle : La ≤ Lb) : La = Lb := by
    have hab : a La = b La := transitionPath_eqOn ha hb
      ⟨ha.2.2.2.2.1.le, le_min le_rfl hle⟩
    have hend : b La = b Lb := hab.symm.trans
      (ha.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.1.symm)
    exact hall p hp k x y Lb b hb ⟨ha.2.2.2.2.1.le, hle⟩
      ⟨hb.2.2.2.2.1.le, le_rfl⟩ hend
  rcases le_total L₁ L₂ with hle | hle
  · exact hcompare h₁ h₂ hle
  · exact (hcompare h₂ h₁ hle).symm

end Hilbert16.HostCyclicPassage
