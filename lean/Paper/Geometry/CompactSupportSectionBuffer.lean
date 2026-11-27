import Paper.Geometry.CyclicCompactSupports
import Paper.Geometry.HostEdgeIncidence

/-! # A reserved section patch for arbitrary compact cyclic supports

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The argument applies after the corner supports have acquired their nominal chart boxes.
Only compactness, the nonincidence exclusions and continuity of the fixed section are used.
-/

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Reserve a closed patch on any physical section, below any prescribed positive bound.

Source: §2.4, lines 253–280, finite separation in the omitted neighborhood construction.
DAG: G11B_CompactSupportSectionBuffer.

Proof: the section origin on edge e belongs to the outgoing support at e and the incoming
support at next e. These indices differ, including when s=0. For each corner, at least one
of those two supports is nonincident, so the origin cannot belong to that corner. Incoming
and outgoing pairwise separation exclude all other regular supports. The finite union of
these forbidden compact sets is closed. Continuity of the section at zero gives an open
interval avoiding it. Halve the minimum of its radius, the original section radius and the
prescribed positive bound to obtain a closed patch with strict margins. No property of the
field, a tube, or a perturbed orbit is required. -/
theorem CompactSupports.exists_section_buffer
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (K : CompactSupports D) (e : Edge s)
    (bound : ℝ) (hbound : 0 < bound)
    (hii : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l))
    (hoo : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l))
    (hic : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l))
    (hoc : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)) :
    ∃ b : ℝ, 0 < b ∧ b < bound ∧ b < (D.localData e).crossSection.radius ∧
      (∀ k, Disjoint (K.corner k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) ∧
      (∀ k, k ≠ ChebyshevGeometry.next e → Disjoint (K.incoming k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) ∧
      (∀ k, k ≠ e → Disjoint (K.outgoing k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) := by
  have hnext : ChebyshevGeometry.next e ≠ e := by
    intro he
    have hh := congrArg Fin.val he
    change (e.val + 1) % ChebyshevGeometry.size s = e.val at hh
    have hs : 2 ≤ ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
    have he : e.val < ChebyshevGeometry.size s := e.isLt
    by_cases hlt : e.val + 1 < ChebyshevGeometry.size s
    · rw [Nat.mod_eq_of_lt hlt] at hh
      omega
    · have heq : e.val + 1 = ChebyshevGeometry.size s := by omega
      rw [heq, Nat.mod_self] at hh
      omega
  let z := edgePoint d e (D.sectionPosition e)
  have hin : z ∈ K.incoming (ChebyshevGeometry.next e) := by
    have hh := K.incoming_reference (ChebyshevGeometry.next e)
      (D.sectionPosition e)
    simpa only [previous_next] using hh (by
      simpa only [previous_next, Set.mem_Icc] using
        And.intro (le_refl (D.sectionPosition e)) (D.incomingCut_mem e).1.le)
  have hout : z ∈ K.outgoing e :=
    K.outgoing_reference e _ ⟨(D.outgoingCut_mem e).2.le, le_rfl⟩
  let M : Set Plane := (⋃ k, K.corner k) ∪
    (⋃ k, ⋃ (_ : k ≠ ChebyshevGeometry.next e), K.incoming k) ∪
    (⋃ k, ⋃ (_ : k ≠ e), K.outgoing k)
  have hM : IsCompact M :=
    ((isCompact_iUnion K.corner_compact).union
      (Set.toFinite _ |>.isCompact_biUnion (fun k _ ↦ K.incoming_compact k))).union
      (Set.toFinite _ |>.isCompact_biUnion (fun k _ ↦ K.outgoing_compact k))
  have hz : z ∉ M := by
    rintro ((hz | hz) | hz)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      by_cases he : k = ChebyshevGeometry.next e
      · exact Set.disjoint_left.mp (hoc e k (by simpa [he] using hnext.symm)) hout hk
      · exact Set.disjoint_left.mp (hic _ k (Ne.symm he)) hin hk
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      obtain ⟨hne, hmem⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (hii k _ hne) hmem hin
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      obtain ⟨hne, hmem⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (hoo k e hne) hmem hout
  let S := (D.localData e).crossSection
  have hs : ContinuousAt S.parametrization 0 :=
    S.parametrization_smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr S.radius_pos, S.radius_pos⟩)
  have havoid : S.parametrization ⁻¹' Mᶜ ∈ 𝓝 (0 : ℝ) :=
    hs.preimage_mem_nhds (hM.isClosed.isOpen_compl.mem_nhds
      (by simpa only [S, D.section_origin, Set.mem_compl_iff] using hz))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp havoid
  let b := min r (min bound S.radius) / 2
  have hrad := S.radius_pos
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith [min_le_left r (min bound S.radius)]
  have hbB : b < bound := by
    dsimp [b]
    linarith [min_le_right r (min bound S.radius), min_le_left bound S.radius]
  have hbS : b < S.radius := by
    dsimp [b]
    linarith [min_le_right r (min bound S.radius), min_le_right bound S.radius]
  have hpatch : S.parametrization '' Icc (-b) b ⊆ Mᶜ := by
    rintro p ⟨x, hx, rfl⟩
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨b, hb, hbB, hbS, ?_, ?_, ?_⟩
  · intro k
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hp⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hp⟩⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hp⟩⟩)))

end Hilbert16.HostCyclicPassage
