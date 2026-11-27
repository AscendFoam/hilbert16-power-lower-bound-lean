import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Compactness confines competing section hits to the lower endpoint
Source: manuscript §2.4, lines 265–280, finite transport of stable branches.
-/

open Set Filter
open scoped Topology
namespace Hilbert16

/-- A competing hit with a uniform upper coordinate margin can only escape toward
the lower endpoint, if it stays a positive time before the selected hit.

Source: manuscript §2.4, lines 265–280; DAG G11_CompactHitLowerEscape.
Proof: fix an interior lower coordinate bound a. The product of the compact early
time interval [0,L-gap/2] and the coordinate interval [a,R-epsilon] lies strictly
before the base hit and inside the open section. Base avoidance and joint continuity
make every comparison a non-equality on a product neighborhood. Compactness makes
that parameter neighborhood uniform. Continuity of tau ensures that every competing
hit is in this early time interval. A competing coordinate at least a would therefore
contradict the uniform non-equality. Empty compact intervals require no special case.
-/
theorem compactHitLowerEscape {Q E : Type*} [TopologicalSpace Q] [MetricSpace E]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (L δ R ε gap : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hgap : 0 < gap)
    (c : Q → ℝ → E) (σ : ℝ → E) (τ m h : Q → ℝ)
    (hc : ContinuousOn (fun z : Q × ℝ ↦ c z.1 z.2) (U ×ˢ Ioo (-δ) (L + δ)))
    (hσ : ContinuousOn σ (Ioo (-R) R)) (hτ : ContinuousAt τ p) (hτp : τ p = L)
    (hupper : ∀ q ∈ U, m q + ε ≤ R)
    (hbase : ∀ t ∈ Ico 0 L, ∀ y ∈ Ioo (-R) R, c p t ≠ σ y)
    (hcompare : ∀ q ∈ U, m q = h q ∨ ∃ t ∈ Ioo 0 (τ q),
      gap ≤ τ q - t ∧ c q t = σ (m q)) :
    ∀ a : ℝ, -R < a → ∀ᶠ q in 𝓝 p, m q = h q ∨ m q < a := by
  intro a ha
  let K : Set (ℝ × ℝ) := Icc 0 (L - gap / 2) ×ˢ Icc a (R - ε)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have havoid : {z : Q × (ℝ × ℝ) | c z.1 z.2.1 ≠ σ z.2.2} ∈
      𝓝 p ×ˢ nhdsSet K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    have ht : z.1 ∈ Ico 0 L := ⟨hz.1.1, by linarith [hz.1.2]⟩
    have hy : z.2 ∈ Ioo (-R) R := ⟨ha.trans_le hz.2.1, by linarith [hz.2.2]⟩
    rw [← nhds_prod_eq]
    have hc' : ContinuousAt (fun w : Q × (ℝ × ℝ) ↦ c w.1 w.2.1) (p, z) :=
      (hc.continuousAt ((hU.prod isOpen_Ioo).mem_nhds
        ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)).comp
          (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have hs' : ContinuousAt (fun w : Q × (ℝ × ℝ) ↦ σ w.2.2) (p, z) :=
      (hσ.continuousAt (isOpen_Ioo.mem_nhds hy)).comp
        (f := fun w : Q × (ℝ × ℝ) ↦ w.2.2) (x := (p, z))
        continuous_snd.snd.continuousAt
    exact (hc'.ne_iff_eventually_ne hs').mp (hbase z.1 ht z.2 hy)
  obtain ⟨V, hV, Z, hZ, hVZ⟩ := Filter.mem_prod_iff.mp havoid
  have hnear : ∀ᶠ q in 𝓝 p, τ q < L + gap / 2 :=
    hτ.eventually (isOpen_Iio.mem_nhds
      (show τ p < L + gap / 2 by rw [hτp]; linarith))
  filter_upwards [hU.mem_nhds hp, hV, hnear] with q hq hqV hqτ
  rcases hcompare q hq with heq | ⟨t, ht, htime, heq⟩
  · exact Or.inl heq
  · right
    by_contra! hlow
    have hmem : (t, m q) ∈ K :=
      ⟨⟨ht.1.le, by linarith⟩, ⟨hlow, by linarith [hupper q hq]⟩⟩
    exact hVZ (a := (q, (t, m q))) ⟨hqV, subset_of_mem_nhdsSet hZ hmem⟩ heq

end Hilbert16
