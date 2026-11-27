import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Domains and clocks of finite scalar passages
Source: manuscript §2.4, lines 269–280, finite corner/edge composition.
-/
open Set
open scoped ContDiff
namespace Hilbert16

/-- The exact admissible domain of a finite sequence of smooth partial maps is open.
Its final prefix and sum of positive smooth flight times are smooth; the latter is
positive for a nonempty chain. Source: §2.4, lines 269–280.
Proof: induct on the prefix length, intersecting the previous open domain with the
inverse image of the next open domain. Compose on that intersection. Restrict every
prefix to the full admissible domain to form the flight sum. Each summand is positive,
and the zeroth summand exists. The final range follows from the last passage.
-/
theorem finitePassageComposition (N : ℕ) (hN : 0 < N)
    (J V : ℕ → Set ℝ) (H h : ℕ → ℝ → ℝ)
    (hVopen : ∀ i < N, IsOpen (V i))
    (hVsub : ∀ i < N, V i ⊆ J i)
    (hH : ∀ i < N, ContDiffOn ℝ ∞ (H i) (V i))
    (hHmaps : ∀ i < N, MapsTo (H i) (V i) (J (i + 1)))
    (hh : ∀ i < N, ContDiffOn ℝ ∞ (h i) (V i))
    (hhpos : ∀ i < N, ∀ x ∈ V i, 0 < h i x) :
    let p : ℕ → ℝ → ℝ := fun i x ↦ Nat.rec x (fun j y ↦ H j y) i
    let T : ℕ → ℝ → ℝ := fun j x ↦ ∑ i ∈ Finset.range j, h i (p i x)
    let D : Set ℝ := {x | ∀ i < N, p i x ∈ V i}
    IsOpen D ∧ D ⊆ J 0 ∧ ContDiffOn ℝ ∞ (p N) D ∧ MapsTo (p N) D (J N) ∧
      ContDiffOn ℝ ∞ (T N) D ∧ ∀ x ∈ D, 0 < T N x := by
  dsimp only
  let p : ℕ → ℝ → ℝ := fun i x ↦ Nat.rec x (fun j y ↦ H j y) i
  let A : ℕ → Set ℝ := fun n ↦ {x | ∀ i < n, p i x ∈ V i}
  have hstep (n : ℕ) : A (n + 1) = A n ∩ (p n) ⁻¹' V n := by
    ext x
    constructor
    · exact fun hx ↦ ⟨fun i hi ↦ hx i (by omega), hx n (by omega)⟩
    · rintro ⟨hx, hn⟩ i hi
      by_cases hin : i < n
      · exact hx i hin
      · have : i = n := by omega
        subst i
        exact hn
  have hprefix (n : ℕ) (hn : n ≤ N) : IsOpen (A n) ∧ ContDiffOn ℝ ∞ (p n) (A n) := by
    induction n with
    | zero =>
      have hz : A 0 = univ := by ext x; simp [A]
      exact ⟨hz ▸ isOpen_univ, contDiffOn_id⟩
    | succ n ih =>
      have hn' : n < N := by omega
      obtain ⟨hopen, hsmooth⟩ := ih hn'.le
      rw [hstep]
      exact ⟨hsmooth.continuousOn.isOpen_inter_preimage hopen (hVopen n hn'),
        (hH n hn').comp_inter hsmooth⟩
  refine ⟨(hprefix N le_rfl).1, ?_, (hprefix N le_rfl).2, ?_, ?_, ?_⟩
  · exact fun x hx ↦ hVsub 0 hN (hx 0 hN)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    exact fun x hx ↦ hHmaps n (by omega) (hx n (by omega))
  · apply ContDiffOn.sum
    intro i hi
    have hiN := Finset.mem_range.mp hi
    exact (hh i hiN).comp ((hprefix i hiN.le).2.mono
      (fun x hx j hj ↦ hx j (hj.trans hiN))) (fun x hx ↦ hx i hiN)
  · intro x hx
    apply Finset.sum_pos
    · intro i hi
      exact hhpos i (Finset.mem_range.mp hi) _ (hx i (Finset.mem_range.mp hi))
    · exact ⟨0, Finset.mem_range.mpr hN⟩

end Hilbert16
