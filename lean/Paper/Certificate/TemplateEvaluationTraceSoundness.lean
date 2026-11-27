import Paper.Certificate.TemplateEvaluationTrace
import Paper.Certificate.TemplateProgram

/-!
# Soundness statement for checked template evaluation traces

Source: `literature/source/verify_template.py`, lines 99–108 (`evaluate_f`), and the frozen
`Paper.Certificate.TemplateProgram.evalF`; DAG node `R02_TemplateEvaluationTraceSoundness`.
The trace interface and the finite-induction argument are agent-written.

The theorem identifies the terminal accumulator, the outer exponential, and the full
integer evaluator separately. The first two identities are needed by the derivative
certificate before its final rounded multiplication. All inputs and both evaluation modes
are arbitrary; no interval ordering, sign, enclosure, or certificate acceptance is assumed.
The formal proof is deferred to stage 3 as this module's single named theorem placeholder.
-/

namespace Hilbert16.Certificate

/-- A checked trace recovers the accumulator's two coordinate sums, the outer exponential,
and the result of the original template evaluator.

Source: `literature/source/verify_template.py`, lines 99–108, and
`Paper.Certificate.TemplateProgram.evalF`. DAG node `R02_TemplateEvaluationTraceSoundness`.

Proof. Fix all parameters and the trace. Use `expZ_eq` in `scaled_eq` to identify each
stored scaled interval with `t i`. Substitute this into `decay_eq` and `weighted_eq` to
identify each stored weighted interval with `u i`. Then `summand_eq` gives
`tr.summand i = f i`, in either Bool mode. Each rounded multiplication retains its original
arguments and association.

Let L be `List.ofFn f`. For each natural j with j ≤ N, prove that folding interval addition
from J over the first j entries of L equals `tr.prefix` at index j. At j = 0 the fold is J,
which is the initial prefix by `initial_eq`. For j < N, the next entry is f at the Fin N
index of value j. The first j+1 entries are the first j entries followed by that singleton.
The fold-append identity, the induction hypothesis, the summand identity, and `step_eq`
identify the new fold with the prefix at j+1. At j = N the whole fold is therefore
`tr.prefix (Fin.last N)`.

For any list l of intervals and initial interval K, a second list induction proves that
folding interval addition gives `(K.1 + (l.map Prod.fst).sum, K.2 + (l.map Prod.snd).sum)`.
For the empty list both sums are zero. For X::l, apply the induction hypothesis to the tail
with initial interval `IntervalProgram.add K X`. Componentwise addition, integer
associativity and the sum-cons identity give the desired expression. Apply this fact to
L and J; mapping the coordinate projections across `List.ofFn` yields exactly T.
Together with the prefix-fold identity this proves the first conclusion.

Substitute `outerArg_eq` into `outer_eq` and reverse the resulting equality to get the
second conclusion. Finally unfold `TemplateProgram.evalF`. Mapping its coefficient-pair
list through its mode-dependent term function gives L, since each term is exactly f i.
The fold-map identity identifies its accumulator with the preceding fold. Replace it by
the terminal prefix and replace its exponential factor by `tr.outer`; the final operation
is precisely the rounded multiplication in the third conclusion.

When N = 0, L is empty and the first induction stops at its base case; the outer factor
and the final rounded multiplication are still present. Neither argument uses endpoint
order or real-function differentiation. No rounded product is inverted to recover an
accumulator, and no downstream candidate-link or margin theorem is required.
-/
theorem templateEvaluationTrace_sound (N : ℕ) (A G : ScaledInterval)
    (C B : Fin N → ScaledInterval) (Z : ScaledInterval) (derivative : Bool)
    (tr : TemplateEvaluationTrace N A G C B Z derivative) :
    let J := if derivative then IntervalProgram.mul G A else G
    let t := fun i : Fin N ↦ IntervalProgram.mul (B i) (IntervalProgram.expInterval Z)
    let u := fun i : Fin N ↦
      IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t i)))
    let f := fun i : Fin N ↦
      if derivative then IntervalProgram.mul (u i) (IntervalProgram.sub A (t i)) else u i
    let T : ScaledInterval :=
      (J.1 + (List.ofFn (fun i : Fin N ↦ (f i).1)).sum,
       J.2 + (List.ofFn (fun i : Fin N ↦ (f i).2)).sum)
    tr.prefix (Fin.last N) = T ∧
      tr.outer = IntervalProgram.expInterval (IntervalProgram.mul A Z) ∧
      TemplateProgram.evalF N A G C B Z derivative =
        IntervalProgram.mul (tr.prefix (Fin.last N)) tr.outer := by
  let J := if derivative then IntervalProgram.mul G A else G
  let term := fun p : ScaledInterval × ScaledInterval ↦
    let t := IntervalProgram.mul p.2 (IntervalProgram.expInterval Z)
    let u := IntervalProgram.mul p.1 (IntervalProgram.expInterval (IntervalProgram.neg t))
    if derivative then IntervalProgram.mul u (IntervalProgram.sub A t) else u
  let f := fun i : Fin N ↦ term (C i, B i)
  change tr.prefix (Fin.last N) =
      (J.1 + (List.ofFn (fun i ↦ (f i).1)).sum,
       J.2 + (List.ofFn (fun i ↦ (f i).2)).sum) ∧
    tr.outer = IntervalProgram.expInterval (IntervalProgram.mul A Z) ∧
    TemplateProgram.evalF N A G C B Z derivative =
      IntervalProgram.mul (tr.prefix (Fin.last N)) tr.outer
  have hf : tr.summand = f := by
    funext i
    rw [← tr.summand_eq i]
    simp only [← tr.weighted_eq i, ← tr.decay_eq i, ← tr.scaled_eq i, ← tr.expZ_eq]
    rfl
  have hprefix : ∀ (n : ℕ) (p : Fin (n + 1) → ScaledInterval)
      (s : Fin n → ScaledInterval),
      (∀ i : Fin n, IntervalProgram.add (p i.castSucc) (s i) = p i.succ) →
      (List.ofFn s).foldl IntervalProgram.add (p 0) = p (Fin.last n) := by
    intro n
    induction n with
    | zero =>
        intro p s h
        rfl
    | succ n ih =>
        intro p s h
        have hzero : IntervalProgram.add (p 0) (s 0) = p (0 : Fin (n + 1)).succ := by
          simpa only [Fin.castSucc_zero] using h 0
        rw [List.ofFn_succ, List.foldl_cons, hzero]
        apply ih (fun i ↦ p i.succ) (fun i ↦ s i.succ)
        intro i
        simpa only [Fin.castSucc_succ] using h i.succ
  have htrace : (List.ofFn f).foldl IntervalProgram.add J = tr.prefix (Fin.last N) := by
    simpa only [hf, ← tr.initial_eq] using hprefix N tr.prefix tr.summand tr.step_eq
  have hfold (l : List ScaledInterval) (K : ScaledInterval) :
      l.foldl IntervalProgram.add K =
        (K.1 + (l.map Prod.fst).sum, K.2 + (l.map Prod.snd).sum) := by
    induction l generalizing K with
    | nil => simp
    | cons X l ih =>
        simpa only [List.foldl_cons, List.map_cons, List.sum_cons,
          IntervalProgram.add, add_assoc] using ih (IntervalProgram.add K X)
  have houter : tr.outer = IntervalProgram.expInterval (IntervalProgram.mul A Z) := by
    rw [← tr.outer_eq, ← tr.outerArg_eq]
  refine ⟨?_, houter, ?_⟩
  · rw [← htrace]
    simpa only [List.map_ofFn, Function.comp_def] using hfold (List.ofFn f) J
  · have hmap : (List.ofFn f).foldl IntervalProgram.add J =
        (List.ofFn (fun i : Fin N ↦ (C i, B i))).foldl
          (fun total p ↦ IntervalProgram.add total (term p)) J := by
      simpa only [List.map_ofFn, Function.comp_def] using
        (List.foldl_map (f := term) (g := IntervalProgram.add)
          (l := List.ofFn (fun i : Fin N ↦ (C i, B i))) (init := J))
    change IntervalProgram.mul
      ((List.ofFn (fun i : Fin N ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term p)) J)
      (IntervalProgram.expInterval (IntervalProgram.mul A Z)) = _
    rw [← hmap, htrace, ← houter]

end Hilbert16.Certificate
