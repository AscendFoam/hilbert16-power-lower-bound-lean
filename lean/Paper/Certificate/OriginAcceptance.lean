import Paper.Certificate.TemplateProgram
import Paper.Certificate.OriginTermSumNegative

/-!
# Successful origin sign for the fixed witness

Source: `literature/source/verify_template.py`, lines 99–116, applied to
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_OriginAcceptance`.
The independent 960-bit witness is authorized in `coord/PROOF_ROUTE.md`.

This module states the closed integer-program equality required by `TemplateProgram.originOK`.
Its proof is postponed to stage 3. The two finite endpoint-sum inequalities remain the
separate obligation `R02_OriginTermSumNegative`; they are not hypotheses of this theorem.
-/

namespace Hilbert16.Certificate

/-- The derivative-mode interval at the singleton origin has successful strict sign `-1`.

Source: `literature/source/verify_template.py`, interval operations lines 31–45,
zero exponential branch lines 48–50, interval and sign tests lines 78–89,
`evaluate_f`/`evaluate_h` lines 99–112, and origin test lines 114–116; the fixed
inputs are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_OriginAcceptance`.

Proof. Write IP for `IntervalProgram` and TP for `TemplateProgram`. Abbreviate the
existing constants by S = `scale` = 2^960, A = `TP.aInterval`, G = `TP.gammaInterval`,
C_i = `TP.coefficientInterval i`, and B_i = `TP.exponentInterval i`, for i in Fin 49.
The positive natural power S is strictly positive. Reflection fixes the zero pair:
IP.neg (0,0) = (0,0). The singleton and zero branches give
IP.expInterval (0,0) = (S,S). Every corner product in IP.mul A (0,0) is zero,
so both directed quotients are zero and IP.mul A (0,0) = (0,0), without needing
an ordering hypothesis on A. Both the inner exponential and the final exponential
multiplier in the zero-input evaluation are therefore exactly (S,S).

Let I = IP.mul G A. For each i, put t_i = IP.mul B_i (S,S) and
Q_i = IP.mul (IP.mul C_i (IP.expInterval (IP.neg t_i))) (IP.sub A t_i).
Define local integers
U = I.low + (List.ofFn (fun i : Fin 49 => Q_i.low)).sum and
V = I.high + (List.ofFn (fun i : Fin 49 => Q_i.high)).sum.
Unfolding TP.evalF in derivative mode shows that its accumulator is (U,V).
Here is the complete fold argument. For an arbitrary initial pair J and any list
of coefficient/exponent pairs, induction on the list proves that adding the associated
Q terms gives (J.low + sum of low endpoints, J.high + sum of high endpoints).
The empty-list case adds zero. For a head and tail, the first update adds Q
componentwise, and the induction hypothesis for the tail gives
(J.low + Q.low) + tailSum and (J.high + Q.high) + tailSum. Integer associativity
identifies these with the required head-plus-tail sums. Mapping the term and projection
functions over List.ofFn gives the displayed endpoint lists, by its increasing-index
construction. This uses only associativity of exact integer addition; every rounded
multiplication, exponential, and derivative factor remains in its original order.

The unconditional theorem `R02_OriginTermSumNegative` supplies U < 0 and V < 0
for exactly these local expressions and the existing fixed data. This is a separate
finite arithmetic conclusion that must be proved; no real derivative inequality or
successful external execution is substituted for it.

For arbitrary integers u,v, the four products defining IP.mul (u,v) (S,S) are
u*S, u*S, v*S, v*S. Since S > 0, their minimum is min(u,v)*S and their maximum is
max(u,v)*S, as follows by the two cases u <= v and v <= u. For every integer k,
(k*S)/S = k: the quotient is k with remainder zero, and 0 <= 0 < S.
Also IP.ceilDiv (k*S) S = -((-(k*S))/S) = -((-k*S)/S) = k.
Thus IP.mul (u,v) (S,S) = (min(u,v), max(u,v)), including when u > v.
Applying this identity after the accumulator gives
TP.evalF 49 A G C B (0,0) true = (min(U,V), max(U,V)).

Reflection fixes the input (0,0), so the two evalF calls in TP.evalH are equal.
Derivative mode adds them componentwise. Consequently TP.witnessH (0,0) true is
(min(U,V) + min(U,V), max(U,V) + max(U,V)). Both U and V are strictly negative,
so their minimum and maximum are strictly negative, and both doubled endpoints
are strictly negative. In IP.strictSign the first condition, 0 < low, is false;
the second condition, high < 0, is true. Its positive-first definition therefore
returns `some (-1)`, as required.

Edge cases: the input is exactly the singleton origin and the mode is `true`.
The derivative branch adds reflected outputs. The final scaled-unit multiplication
sorts arbitrary raw endpoints, so no unproved orderedness assumption is used.
Both accumulator endpoints must be negative: a reversed raw pair such as (3,-2)
cannot be justified from its upper endpoint alone. An upper endpoint equal to zero
does not satisfy the negative branch. Failed sign tests return `none` and cannot
establish this equality. The fixed data, 49-term order, directed rounding, and
48 guarded Taylor updates are unchanged. This named theorem is the only placeholder
in this module; no finite arithmetic result is claimed to have been checked here.
-/
theorem origin_acceptance :
    IntervalProgram.strictSign (TemplateProgram.witnessH (0, 0) true) = some (-1 : ℤ) := by
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) _
  have hS0 : scale ≠ 0 := ne_of_gt hS
  have hexp : IntervalProgram.expInterval (0, 0) = (scale, scale) := by
    simp only [IntervalProgram.expInterval, IntervalProgram.expAt, ↓reduceIte]
  have hzero (X : ScaledInterval) : IntervalProgram.mul X (0, 0) = (0, 0) := by
    simp [IntervalProgram.mul, IntervalProgram.ceilDiv]
  have hunit (u v : ℤ) :
      IntervalProgram.mul (u, v) (scale, scale) = (min u v, max u v) := by
    simp only [IntervalProgram.mul, min_self, max_self,
      ← min_mul_of_nonneg _ _ hS.le, ← max_mul_of_nonneg _ _ hS.le,
      IntervalProgram.ceilDiv, ← neg_mul, Int.mul_ediv_cancel _ hS0, neg_neg]
  let A := TemplateProgram.aInterval
  let G := TemplateProgram.gammaInterval
  let C := TemplateProgram.coefficientInterval
  let B := TemplateProgram.exponentInterval
  let I := IntervalProgram.mul G A
  let term := fun (p : ScaledInterval × ScaledInterval) ↦
    let t := IntervalProgram.mul p.2 (scale, scale)
    IntervalProgram.mul (IntervalProgram.mul p.1
      (IntervalProgram.expInterval (IntervalProgram.neg t))) (IntervalProgram.sub A t)
  let Q := fun i : Fin 49 ↦ term (C i, B i)
  let U := I.1 + (List.ofFn (fun i : Fin 49 ↦ (Q i).1)).sum
  let V := I.2 + (List.ofFn (fun i : Fin 49 ↦ (Q i).2)).sum
  have hnegative : U < 0 ∧ V < 0 := origin_term_sum_negative
  have hfold (l : List (ScaledInterval × ScaledInterval)) (J : ScaledInterval) :
      l.foldl (fun total p ↦ IntervalProgram.add total (term p)) J =
        (J.1 + (l.map (fun p ↦ (term p).1)).sum,
         J.2 + (l.map (fun p ↦ (term p).2)).sum) := by
    induction l generalizing J with
    | nil => simp
    | cons p l ih =>
        simpa only [List.foldl_cons, List.map_cons, List.sum_cons,
          IntervalProgram.add, add_assoc] using ih (IntervalProgram.add J (term p))
  have htotal :
      (List.ofFn (fun i : Fin 49 ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term p)) I = (U, V) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      hfold (List.ofFn (fun i : Fin 49 ↦ (C i, B i))) I
  have hF : TemplateProgram.evalF 49 A G C B (0, 0) true = (min U V, max U V) := by
    unfold TemplateProgram.evalF
    simp only [hexp, hzero, ↓reduceIte]
    change IntervalProgram.mul
      ((List.ofFn (fun i : Fin 49 ↦ (C i, B i))).foldl
        (fun total p ↦ IntervalProgram.add total (term p)) I)
      (scale, scale) = _
    rw [htotal, hunit]
  have hmin : min U V < 0 := lt_of_le_of_lt (min_le_left _ _) hnegative.1
  have hmax : max U V < 0 := max_lt hnegative.1 hnegative.2
  have hlow : ¬ 0 < min U V + min U V := not_lt_of_ge
    (le_of_lt (add_neg hmin hmin))
  have hhigh : max U V + max U V < 0 := add_neg hmax hmax
  change IntervalProgram.strictSign (TemplateProgram.evalH 49 A G C B (0, 0) true) = _
  simp only [TemplateProgram.evalH, IntervalProgram.neg, neg_zero, hF,
    ↓reduceIte, IntervalProgram.add, IntervalProgram.strictSign,
    ite_eq_right hlow, ite_eq_left hhigh]

end Hilbert16.Certificate
