import Paper.Certificate.IntervalProgram
import Paper.Certificate.WitnessData
import Paper.Certificate.DoubleDirectedRounding
import Paper.Certificate.OriginActiveResidueMargin
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Exact active-term balance at the origin

Source: `literature/source/verify_template.py`, lines 17–18, 56–75, and 99–108;
fixed data: `literature/source/hilbert16_367_roots.json`, fields `a` and `pairs`.
DAG node: `R02_OriginActiveBalance`.

This is the closed comparison of the six negative derivative contributions with the
constant and twenty-five positive contributions. Both rounds of integer division remain
explicit. The bridge from these active contributions to the original 49-term evaluator
belongs to `R02_OriginScalarUpperNegative`. The two proof dependencies here are the
generic rounding identity `R01_DoubleDirectedRounding` and the fixed arithmetic margin
`R02_OriginActiveResidueMargin`; neither is an extra hypothesis of this statement.
-/

namespace Hilbert16.Certificate

/-- The six downward-rounded active magnitudes strictly exceed the constant plus
the twenty-five upward-rounded active magnitudes.

Source: `literature/source/verify_template.py`, `ceil_div` lines 17–18, negative-argument
reconstruction lines 56–75, and successive derivative products lines 103–106;
raw inputs: `literature/source/hilbert16_367_roots.json`. DAG node:
`R02_OriginActiveBalance`. The independent witness provenance is in `coord/PROOF_ROUTE.md`.

Proof. Retain S, M, a0, k0, c, b, u, X, F, p, q, iMinus, iPlus, L, R exactly as below.
All quantities are fixed local expressions, with Euclidean integer division and natural
power exponents. Put T = S*S. Since S = 2^960 and 2 is a positive integer, induction on
the natural exponent gives S > 0, and hence T > 0.

For j in Fin 6, put i = iMinus j, x = c i * min (F i).1 (F i).2 and delta = b i - a0.
Then L j = ((x/S)*delta)/S. Define Nminus j = (x - x%S)*delta and
Dminus j = Nminus j - (Nminus j)%T. The floor half of `R01_DoubleDirectedRounding`,
applied to S, x, delta and S > 0, gives T * L j = Dminus j. In particular, the inner
remainder is subtracted before multiplication by delta, while the outer remainder is
computed after that multiplication modulo T. No sign condition on x or delta is used.

For j in Fin 25, put i = iPlus j, x = c i * max (F i).1 (F i).2 and delta = a0 - b i.
Now R j = ceilDiv ((ceilDiv x S)*delta) S. Define Nplus j = (x + (-x)%S)*delta and
Dplus j = Nplus j + (-(Nplus j))%T. The ceiling half of `R01_DoubleDirectedRounding`
gives T * R j = Dplus j. Both remainder corrections use negated numerators and are
added. These are exact identities, without dropping or estimating rounding errors.

Let Omega = (List.ofFn Dminus).sum - (T*k0 + (List.ofFn Dplus).sum). Substituting the
two termwise identities yields
Omega = T * ((List.ofFn L).sum - (k0 + (List.ofFn R).sum)).
To justify moving T through either sum, induct on the finite list: the empty case is
0 = T*0, and the cons step follows from T*(a+b) = T*a + T*b and the induction hypothesis.
Distributivity then factors the difference, retaining the single T*k0 term.

The unconditional fixed-data theorem `R02_OriginActiveResidueMargin` gives 0 < Omega
for exactly these reconstruction expressions, index maps, and remainder corrections.
Thus 0 < T * ((List.ofFn L).sum - (k0 + (List.ofFn R).sum)). Since T > 0, the second
factor is positive: otherwise multiplying its nonpositive value by positive T would
make the product nonpositive. Rearranging gives the stated strict comparison.
The fixed-data margin remains a separate arithmetic proof obligation; an external
computation is not a proof input.

Edge cases. The two embeddings cover 18–23 and 24–48, respectively: their last entries
are 23 and 48. The first block uses floor, since ceilDiv (-n) S = -(n/S), which differs
from -ceilDiv n S already at n=1, S=2. Both min/max endpoints are retained without
assuming their order. Exactly divisible numerators contribute zero remainder; a zero
final margin would give equality and is insufficient. k0 occurs once, with no outer
scaled-unit multiplication or reflected factor of two. The total reconstruction F is
defined on Fin 49, but only its 31 active values enter the conclusion. No index-regime,
successful-evaluation, real-sign, positivity, or endpoint-order premise is introduced.
-/
theorem origin_active_balance :
    let S : ℤ := scale
    let M : ℤ := WitnessData.aRaw.1
    let a0 : ℤ := M * (2 : ℤ) ^ (852 : ℕ)
    let k0 : ℤ := M * (2 : ℤ) ^ (492 : ℕ)
    let c : Fin 49 → ℤ := fun i ↦
      (WitnessData.pairRaw i).1.1 *
        (2 : ℤ) ^ ((WitnessData.pairRaw i).1.2 + 960).toNat
    let b : Fin 49 → ℤ := fun i ↦
      (WitnessData.pairRaw i).2.1 *
        (2 : ℤ) ^ ((WitnessData.pairRaw i).2.2 + 960).toNat
    let u : Fin 49 → ℕ := fun i ↦ (b i).toNat
    let X : Fin 49 → ScaledInterval := fun i ↦
      IntervalProgram.reducedTaylorInterval (u i) (IntervalProgram.reductionDenominator (u i))
    let F : Fin 49 → ScaledInterval := fun i ↦
      IntervalProgram.squareIterate (IntervalProgram.reductionSteps (u i))
        (IntervalProgram.reciprocal (X i))
    let p : Fin 49 → ℤ := fun i ↦ (c i * min (F i).1 (F i).2) / S
    let q : Fin 49 → ℤ := fun i ↦ IntervalProgram.ceilDiv (c i * max (F i).1 (F i).2) S
    let iMinus : Fin 6 → Fin 49 := fun j ↦ ⟨18 + j.val, by omega⟩
    let iPlus : Fin 25 → Fin 49 := fun j ↦ ⟨24 + j.val, by omega⟩
    let L : Fin 6 → ℤ := fun j ↦ (p (iMinus j) * (b (iMinus j) - a0)) / S
    let R : Fin 25 → ℤ := fun j ↦
      IntervalProgram.ceilDiv (q (iPlus j) * (a0 - b (iPlus j))) S
    k0 + (List.ofFn (fun j : Fin 25 ↦ R j)).sum <
      (List.ofFn (fun j : Fin 6 ↦ L j)).sum := by
  intro S M a0 k0 c b u X F p q iMinus iPlus L R
  let T := S * S
  have hS : 0 < S := pow_pos (by norm_num : (0 : ℤ) < 2) _
  have hT : 0 < T := mul_pos hS hS
  let Dminus : Fin 6 → ℤ := fun j ↦
    let x := c (iMinus j) * min (F (iMinus j)).1 (F (iMinus j)).2
    let N := (x - x % S) * (b (iMinus j) - a0)
    N - N % T
  let Dplus : Fin 25 → ℤ := fun j ↦
    let x := c (iPlus j) * max (F (iPlus j)).1 (F (iPlus j)).2
    let N := (x + (-x) % S) * (a0 - b (iPlus j))
    N + (-N) % T
  have hminus (j : Fin 6) : T * L j = Dminus j :=
    (IntervalProgram.doubleDirectedRounding S
      (c (iMinus j) * min (F (iMinus j)).1 (F (iMinus j)).2)
      (b (iMinus j) - a0) hS).1
  have hplus (j : Fin 25) : T * R j = Dplus j :=
    (IntervalProgram.doubleDirectedRounding S
      (c (iPlus j) * max (F (iPlus j)).1 (F (iPlus j)).2)
      (a0 - b (iPlus j)) hS).2
  have hsum (n : ℕ) (f : Fin n → ℤ) :
      (List.ofFn (fun j ↦ T * f j)).sum = T * (List.ofFn f).sum := by
    rw [List.ofFn_comp' f (fun x ↦ T * x)]
    simpa only [List.map_id, id_eq] using List.sum_map_mul_left (List.ofFn f) id T
  have hmargin : 0 < (List.ofFn Dminus).sum - (T * k0 + (List.ofFn Dplus).sum) :=
    origin_active_residue_margin
  rw [← funext hminus, ← funext hplus, hsum, hsum, ← mul_add] at hmargin
  exact (mul_lt_mul_iff_right₀ hT).mp (sub_pos.mp hmargin)

end Hilbert16.Certificate
