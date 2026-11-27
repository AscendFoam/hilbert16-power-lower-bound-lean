import Paper.Certificate.TemplateProgram
import Paper.Certificate.BracketValueSeparation
import Paper.Certificate.BracketDerivativeAlignment

/-!
# Successful signs on the fixed root brackets

Source: `literature/source/verify_template.py`, lines 99–112 and 122–126, applied to
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_BracketSignsAcceptance`.
The independent 960-bit witness is authorized in `coord/PROOF_ROUTE.md`.

This statement requires successful opposite signs at both endpoints of each of the
183 fixed brackets, and a successful derivative sign on the whole outward hull matching
the right endpoint. Its proof is postponed to stage 3. The finite integer comparisons
remain the separate obligations `R02_BracketValueSeparation` and
`R02_BracketDerivativeAlignment`; neither is assumed as a hypothesis of this theorem.
-/

namespace Hilbert16.Certificate

open TemplateProgram

/-- Every fixed bracket passes the endpoint and whole-hull derivative sign tests.

Source: `literature/source/verify_template.py`, interval operations lines 31–40,
`strict_sign` lines 84–89, `evaluate_f`/`evaluate_h` lines 99–112, and bracket tests
lines 122–126; the fixed inputs are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_BracketSignsAcceptance`.

Proof. Fix k in Fin 183. Write L = `leftInterval k`, U = `rightInterval k`, and
W = (L.low, U.high). Abbreviate the existing fixed data by A = `aInterval`,
G = `gammaInterval`, C = `coefficientInterval`, and B = `exponentInterval`.
Let E(Z,d) = `evalF 49 A G C B Z d`. For Z equal to L or U, put
P_Z = E(Z,false) and Q_Z = E(`IntervalProgram.neg Z`,false).
Also put J = E(W,true) and K = E(`IntervalProgram.neg W`,true).
All these are local names for existing integer outputs, not newly chosen data.

Unfolding `witnessH`, `evalH`, subtraction, negation, and addition gives the exact pairs
`witnessH L false` = (P_L.low - Q_L.high, P_L.high - Q_L.low),
`witnessH U false` = (P_U.low - Q_U.high, P_U.high - Q_U.low), and
`witnessH W true` = (J.low + K.low, J.high + K.high).
The value branch subtracts reflected outputs and the derivative branch adds them.
These identities need no real enclosure or output-orderedness premise.

For any raw integer pair (l,u), `IntervalProgram.strictSign` returns `some 1` if
0 < l. If l <= 0 and u < 0, the first test fails and the second returns `some (-1)`.
These facts follow by substituting the conditions in its positive-first definition.
Use also the elementary integer identities a-b > 0 iff b < a, a-b < 0 iff a < b,
and a-b <= 0 iff a <= b.

By `R02_BracketValueSeparation`, one of two alternatives holds. In the first,
P_L.low <= Q_L.high, P_L.high < Q_L.low, and Q_U.high < P_U.low.
Thus the left value pair has a nonpositive lower endpoint and negative upper endpoint,
so its strict sign is `some (-1)`. The right value lower endpoint is positive,
so its strict sign is `some 1`. The same inequality Q_U.high < P_U.low selects
the first branch of `R02_BracketDerivativeAlignment`, yielding 0 < J.low + K.low.
Hence the whole-hull derivative sign is `some 1`. Choose s = 1. The first disjunct
of s = 1 or s = -1 holds, and the three signs are `some (-s)`, `some s`, `some s`.

In the second alternative, Q_L.high < P_L.low, P_U.low <= Q_U.high, and
P_U.high < Q_U.low. The left value lower endpoint is positive, so its sign is
`some 1`. The right value lower endpoint is nonpositive and its upper endpoint is
negative, so its sign is `some (-1)`. The inequality P_U.low <= Q_U.high excludes
Q_U.high < P_U.low. The second branch of `R02_BracketDerivativeAlignment` therefore
gives J.low + K.low <= 0 and J.high + K.high < 0. Both conditions together force
the derivative sign to be `some (-1)`. Choose s = -1 and the second disjunct.
Since -(-1) = 1, the left sign is `some (-s)` and the other signs are `some s`.

The two alternatives cover every k by the unconditional endpoint-separation theorem.
Introduce the universal quantifier to conclude. Both child theorems still require
kernel-checked proofs of their exact finite integer comparisons. This argument neither
assumes a successful external run nor uses analytic enclosure to infer sign separation.
It retains the existing 960-bit scale, 49-pair summation order, multiplication association,
and 48 guarded Taylor updates without changing the evaluator.

Edge cases: s may depend on k; neither an alternating pattern nor a uniform sign is
assumed. All three results must be `some`, so failure cannot pass as an equal pair of
`none` values. The derivative input is the whole outward hull, not two endpoint calls.
The negative branch keeps its nonpositive-lower guard: on a raw pair with positive lower
endpoint and negative upper endpoint, the positive test would win. Zero at the required
strict boundary does not suffice. This named theorem is the module's only placeholder.
-/
theorem bracket_signs_acceptance :
    ∀ k : Fin 183, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      IntervalProgram.strictSign (witnessH (leftInterval k) false) = some (-s) ∧
      IntervalProgram.strictSign (witnessH (rightInterval k) false) = some s ∧
      IntervalProgram.strictSign
        (witnessH ((leftInterval k).1, (rightInterval k).2) true) = some s := by
  -- Keep the expensive fixed evaluator opaque while doing the elementary sign algebra.
  have assemble (PL QL PU QU J K : ScaledInterval)
      (hv : (PL.1 ≤ QL.2 ∧ PL.2 < QL.1 ∧ QU.2 < PU.1) ∨
        (QL.2 < PL.1 ∧ PU.1 ≤ QU.2 ∧ PU.2 < QU.1))
      (hd : if QU.2 < PU.1 then 0 < J.1 + K.1
        else J.1 + K.1 ≤ 0 ∧ J.2 + K.2 < 0) :
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        IntervalProgram.strictSign (IntervalProgram.sub PL QL) = some (-s) ∧
        IntervalProgram.strictSign (IntervalProgram.sub PU QU) = some s ∧
        IntervalProgram.strictSign (IntervalProgram.add J K) = some s := by
    rcases hv with ⟨hL, hL', hR⟩ | ⟨hL, hR, hR'⟩
    · rw [ite_eq_left hR] at hd
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [IntervalProgram.strictSign, IntervalProgram.sub, IntervalProgram.add,
        IntervalProgram.neg, ← sub_eq_add_neg, not_lt.mpr hL, hL', hR, hd]
    · rw [ite_eq_right (not_lt.mpr hR)] at hd
      refine ⟨-1, Or.inr rfl, ?_⟩
      simp [IntervalProgram.strictSign, IntervalProgram.sub, IntervalProgram.add,
        IntervalProgram.neg, ← sub_eq_add_neg, hL, not_lt.mpr hR, hR',
        not_lt.mpr hd.1, hd.2]
  intro k
  let E := evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
  let L := leftInterval k
  let U := rightInterval k
  let W : ScaledInterval := (L.1, U.2)
  exact assemble (E L false) (E (IntervalProgram.neg L) false)
    (E U false) (E (IntervalProgram.neg U) false)
    (E W true) (E (IntervalProgram.neg W) true)
    (bracket_value_separation k) (by with_reducible exact bracket_derivative_alignment k)

end Hilbert16.Certificate
