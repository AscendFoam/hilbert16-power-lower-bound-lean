import Paper.Certificate.ParameterAcceptance
import Paper.Certificate.TemplateProgram
import Paper.Certificate.OriginScalarUpperNegative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Negative origin derivative accumulator endpoints

Source: `literature/source/verify_template.py`, lines 99–108 at the singleton origin
in derivative mode, contributing to the origin test at lines 110–116; fixed inputs:
`literature/source/hilbert16_367_roots.json`, fields `a`, `gamma`, and `pairs`.
DAG node: `R02_OriginTermSumNegative`.

This module states two closed integer inequalities for the existing 49-term program.
Its only proof placeholder is the named theorem below. The source-order products and
both directed roundings are retained. The proof uses the existing parameter acceptance
theorem and the still-open scalar arithmetic obligation `R02_OriginScalarUpperNegative`.
-/

namespace Hilbert16.Certificate

/-- Both endpoints of the fixed origin derivative accumulator are strictly negative.

Source: `literature/source/verify_template.py`, dyadic decoder lines 21–28, interval
multiplication lines 43–45, exponential evaluator lines 48–81, and derivative summands
lines 99–108. The literal data are in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_OriginTermSumNegative`. The independent 960-bit witness and its relation
to the manuscript are specified in `coord/PROOF_ROUTE.md`.

Proof. Write IP for `IntervalProgram`, TP for `TemplateProgram`, and WD for `WitnessData`.

1. Let S = `scale` = 2^960 > 0. Positivity follows by induction on the natural power
of the positive integer 2. Put M = WD.aRaw.1, a0 = M*2^852, g0 = 2^600, and
k0 = M*2^492. Write WD.pairRaw i = ((m_i,e_i),(n_i,f_i)) and define local integers
c_i = m_i*2^((e_i+960).toNat), b_i = n_i*2^((f_i+960).toNat).
The scalar literals are WD.aRaw = (3619630669166631734475479811931096,-108) and
WD.gammaRaw = (1,-360), so their decoder shifts are 852 and 600.

In the original index order, the 49 coefficient exponents are
179, 167, 155, 144, 132, 121, 109, 97, 86, 74, 62, 51, 39, 28, 16, 4, -7, -19,
-31, -42, -54, -66, -77, -89, -100, -112, -124, -135, -147, -159, -170, -182,
-194, -205, -217, -228, -240, -252, -263, -275, -287, -298, -310, -321, -333,
-345, -356, -368, -380.
The corresponding 49 exponents for the second member of each pair are
-83, -84, -86, -87, -88, -89, -90, -91, -92, -93, -94, -95, -96, -97, -98, -99,
-100, -101, -102, -103, -104, -105, -106, -107, -108, -110, -111, -112, -113,
-114, -115, -116, -117, -118, -119, -120, -121, -122, -123, -124, -125, -126,
-127, -128, -129, -130, -131, -132, -134.
Finite elimination of i = 0,...,48 and comparison of these original literals gives
e_i >= -380 and f_i >= -134. Hence their decoder shifts are at least 580 and 826.
Unfold IP.dyadic after these nonnegative-shift checks. Its exact branch gives
A = (a0,a0), G = (g0,g0), C_i = (c_i,c_i), and B_i = (b_i,b_i).
The exponent lists document the finite source check; they do not replace the original
WD.pairRaw data. Signed addition precedes conversion to a natural exponent.

2. By `R02_ParameterAcceptance`, TP.parameterOK = true. Unfold its Boolean conjunction
and list test. A conjunction is true only if both factors are true. By list induction,
all id = true implies that every entry is true, and List.ofFn contains the test for
every i in Fin 49. Unpacking the decision at i gives 0 < C_i.low and 0 < B_i.low.
The singleton identities therefore give c_i > 0 and b_i > 0. Only c_i > 0 is needed
for the corner-product normalization below; no positivity premise is added here.

3. For integers n <= m and S > 0, let q = n/S and c = IP.ceilDiv m S = -((-m)/S).
Euclidean division with nonnegative remainder gives q*S <= n. Applying the same fact
to -m gives ((-m)/S)*S <= -m, hence m <= c*S. Therefore q*S <= n <= m <= c*S,
and cancellation of positive S gives q <= c. This holds for signed n and m.
For arbitrary raw pairs X,Y, the minimum P of their four corner products is at most
the maximum R: P is at most the first product, which is at most R. Thus the lower
endpoint P/S of IP.mul X Y is at most its upper endpoint IP.ceilDiv R S.
This output-order fact needs no input-order or exponential-enclosure assumption.
For any integer z, exact divisibility also gives (z*S)/S = z and
IP.ceilDiv (z*S) S = z, using remainder zero and the corresponding identity for -z.

4. Since B_i = (b_i,b_i), all products in IP.mul B_i (S,S) equal b_i*S, so
t_i = (b_i,b_i). Negation gives (-b_i,-b_i), and the singleton branch of expInterval
gives E_i = IP.expAt (-b_i). This is an exact program identity, independent of real
exponential enclosure or termination properties of the guarded Taylor loop.
Put l_i = min(E_i.low,E_i.high) and u_i = max(E_i.low,E_i.high).
These extrema are retained without assuming that E_i is ordered.

5. Since c_i > 0, the first product IP.mul C_i E_i is exactly (p_i,q_i), where
p_i = (c_i*l_i)/S and q_i = IP.ceilDiv (c_i*u_i) S. Step 3 gives p_i <= q_i.
Put d_i = a0-b_i. The subtraction IP.sub A t_i is exactly (d_i,d_i).
If d_i >= 0, multiplication preserves p_i <= q_i and the largest second product
corner is q_i*d_i. If d_i < 0, it reverses the inequality and the largest corner
is p_i*d_i. Thus Q_i.high equals
h_i = IP.ceilDiv ((if 0 <= d_i then q_i else p_i)*d_i) S.
At d_i = 0 both branch formulas are zero. Step 3 also gives Q_i.low <= Q_i.high.
The first rounded product is formed before the second multiplication and rounding;
these two divisions cannot be combined or reassociated.

6. Every corner product in I = IP.mul G A is
g0*a0 = 2^600*(M*2^852) = M*2^1452 = (M*2^492)*2^960 = k0*S.
These identities use integer associativity, commutativity, the natural-power addition
law, and 600+852 = 1452 = 492+960. Exact directed division gives I = (k0,k0).
Substituting this and Q_i.high = h_i into the upper endpoint sum gives
V = k0 + (List.ofFn (fun i : Fin 49 => h_i)).sum.
This is equality of the same ordered finite lists, without changing any rounded term.

7. `R02_OriginScalarUpperNegative` states that exactly this last scalar expression
is strictly negative on the fixed data. This is an unconditional arithmetic theorem
still requiring kernel certification, not a hypothesis of the present statement.
It yields V < 0. From I.low = I.high and Q_i.low <= Q_i.high for each i, addition
of the 49 inequalities yields U <= V: for the empty list both sums are zero, and
the induction step adds ordered head endpoints to ordered tail sums. Therefore
U <= V < 0 gives U < 0. Conjoin U < 0 and V < 0 in that order.

Edge cases: I is mul G A, not G. A negative d_i selects the lower first-product
endpoint for the upper second-product endpoint, while d_i = 0 gives zero. Raw
reversed endpoints do not invalidate output order, but no real enclosure is asserted
for reversed inputs. A cutoff exponential output (0,1) must retain its upper endpoint.
The strict conclusion cannot be weakened to a nonpositive sum equal to zero.
All 49 indices occur exactly once. No outer scaled-unit multiplication or reflected
factor of two is included in these sums. The assertion concerns the fixed data only;
it does not assert negativity for arbitrary parameters or empty coefficient lists.
-/
theorem origin_term_sum_negative :
    let S : ℤ := scale
    let A := TemplateProgram.aInterval
    let G := TemplateProgram.gammaInterval
    let C := TemplateProgram.coefficientInterval
    let B := TemplateProgram.exponentInterval
    let I := IntervalProgram.mul G A
    let t : Fin 49 → ScaledInterval := fun i ↦ IntervalProgram.mul (B i) (S, S)
    let Q : Fin 49 → ScaledInterval := fun i ↦
      IntervalProgram.mul
        (IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg (t i))))
        (IntervalProgram.sub A (t i))
    let U : ℤ := I.1 + (List.ofFn (fun i : Fin 49 ↦ (Q i).1)).sum
    let V : ℤ := I.2 + (List.ofFn (fun i : Fin 49 ↦ (Q i).2)).sum
    U < 0 ∧ V < 0 := by
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) _
  have hS0 : scale ≠ 0 := ne_of_gt hS
  have hround (n m : ℤ) (hnm : n ≤ m) : n / scale ≤ IntervalProgram.ceilDiv m scale := by
    have hlo := Int.ediv_mul_le n hS0
    have hhi := neg_le_neg (Int.ediv_mul_le (-m) hS0)
    simp only [neg_neg, ← neg_mul] at hhi
    exact le_of_mul_le_mul_right (hlo.trans (hnm.trans hhi)) hS
  have hordered (X Y : ScaledInterval) :
      (IntervalProgram.mul X Y).1 ≤ (IntervalProgram.mul X Y).2 := by
    apply hround
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hceil (z : ℤ) : IntervalProgram.ceilDiv (z * scale) scale = z := by
    simp only [IntervalProgram.ceilDiv, ← neg_mul, Int.mul_ediv_cancel _ hS0, neg_neg]
  have hunit (z : ℤ) : IntervalProgram.mul (z, z) (scale, scale) = (z, z) := by
    simp only [IntervalProgram.mul, min_self, max_self, Int.mul_ediv_cancel _ hS0, hceil]
  let M : ℤ := WitnessData.aRaw.1
  let a0 : ℤ := M * 2 ^ (852 : ℕ)
  let k0 : ℤ := M * 2 ^ (492 : ℕ)
  let c : Fin 49 → ℤ := fun i ↦
    (WitnessData.pairRaw i).1.1 * 2 ^ ((WitnessData.pairRaw i).1.2 + 960).toNat
  let b : Fin 49 → ℤ := fun i ↦
    (WitnessData.pairRaw i).2.1 * 2 ^ ((WitnessData.pairRaw i).2.2 + 960).toNat
  let E : Fin 49 → ScaledInterval := fun i ↦ IntervalProgram.expAt (-b i)
  let p : Fin 49 → ℤ := fun i ↦ c i * min (E i).1 (E i).2 / scale
  let q : Fin 49 → ℤ := fun i ↦ IntervalProgram.ceilDiv (c i * max (E i).1 (E i).2) scale
  let d : Fin 49 → ℤ := fun i ↦ a0 - b i
  let h : Fin 49 → ℤ := fun i ↦
    IntervalProgram.ceilDiv ((if 0 ≤ d i then q i else p i) * d i) scale
  have hshifts : ∀ i : Fin 49,
      0 ≤ (WitnessData.pairRaw i).1.2 + 960 ∧
        0 ≤ (WitnessData.pairRaw i).2.2 + 960 := by decide
  have hA : TemplateProgram.aInterval = (a0, a0) := by
    rfl
  have hG : TemplateProgram.gammaInterval = ((2 : ℤ) ^ (600 : ℕ), 2 ^ (600 : ℕ)) := by
    change ((1 : ℤ) * 2 ^ (600 : ℕ), 1 * 2 ^ (600 : ℕ)) = _
    simp only [one_mul]
  have hC (i : Fin 49) : TemplateProgram.coefficientInterval i = (c i, c i) := by
    dsimp only [TemplateProgram.coefficientInterval, IntervalProgram.dyadic]
    split
    · rfl
    · rename_i hn
      exact (hn (hshifts i).1).elim
  have hB (i : Fin 49) : TemplateProgram.exponentInterval i = (b i, b i) := by
    dsimp only [TemplateProgram.exponentInterval, IntervalProgram.dyadic]
    split
    · rfl
    · rename_i hn
      exact (hn (hshifts i).2).elim
  have hparams := parameter_acceptance
  simp only [TemplateProgram.parameterOK, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.forall_mem_ofFn_iff, id_eq] at hparams
  have hc (i : Fin 49) : 0 ≤ c i := by
    have hi := (hparams.2 i).1
    rw [hC i] at hi
    exact hi.le
  have hfirst (i : Fin 49) : IntervalProgram.mul (c i, c i) (E i) = (p i, q i) := by
    simp only [IntervalProgram.mul, min_self, max_self,
      ← mul_min_of_nonneg _ _ (hc i), ← mul_max_of_nonneg _ _ (hc i)]
    rfl
  have hpq (i : Fin 49) : p i ≤ q i := by
    simpa only [hfirst i] using hordered (c i, c i) (E i)
  let I := IntervalProgram.mul TemplateProgram.gammaInterval TemplateProgram.aInterval
  let Q : Fin 49 → ScaledInterval := fun i ↦
    let t := IntervalProgram.mul (TemplateProgram.exponentInterval i) (scale, scale)
    IntervalProgram.mul
      (IntervalProgram.mul (TemplateProgram.coefficientInterval i)
        (IntervalProgram.expInterval (IntervalProgram.neg t)))
      (IntervalProgram.sub TemplateProgram.aInterval t)
  have hI : I = (k0, k0) := by
    have hproduct : (2 : ℤ) ^ (600 : ℕ) * a0 = k0 * scale := by
      change 2 ^ (600 : ℕ) * (M * 2 ^ (852 : ℕ)) =
        (M * 2 ^ (492 : ℕ)) * 2 ^ (960 : ℕ)
      rw [← mul_assoc, mul_comm (2 ^ (600 : ℕ)) M, mul_assoc, ← pow_add,
        mul_assoc, ← pow_add]
    change IntervalProgram.mul _ _ = _
    rw [hG, hA]
    simp only [IntervalProgram.mul, min_self, max_self, hproduct,
      Int.mul_ediv_cancel _ hS0, hceil]
  have hQ (i : Fin 49) : (Q i).2 = h i := by
    have ht : IntervalProgram.mul (TemplateProgram.exponentInterval i) (scale, scale) =
        (b i, b i) := by rw [hB, hunit]
    have he : IntervalProgram.expInterval (IntervalProgram.neg (b i, b i)) = E i := by
      simp only [IntervalProgram.neg, IntervalProgram.expInterval, ↓reduceIte, E]
    change (IntervalProgram.mul _ _).2 = _
    rw [ht, he, hC, hfirst, hA]
    change (IntervalProgram.mul (p i, q i) (d i, d i)).2 = h i
    simp only [IntervalProgram.mul, max_self]
    dsimp only [h]
    by_cases hd : 0 ≤ d i
    · rw [ite_eq_left hd, max_eq_right (mul_le_mul_of_nonneg_right (hpq i) hd)]
    · rw [ite_eq_right hd, max_eq_left (mul_le_mul_of_nonpos_right (hpq i) (le_of_not_ge hd))]
  have hV : I.2 + (List.ofFn (fun i : Fin 49 ↦ (Q i).2)).sum < 0 := by
    simp only [hI, hQ]
    exact origin_scalar_upper_negative
  have hUV : I.1 + (List.ofFn (fun i : Fin 49 ↦ (Q i).1)).sum ≤
      I.2 + (List.ofFn (fun i : Fin 49 ↦ (Q i).2)).sum := by
    apply add_le_add (hordered _ _)
    simp only [List.sum_ofFn]
    exact Finset.sum_le_sum (fun i _ ↦ hordered _ _)
  exact ⟨lt_of_le_of_lt hUV hV, hV⟩

end Hilbert16.Certificate
