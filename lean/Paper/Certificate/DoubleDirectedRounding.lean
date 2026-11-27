import Paper.Certificate.IntervalProgram

/-!
# Exact remainder identities for two directed roundings

Source: `literature/source/verify_template.py`, lines 17–18, 43–45 and 103–106.
DAG node: `R01_DoubleDirectedRounding`.

These integer identities describe two divisions by the same positive scale, with a
multiplier between them. They elaborate the checker's coefficient and derivative-factor
products without changing its arithmetic. The scale is arbitrary and the numerator and
multiplier may have either sign. No analytic enclosure or fixed certificate data is assumed.
-/

namespace Hilbert16.Certificate.IntervalProgram

/-- Exact twice-downward and twice-upward rounding identities with an intervening multiplier.

Source: `literature/source/verify_template.py`, `ceil_div` at lines 17–18, `mul` at
lines 43–45, and the successive products at lines 103–106. This is agent-written integer
algebra for those formulas; DAG node `R01_DoubleDirectedRounding`.

Proof. For any integer z, Euclidean decomposition gives
z = S * (z / S) + z % S. Thus S * (z / S) = z - z % S. Applying this at -z
and negating gives S * ceilDiv z S = z + (-z) % S, by the existing definition
ceilDiv z S = -((-z) / S). These identities apply to signed numerators.

For the scaled remainder identity, write z = S*q+r with q = z/S and r = z%S.
Since S > 0, we have 0 <= r < S. Multiplication by S gives
S*z = (S*S)*q + S*r with 0 <= S*r < S*S. Uniqueness of the Euclidean remainder
therefore gives (S*z) % (S*S) = S*(z%S). Indeed, two such remainders differ by a
multiple of S*S strictly between -(S*S) and S*S, so their difference is zero.

For downward rounding put y = (x/S)*d. The first division identity gives
A = (x - x%S)*d = S*y. Applying the identity to y and multiplying by S yields
T*(y/S) = S*y - S*(y%S) = A - A%T, using the scaled remainder identity.

For upward rounding put y = (ceilDiv x S)*d. The ceiling identity gives
B = (x + (-x)%S)*d = S*y. Applying it to y and multiplying by S yields
T*ceilDiv y S = S*y + S*((-y)%S). The scaled remainder identity at -y identifies
the last term with (S*(-y))%T = (-B)%T. This gives the second equality; conjoin
the two results. No restriction on the sign or divisibility of x or d is used.

In particular S = 1 makes all residues zero, d = 0 makes both sides zero, and
negative multipliers are permitted. The two roundings cannot in general be replaced
by a single division of x*d by S*S: the inner residue is corrected before multiplying.
-/
theorem doubleDirectedRounding (S x d : ℤ) (hS : 0 < S) :
    let T := S * S
    let A := (x - x % S) * d
    let B := (x + (-x) % S) * d
    (T * (((x / S) * d) / S) = A - A % T) ∧
      (T * ceilDiv ((ceilDiv x S) * d) S = B + (-B) % T) := by
  have hfloor (z : ℤ) : S * (z / S) = z - z % S :=
    eq_sub_of_add_eq (Int.mul_ediv_add_emod z S)
  have hceil (z : ℤ) : S * ceilDiv z S = z + (-z) % S := by
    rw [ceilDiv, mul_neg, hfloor, neg_sub, sub_neg_eq_add, add_comm]
  have hA : (x - x % S) * d = S * ((x / S) * d) := by
    rw [← hfloor x, mul_assoc]
  have hB : (x + (-x) % S) * d = S * ((ceilDiv x S) * d) := by
    rw [← hceil x, mul_assoc]
  dsimp only
  constructor
  · rw [hA, Int.mul_emod_mul_of_pos _ _ hS, ← mul_sub, ← hfloor, mul_assoc]
  · rw [hB, ← mul_neg, Int.mul_emod_mul_of_pos _ _ hS, ← mul_add, ← hceil, mul_assoc]

end Hilbert16.Certificate.IntervalProgram
