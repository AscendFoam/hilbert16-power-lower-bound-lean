import Paper.Certificate.TemplateProgram

namespace Hilbert16.Certificate.Replay.Values
open IntervalProgram TemplateProgram
/-- An original, already rounded value-mode summand; source verify_template.py:103-104. -/
def term (Z : ScaledInterval) (i : Fin 49) : ScaledInterval :=
  mul (coefficientInterval i) (expInterval (neg (mul (exponentInterval i) (expInterval Z))))
/-- The exact endpoint sums before the original final multiplication. -/
def total (Z : ScaledInterval) : ScaledInterval :=
  (gammaInterval.1 + (List.ofFn fun i : Fin 49 ↦ (term Z i).1).sum,
   gammaInterval.2 + (List.ofFn fun i : Fin 49 ↦ (term Z i).2).sum)
/-- The original outer exponential. -/
def outer (Z : ScaledInterval) : ScaledInterval := expInterval (mul aInterval Z)
/-- All four corner products, with the original minimum association. -/
def lower (Z : ScaledInterval) : ℤ :=
  min (min ((total Z).1*(outer Z).1) ((total Z).1*(outer Z).2))
    (min ((total Z).2*(outer Z).1) ((total Z).2*(outer Z).2))
/-- All four corner products, with the original maximum association. -/
def upper (Z : ScaledInterval) : ℤ :=
  max (max ((total Z).1*(outer Z).1) ((total Z).1*(outer Z).2))
    (max ((total Z).2*(outer Z).1) ((total Z).2*(outer Z).2))
/-- The exact numerator-reserve disjunction, without a prescribed orientation. -/
def Margins (k : Fin 183) : Prop :=
  (2*scale ≤ lower (rightInterval k) - upper (neg (rightInterval k)) ∧
    upper (leftInterval k) - lower (neg (leftInterval k)) ≤ -(2*scale)) ∨
  (2*scale ≤ lower (leftInterval k) - upper (neg (leftInterval k)) ∧
    upper (rightInterval k) - lower (neg (rightInterval k)) ≤ -(2*scale))
end Hilbert16.Certificate.Replay.Values
