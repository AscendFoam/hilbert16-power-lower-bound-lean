import Paper.AnalyticFamily
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# A singleton-tube obstruction to the stored terminal closure

Source: the interface between Definition `def:family`, lines 71–78, and terminal closure,
line 379, in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This is a diagnostic for `D02_AnalyticFamily` and `C11_TerminalClosure`, not a counterexample
to the paper with genuine local inverse maps. DAG node: `C11_StoredInverseCounterexample`.

The current `AnalyticFamily` definition permits a singleton tube and zero selected roots.
Its stored short inverse need only agree with an inverse at the singleton point. The
following witness satisfies every structure field, yet the prescribed concatenation of
that short inverse with the family has exponent product two for every parameter.
-/

namespace Hilbert16

/-- The current family structure does not force the stored closure to have product one.

Source: audit of `D02_AnalyticFamily` against source §3.3, line 379. The potential singleton
failure was recorded in the stage-1 `C11_TerminalClosure.inverse_semantics` field.

Proof: take `n = 0`, `b = 1`, `M = 0`, the tube `[1,1]`, and radius one. Both family
lists and the short base are empty, hence evaluate to identity. Use the one-segment square
map as the stored short inverse. It and all its prefixes are positive at one, and it
fixes one, so the stored inverse conditions hold. Analyticity of empty families and all
conditions on `Fin 0` are vacuous. All four length bounds and the two required forward
exponent products hold. The terminal traversal list is always the singleton square word,
whose exponent product is two and whose evaluation is `x²`. Its normalized displacement
has derivative `(2*1 - 1)/u = 1/u` at one, rather than tending to the zero variation of
the constant identity family. At `u = 0` the displayed derivative formula uses Lean's
total division convention; the obstruction concerns nonzero parameters.

This proves failure of the closure built from the supplied `baseInverse` field. The true
local inverse of identity is identity; replacing the field by that map is different data.
No hypothesis is added to the disputed closure statement and no source definition is changed.
-/
theorem terminal_closure_stored_inverse_counterexample :
    ∃ F : AnalyticFamily 0 1 0,
      F.lower = 1 ∧ F.upper = 1 ∧ F.radius = 1 ∧
      (∀ u x : ℝ, (F.forward.word u).eval x = x) ∧
      (∀ u : ℝ, (F.baseInverse ++ F.forward.word u).exponentProduct = 2) ∧
      (∀ u x : ℝ, (F.baseInverse ++ F.forward.word u).eval x = x ^ 2) ∧
      (∀ u : ℝ, deriv (fun x ↦ ((F.baseInverse ++ F.forward.word u).eval x - x) / u) 1 =
        1 / u) := by
  let square : PowerSegment := ⟨0, 1, 2, zero_lt_one, by norm_num⟩
  have hsquare (x : ℝ) : PositiveWord.eval [square] x = x ^ 2 := by
    simp [PositiveWord.eval, PowerSegment.eval, square]
  have hempty : PositiveWord.LegalOn [] (Set.Icc (1 : ℝ) 1) := by
    intro x hx k _
    have hxone : x = 1 := le_antisymm hx.2 hx.1
    subst x
    norm_num [PositiveWord.prefixEval, PositiveWord.eval]
  have hsquare_legal : PositiveWord.LegalOn [square]
      (PositiveWord.eval [] '' Set.Icc (1 : ℝ) 1) := by
    rintro y ⟨x, hx, rfl⟩ k hk
    have hxone : x = 1 := le_antisymm hx.2 hx.1
    subst x
    change k ≤ 1 at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · norm_num [PositiveWord.prefixEval, PositiveWord.eval]
    · change 0 < PositiveWord.eval [square] 1
      rw [hsquare]
      norm_num
  let F : AnalyticFamily 0 1 0 := {
    lower := 1
    upper := 1
    lower_pos := zero_lt_one
    lower_le_upper := le_rfl
    radius := 1
    radius_pos := zero_lt_one
    forward := []
    inverse := []
    forward_length := by simp
    inverse_length := by simp
    forward_analytic := by simp [PositiveWordFamily.AnalyticOn]
    inverse_analytic := by simp [PositiveWordFamily.AnalyticOn]
    forward_legal := fun _ _ ↦ hempty
    inverse_legal := by
      intro _ _
      simpa [PositiveWordFamily.word, PositiveWord.eval] using hempty
    inverse_left := by intros; rfl
    forward_product := by intros; rfl
    base := []
    baseInverse := [square]
    base_length := by simp
    baseInverse_length := by simp
    base_eq := by intros; rfl
    base_legal := hempty
    baseInverse_legal := hsquare_legal
    baseInverse_left := by
      intro x hx
      have hxone : x = 1 := le_antisymm hx.2 hx.1
      subst x
      change PositiveWord.eval [square] 1 = 1
      rw [hsquare]
      norm_num
    base_product := rfl
    roots := fun i ↦ Fin.elim0 i
    roots_strictMono := by intro i; exact Fin.elim0 i
    roots_mem := fun i ↦ Fin.elim0 i
    variation_zero := fun i ↦ Fin.elim0 i
    variation_simple := fun i ↦ Fin.elim0 i
  }
  refine ⟨F, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro u
    norm_num [F, PositiveWordFamily.word, PositiveWord.exponentProduct, square]
  · intro u x
    exact hsquare x
  · intro u
    change deriv (fun x : ℝ ↦ (PositiveWord.eval [square] x - x) / u) 1 = 1 / u
    simp only [hsquare]
    have hd := (((hasDerivAt_id (1 : ℝ)).pow 2).sub (hasDerivAt_id 1)).div_const u
    convert hd.deriv using 1 <;> norm_num

end Hilbert16

#print axioms Hilbert16.terminal_closure_stored_inverse_counterexample
