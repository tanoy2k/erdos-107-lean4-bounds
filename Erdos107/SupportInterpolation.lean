import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Erdos107.Support

variable {X : Type*}

/-- A positive-combination-closed family admits a common endpoint witness
if its two separate witnesses are both negative on the same positive average. -/
theorem interpolate (K : (X → ℝ) → Prop)
    (hK : ∀ (f g : X → ℝ) (a b : ℝ), K f → K g → 0 < a → 0 < b →
      K (fun z => a * f z + b * g z))
    {f g : X → ℝ} {x y : X} {u v : ℝ}
    (hf : K f) (hg : K g) (hfx : f x < 0) (hgy : g y < 0)
    (hu : 0 < u) (hv : 0 < v)
    (hwf : u * f x + v * f y < 0) (hwg : u * g x + v * g y < 0) :
    ∃ h : X → ℝ, K h ∧ h x < 0 ∧ h y < 0 := by
  by_cases hfy : f y < 0
  · exact ⟨f, hf, hfx, hfy⟩
  by_cases hgx : g x < 0
  · exact ⟨g, hg, hgx, hgy⟩
  let a := g x - g y
  let b := f y - f x
  let h : X → ℝ := fun z => a * f z + b * g z
  have ha : 0 < a := sub_pos.mpr (lt_of_lt_of_le hgy (le_of_not_gt hgx))
  have hb : 0 < b := sub_pos.mpr (lt_of_lt_of_le hfx (le_of_not_gt hfy))
  have heq : h x = h y := by
    dsimp [h, a, b]
    ring
  have hw : (u + v) * h x < 0 := calc
    (u + v) * h x = u * h x + v * h y := by rw [← heq]; ring
    _ = a * (u * f x + v * f y) + b * (u * g x + v * g y) := by dsimp [h]; ring
    _ < 0 := add_neg (mul_neg_of_pos_of_neg ha hwf) (mul_neg_of_pos_of_neg hb hwg)
  have hx : h x < 0 :=
    lt_of_not_ge (fun hn => (not_lt_of_ge (mul_nonneg (add_pos hu hv).le hn)) hw)
  have hy : h y < 0 := heq ▸ hx
  exact ⟨h, hK f g a b hf hg ha hb, hx, hy⟩

end Erdos107.Support

#check @Erdos107.Support.interpolate
#print axioms Erdos107.Support.interpolate
