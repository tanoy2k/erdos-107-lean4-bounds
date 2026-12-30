import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Coordinate identities for affine comparisons of oriented areas. -/
namespace AffineThreshold107

abbrev Point (K : Type*) := K × K

section Algebra
variable {K : Type*} [CommRing K]

/-- Oriented area determinant, with twice the signed area convention over the reals. -/
def chi (p q r : Point K) : K :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Evaluation of the affine functional with coordinate coefficients `a,b,c`. -/
def affine (a b c : K) (p : Point K) : K := a * p.1 + b * p.2 + c

theorem chi_plucker (p q r x y : Point K) :
    chi p q x * chi p r y - chi p q y * chi p r x = chi p q r * chi x y p := by
  unfold chi
  ring

theorem affine_chi_exchange (a b c : K) (p q x y : Point K) :
    affine a b c p * chi x y q - affine a b c q * chi x y p =
      affine a b c y * chi p q x - affine a b c x * chi p q y := by
  unfold affine chi
  ring

end Algebra

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The difference of a positive and a negative quantity is positive. -/
theorem sub_pos_of_pos_neg {a b : K} (ha : 0 < a) (hb : b < 0) : 0 < a - b :=
  sub_pos.mpr (hb.trans ha)

/-- The difference of a negative and a positive quantity is negative. -/
theorem sub_neg_of_neg_pos {a b : K} (ha : a < 0) (hb : 0 < b) : a - b < 0 :=
  sub_neg.mpr (ha.trans hb)

theorem product_difference_pos {a b c d : K} (h₁ : 0 < a * b) (h₂ : c * d < 0) :
    0 < a * b - c * d := sub_pos_of_pos_neg h₁ h₂

theorem product_difference_neg {a b c d : K} (h₁ : a * b < 0) (h₂ : 0 < c * d) :
    a * b - c * d < 0 := sub_neg_of_neg_pos h₁ h₂

theorem pivot_product_positive {p q r x y : Point K}
    (h₁ : 0 < chi p q x * chi p r y) (h₂ : chi p q y * chi p r x < 0) :
    0 < chi p q r * chi x y p := by
  rw [← chi_plucker]
  exact product_difference_pos h₁ h₂

theorem pivot_product_negative {p q r x y : Point K}
    (h₁ : chi p q x * chi p r y < 0) (h₂ : 0 < chi p q y * chi p r x) :
    chi p q r * chi x y p < 0 := by
  rw [← chi_plucker]
  exact product_difference_neg h₁ h₂

/-- Local isolated-pivot implication for a positively oriented witness triple. -/
theorem isolated_pivot_pos {p q r x y : Point K} (ho : 0 < chi p q r)
    (h₁ : 0 < chi p q x * chi p r y) (h₂ : chi p q y * chi p r x < 0) :
    0 < chi x y p := by
  have h := pivot_product_positive h₁ h₂
  rw [mul_comm] at h
  exact pos_of_mul_pos_left h ho.le

/-- The other forced row sign for a positively oriented witness triple. -/
theorem isolated_pivot_neg {p q r x y : Point K} (ho : 0 < chi p q r)
    (h₁ : chi p q x * chi p r y < 0) (h₂ : 0 < chi p q y * chi p r x) :
    chi x y p < 0 := by
  have h := pivot_product_negative h₁ h₂
  rw [mul_comm] at h
  exact neg_of_mul_neg_left h ho.le

/-- Conditional shared-anchor pivot forcing. The witness for each point may vary;
this does not assert existence of the anchor or the witnesses. -/
theorem universal_pivot_signs {ι : Type*} (s : Finset ι) (p : ι → Point K)
    (q x y : Point K) (positive : ι → Prop)
    (h : ∀ i ∈ s, ∃ r : Point K,
      0 < chi (p i) q r ∧
      (positive i → 0 < chi (p i) q x * chi (p i) r y ∧ chi (p i) q y * chi (p i) r x < 0) ∧
      (¬ positive i → chi (p i) q x * chi (p i) r y < 0 ∧ 0 < chi (p i) q y * chi (p i) r x)) :
    ∀ i ∈ s, (0 < chi x y (p i) ↔ positive i) ∧ (chi x y (p i) < 0 ↔ ¬ positive i) := by
  intro i hi
  obtain ⟨r, ho, hp, hn⟩ := h i hi
  have hpos (ht : positive i) : 0 < chi x y (p i) :=
    isolated_pivot_pos ho (hp ht).1 (hp ht).2
  have hneg (ht : ¬ positive i) : chi x y (p i) < 0 :=
    isolated_pivot_neg ho (hn ht).1 (hn ht).2
  exact ⟨⟨fun hv => not_not.mp (fun ht => (not_lt_of_gt hv) (hneg ht)), hpos⟩,
    ⟨fun hv ht => (not_lt_of_gt hv) (hpos ht), hneg⟩⟩

theorem affine_quotient_lt_iff {a b c : K} {p q x y : Point K}
    (hp : 0 < affine a b c p) (hq : 0 < affine a b c q) :
    chi x y p / affine a b c p < chi x y q / affine a b c q ↔
      0 < affine a b c y * chi p q x - affine a b c x * chi p q y := by
  rw [← affine_chi_exchange, sub_pos, div_lt_div_iff₀ hp hq]
  rw [mul_comm (affine a b c q), mul_comm (affine a b c p)]

theorem affine_quotient_lt_of_pos_neg {a b c : K} {p q x y : Point K}
    (hp : 0 < affine a b c p) (hq : 0 < affine a b c q)
    (hx : 0 < affine a b c x) (hy : 0 < affine a b c y)
    (hu : 0 < chi p q x) (hv : chi p q y < 0) :
    chi x y p / affine a b c p < chi x y q / affine a b c q :=
  (affine_quotient_lt_iff hp hq).mpr
    (product_difference_pos (mul_pos hy hu) (mul_neg_of_pos_of_neg hx hv))

theorem affine_quotient_gt_of_neg_pos {a b c : K} {p q x y : Point K}
    (hp : 0 < affine a b c p) (hq : 0 < affine a b c q)
    (hx : 0 < affine a b c x) (hy : 0 < affine a b c y)
    (hu : chi p q x < 0) (hv : 0 < chi p q y) :
    chi x y q / affine a b c q < chi x y p / affine a b c p := by
  have h := product_difference_neg (mul_neg_of_pos_of_neg hy hu) (mul_pos hx hv)
  rw [← affine_chi_exchange, sub_neg] at h
  apply (div_lt_div_iff₀ hq hp).mpr
  rw [mul_comm (chi x y q), mul_comm (chi x y p)]
  exact h

end Ordered

end AffineThreshold107

#print axioms AffineThreshold107.Point
#print axioms AffineThreshold107.chi
#print axioms AffineThreshold107.affine
#print axioms AffineThreshold107.chi_plucker
#print axioms AffineThreshold107.affine_chi_exchange
#print axioms AffineThreshold107.sub_pos_of_pos_neg
#print axioms AffineThreshold107.sub_neg_of_neg_pos
#print axioms AffineThreshold107.product_difference_pos
#print axioms AffineThreshold107.product_difference_neg
#print axioms AffineThreshold107.pivot_product_positive
#print axioms AffineThreshold107.pivot_product_negative
#print axioms AffineThreshold107.isolated_pivot_pos
#print axioms AffineThreshold107.isolated_pivot_neg
#print axioms AffineThreshold107.universal_pivot_signs
#print axioms AffineThreshold107.affine_quotient_lt_iff
#print axioms AffineThreshold107.affine_quotient_lt_of_pos_neg
#print axioms AffineThreshold107.affine_quotient_gt_of_neg_pos
