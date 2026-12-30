import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Erdos107.Threshold

/-- Two open strict threshold sets whose functions are ordered must overlap if both
meet a preconnected domain. The witnesses supply nonemptiness. -/
theorem exists_threshold_intersection {α : Type*} [TopologicalSpace α]
    {S : Set α} {f g : α → ℝ} (hS : IsPreconnected S)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ S, f x < g x)
    (hleft : ∃ x ∈ S, f x < 0) (hright : ∃ x ∈ S, 0 < g x) :
    ∃ x ∈ S, f x < 0 ∧ 0 < g x := by
  let U : Set α := {x | f x < 0}
  let V : Set α := {x | 0 < g x}
  have hu : IsOpen U := isOpen_lt hf continuous_const
  have hv : IsOpen V := isOpen_lt continuous_const hg
  have cover : S ⊆ U ∪ V := by
    intro x hx
    by_cases h : f x < 0
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt (le_of_not_gt h) (hfg x hx))
  exact hS U V hu hv cover hleft hright

/-- The relative topology suffices: neither function need be continuous off `S`. -/
theorem exists_threshold_intersection_on {α : Type*} [TopologicalSpace α]
    {S : Set α} {f g : α → ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hfg : ∀ x ∈ S, f x < g x)
    (hleft : ∃ x ∈ S, f x < 0) (hright : ∃ x ∈ S, 0 < g x) :
    ∃ x ∈ S, f x < 0 ∧ 0 < g x := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨a, ha, hfa⟩ := hleft
  obtain ⟨b, hb, hgb⟩ := hright
  obtain ⟨z, _, hz⟩ := exists_threshold_intersection (S := (Set.univ : Set S))
    (f := S.domRestrict f) (g := S.domRestrict g) isPreconnected_univ
    hf.restrict hg.restrict (fun x _ => hfg x.val x.property)
    ⟨⟨a, ha⟩, Set.mem_univ _, hfa⟩ ⟨⟨b, hb⟩, Set.mem_univ _, hgb⟩
  exact ⟨z.val, z.property, hz⟩

/-- Product specialization for two preconnected domains. -/
theorem exists_threshold_intersection_prod {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {X : Set α} {Y : Set β}
    {f g : α × β → ℝ} (hX : IsPreconnected X) (hY : IsPreconnected Y)
    (hf : ContinuousOn f (X ×ˢ Y)) (hg : ContinuousOn g (X ×ˢ Y))
    (hfg : ∀ z ∈ X ×ˢ Y, f z < g z)
    (hleft : ∃ z ∈ X ×ˢ Y, f z < 0) (hright : ∃ z ∈ X ×ˢ Y, 0 < g z) :
    ∃ z ∈ X ×ˢ Y, f z < 0 ∧ 0 < g z :=
  exists_threshold_intersection_on (hX.prod hY) hf hg hfg hleft hright

/-- Comparable finite subsets cannot have the same rank unless they coincide. -/
theorem card_finset_chain_le {α : Type*} (C : Finset (Finset α)) (ground : Finset α)
    (hsub : ∀ A ∈ C, A ⊆ ground)
    (hchain : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    C.card ≤ ground.card + 1 := by
  have hinj : Set.InjOn Finset.card (↑C : Set (Finset α)) := by
    intro A ha B hb hcard
    rcases hchain A ha B hb with hab | hba
    · exact Finset.eq_of_subset_of_card_le hab hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hba hcard.le).symm
  have hbounded : C.image Finset.card ⊆ Finset.range (ground.card + 1) := by
    intro n hn
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (hsub A ha)))
  calc
    C.card = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (ground.card + 1)).card := Finset.card_le_card hbounded
    _ = ground.card + 1 := Finset.card_range _

end Erdos107.Threshold
