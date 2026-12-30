import Init

/-! Append models finite union at the level of membership, not list equality. -/
namespace Erdos107.Guarded

universe u v
variable {V : Type u} {L : Type v}

def Holds (A : L → Prop) (s : List L) : Prop := ∀ l, l ∈ s → A l

def ActiveEdge (E : V → V → List L → Prop) (A : L → Prop) (x y : V) : Prop :=
  ∃ s, E x y s ∧ Holds A s

inductive Reach (R : V → V → Prop) (root : V) : V → Prop where
  | refl : Reach R root root
  | snoc {x y : V} : Reach R root x → R x y → Reach R root y

inductive SupportedPath (E : V → V → List L → Prop) (root : V) : V → List L → Prop where
  | refl : SupportedPath E root root []
  | snoc {x y : V} {s t : List L} :
      SupportedPath E root x s → E x y t → SupportedPath E root y (s ++ t)

variable {E : V → V → List L → Prop} {A B : L → Prop}
variable {x y : V} {s t : List L}

theorem holds_nil : Holds A [] := by
  intro l hl
  cases hl

theorem holds_append_iff : Holds A (s ++ t) ↔ Holds A s ∧ Holds A t := by
  constructor
  · intro h
    exact ⟨fun l hl => h l (List.mem_append.mpr (Or.inl hl)),
      fun l hl => h l (List.mem_append.mpr (Or.inr hl))⟩
  · intro h l hl
    exact (List.mem_append.mp hl).elim (h.1 l) (h.2 l)

theorem active_reachable_to_supported (h : Reach (ActiveEdge E A) x y) :
    ∃ s, SupportedPath E x y s ∧ Holds A s := by
  induction h with
  | refl => exact ⟨[], .refl, holds_nil⟩
  | snoc _ edge ih =>
    obtain ⟨s, p, hs⟩ := ih
    obtain ⟨t, e, ht⟩ := edge
    exact ⟨s ++ t, .snoc p e, holds_append_iff.mpr ⟨hs, ht⟩⟩

theorem SupportedPath.replay (p : SupportedPath E x y s) :
    Holds A s → Reach (ActiveEdge E A) x y := by
  induction p with
  | refl => exact fun _ => .refl
  | snoc _ e ih =>
    intro h
    obtain ⟨hs, ht⟩ := holds_append_iff.mp h
    exact .snoc (ih hs) ⟨_, e, ht⟩

theorem active_reachable_iff_exists_supported_path :
    Reach (ActiveEdge E A) x y ↔ ∃ s, SupportedPath E x y s ∧ Holds A s :=
  ⟨active_reachable_to_supported, fun ⟨_, p, hs⟩ => p.replay hs⟩

theorem support_monotonicity (p : SupportedPath E x y s) (hB : Holds B s) :
    Reach (ActiveEdge E B) x y := p.replay hB

theorem active_reachable_mono (h : Reach (ActiveEdge E A) x y)
    (hAB : ∀ l, A l → B l) : Reach (ActiveEdge E B) x y := by
  obtain ⟨_, p, hs⟩ := active_reachable_to_supported h
  exact support_monotonicity p (fun l hl => hAB l (hs l hl))

end Erdos107.Guarded
