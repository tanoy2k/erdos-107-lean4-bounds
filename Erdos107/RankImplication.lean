import Mathlib.Logic.Relation

/-! Rank-bound feasibility as implication closure, with a canonical threshold. -/
namespace Erdos107.RankImplication

variable {α ι : Type*}

/-- A predicate is closed if each edge propagates membership. -/
def Closed (R : α → α → Prop) (X : α → Prop) : Prop :=
  ∀ ⦃e f⦄, R e f → X e → X f

/-- Closure propagates along a path, including the empty path. -/
theorem closed_reachable {S : α → α → Prop} {X : α → Prop} {s t : α}
    (hc : Closed S X) (hs : X s) (h : Relation.ReflTransGen S s t) : X t := by
  induction h with
  | refl => exact hs
  | tail _ hedge ih => exact hc hedge ih

variable (T F : α) (R : α → α → Prop) (U V : ι → α → ℕ → Prop) (K : ℕ)

/-- An edge from a positive witness to a negative witness that would exceed the bound. -/
def Conflict (e f : α) : Prop :=
  ∃ a u v, U a e u ∧ V a f v ∧ K < u + v

/-- The base edges together with the rank-conflict edges. -/
def Aug (e f : α) : Prop := R e f ∨ Conflict U V K e f

/-- Oppositely assigned endpoints must satisfy the rank bound. -/
def RankOK (X : α → Prop) : Prop :=
  ∀ a e f u v, U a e u → V a f v → X e → ¬ X f → u + v ≤ K

/-- A valid assignment satisfies the pins, the base edges, and the rank bound. -/
def Valid (X : α → Prop) : Prop :=
  X T ∧ ¬ X F ∧ Closed R X ∧ RankOK U V K X

theorem rankOK_iff_closed_conflict {X : α → Prop} :
    RankOK U V K X ↔ Closed (Conflict U V K) X := by
  constructor
  · intro h e f hconf he
    rcases hconf with ⟨a, u, v, hu, hv, hbad⟩
    classical
    by_cases hf : X f
    · exact hf
    · exact False.elim ((Nat.not_lt.mpr (h a e f u v hu hv he hf)) hbad)
  · intro h a e f u v hu hv he hf
    exact Nat.not_lt.mp (fun hbad => hf (h ⟨a, u, v, hu, hv, hbad⟩ he))

theorem valid_iff_closed_aug {X : α → Prop} :
    Valid T F R U V K X ↔ X T ∧ ¬ X F ∧ Closed (Aug R U V K) X := by
  constructor
  · rintro ⟨ht, hf, hr, hk⟩
    refine ⟨ht, hf, ?_⟩
    intro e f hef he
    rcases hef with hbase | hconf
    · exact hr hbase he
    · exact (rankOK_iff_closed_conflict U V K).mp hk hconf he
  · rintro ⟨ht, hf, ha⟩
    refine ⟨ht, hf, ?_, (rankOK_iff_closed_conflict U V K).mpr ?_⟩
    · intro e f hef he
      exact ha (Or.inl hef) he
    · intro e f hef he
      exact ha (Or.inr hef) he

/-- The assignment consisting of nodes reachable from the positive pin. -/
def Reach : α → Prop := Relation.ReflTransGen (Aug R U V K) T

theorem reach_closed : Closed (Aug R U V K) (Reach T R U V K) := by
  intro e f hef he
  exact Relation.ReflTransGen.tail he hef

theorem reach_least {X : α → Prop} (hX : Valid T F R U V K X) :
    ∀ e, Reach T R U V K e → X e := by
  obtain ⟨ht, _, hc⟩ := (valid_iff_closed_aug T F R U V K).mp hX
  intro e he
  exact closed_reachable hc ht he

theorem valid_reach_iff :
    Valid T F R U V K (Reach T R U V K) ↔ ¬ Reach T R U V K F := by
  constructor
  · exact fun h => h.2.1
  · intro hf
    exact (valid_iff_closed_aug T F R U V K).mpr
      ⟨Relation.ReflTransGen.refl, hf, reach_closed T R U V K⟩

theorem exists_valid_iff :
    (∃ X, Valid T F R U V K X) ↔ ¬ Reach T R U V K F := by
  constructor
  · rintro ⟨X, hX⟩ hF
    exact hX.2.1 (reach_least T F R U V K hX F hF)
  · intro hF
    exact ⟨Reach T R U V K, (valid_reach_iff T F R U V K).mpr hF⟩

/-- Positive witnesses force this threshold predicate, using no maximal witness. -/
def canonicalThreshold (X : α → Prop) (a : ι) (t : ℕ) : Prop :=
  ∃ e u, U a e u ∧ X e ∧ K < u + t

theorem canonicalThreshold_mono (X : α → Prop) :
    ∀ a s t, s ≤ t → canonicalThreshold U K X a s → canonicalThreshold U K X a t := by
  rintro a s t hst ⟨e, u, hu, he, hbad⟩
  exact ⟨e, u, hu, he, lt_of_lt_of_le hbad (Nat.add_le_add_left hst u)⟩

theorem canonicalThreshold_least {X : α → Prop} {H : ι → ℕ → Prop}
    (hpos : ∀ a e u t, U a e u → X e → K < u + t → H a t) :
    ∀ a t, canonicalThreshold U K X a t → H a t := by
  rintro a t ⟨e, u, hu, he, hbad⟩
  exact hpos a e u t hu he hbad

theorem rankOK_iff_exists_threshold {X : α → Prop} :
    RankOK U V K X ↔
      ∃ H : ι → ℕ → Prop,
        (∀ a s t, s ≤ t → H a s → H a t) ∧
        (∀ a e u t, U a e u → X e → K < u + t → H a t) ∧
        (∀ a f v, V a f v → H a v → X f) := by
  constructor
  · intro h
    refine ⟨canonicalThreshold U K X, canonicalThreshold_mono U K X X, ?_, ?_⟩
    · intro a e u t hu he hbad
      exact ⟨e, u, hu, he, hbad⟩
    · rintro a f v hv ⟨e, u, hu, he, hbad⟩
      exact (rankOK_iff_closed_conflict U V K).mp h ⟨a, u, v, hu, hv, hbad⟩ he
  · rintro ⟨H, _, hpos, hneg⟩ a e f u v hu hv he hf
    exact Nat.not_lt.mp (fun hbad => hf (hneg a f v hv (hpos a e u v hu he hbad)))

end Erdos107.RankImplication
