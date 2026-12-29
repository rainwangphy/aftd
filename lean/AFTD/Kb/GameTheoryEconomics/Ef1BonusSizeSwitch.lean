import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_bonus_size_switch

Topic: fair_division   Node: 2c15d75b092e

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. The sign test for adding one item on the route to ef1_four_vacancy_second_round, experiments 89334, 89341, 89343, 89345, 89350.

On four items 0,1,2,3 take any number n of observers at least three. One observer s scores a bundle 1 if it is contained in {3} and 0 otherwise. All other observers use EfBonus.rate t. For t=false their common scores by bit mask are (4,2,2,0,6,0,0,0,5,3,3,1,1,1,1,1). Going to t=true adds 4 exactly to bundles containing item 3 and preserves the sign of every single-item marginal at every bundle. Each profile allows a complete EF1 allocation with one deletion total per comparison. In every such allocation the bundle containing item 2 has size two if and only if t=false. Hence the profiles cannot use the same partition even with rematching.
-/

namespace EfBonus
open EfVacant Finset

def base (X : Bag 4) : ℕ :=
  if 3 ∈ X then
    if X.card = 1 then 5 else if X.card = 2 ∧ 2 ∉ X then 3 else 1
  else if X.card = 0 then 4 else if X.card = 1 then
    if 2 ∈ X then 6 else 2
  else 0

def rate (t : Bool) (X : Bag 4) := base X + if t ∧ 3 ∈ X then 4 else 0

def last (X : Bag 4) : ℕ := if X ⊆ {3} then 1 else 0

variable {n : ℕ}

def slot (a : Fin 4 → Fin n) (i : Fin n) := univ.filter fun x => a x = i

def Works (t : Bool) (a : Fin 4 → Fin n) (s : Fin n) :=
  (∀ i, i ≠ s → ∀ j, Test (rate t) (slot a i) (slot a j)) ∧
    ∀ j, Test last (slot a s) (slot a j)

def Failed (v : Bag 4 → ℕ) (X Y : Bag 4) := ¬ Test v X Y
instance (v : Bag 4 → ℕ) (X Y : Bag 4) : Decidable (Failed v X Y) := by
  unfold Failed Test
  infer_instance

lemma force {t a} {s : Fin n} (ok : Works t a s) (i j : Fin n)
    (h : Failed (rate t) (slot a i) (slot a j)) : i = s :=
  Classical.byContradiction fun no => h (ok.1 i no j)

lemma impossible {t a} {s : Fin n} (ok : Works t a s) (i j k : Fin n)
    (h : Failed (rate t) (slot a i) (slot a j)) (q : Failed last (slot a i) (slot a k)) : False := by
  rw [force ok i j h] at q
  exact q (ok.2 k)

lemma outside (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have sub : (univ : Finset (Fin n)) ⊆ {i,j} := by
    intro x _
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (h x)
  have e := card_le_card sub
  have e' := card_insert_le i ({j} : Finset (Fin n))
  simp only [card_univ,Fintype.card_fin,card_singleton] at *
  omega

lemma read (a : Fin 4 → Fin n) (i : Fin n) :
    slot a i =
    (if a 0 = i then {0} else ∅) ∪
    (if a 1 = i then {1} else ∅) ∪
    (if a 2 = i then {2} else ∅) ∪
    (if a 3 = i then {3} else ∅) := by
  ext x
  have aux (p : Prop) [Decidable p] (y : Fin 4) :
      x ∈ (if p then {y} else (∅ : Bag 4)) ↔ p ∧ x = y := by
    by_cases hp : p <;> simp [hp]
  simp only [slot,mem_filter,mem_univ,true_and,mem_union,aux]
  fin_cases x <;> simp

set_option maxHeartbeats 2000000

lemma size (hn : 3 ≤ n) {a : Fin 4 → Fin n} {s : Fin n} {t : Bool}
    (ok : Works t a s) : ((slot a (a 2)).card = 2 ↔ t = false) := by
  generalize h0 : a 0 = b
  generalize h1 : a 1 = c
  generalize h2 : a 2 = d
  generalize h3 : a 3 = e
  have desc (i) := read a i
  simp only [h0,h1,h2,h3] at desc
  clear h0 h1 h2 h3
  rw [desc]
  by_cases hcb : c = b
  · subst c
    by_cases hdb : d = b
    · subst d
      by_cases heb : e = b
      · subst e
        obtain ⟨k,hk,hk'⟩ := outside hn b b
        cases t
        · exact (impossible ok b k k (by simp only [desc,Ne.symm hk,↓reduceIte,union_empty]; decide) (by simp only [desc,Ne.symm hk,↓reduceIte,union_empty]; decide)).elim
        · simp only [↓reduceIte]; decide
      cases t
      · exact (impossible ok b e e (by simp only [desc,heb,Ne.symm heb,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,heb,Ne.symm heb,↓reduceIte,union_empty,empty_union]; decide)).elim
      · simp only [heb,↓reduceIte,union_empty]; decide
    by_cases heb : e = b
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b d
      cases t
      · exact (impossible ok b k k (by simp only [desc,hdb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide) (by simp only [desc,hdb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide)).elim
      · simp only [Ne.symm hdb,↓reduceIte,union_empty,empty_union]; decide
    by_cases hed : e = d
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b d
      cases t
      · simp only [Ne.symm hdb,↓reduceIte,union_empty,empty_union]; decide
      · exact (impossible ok b k k (by simp only [desc,hdb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide) (by simp only [desc,hdb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide)).elim
    cases t
    · exact (impossible ok b e e (by simp only [desc,hdb,heb,Ne.symm heb,Ne.symm hed,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,hdb,heb,Ne.symm heb,Ne.symm hed,↓reduceIte,union_empty,empty_union]; decide)).elim
    · simp only [Ne.symm hdb,hed,↓reduceIte,union_empty,empty_union]; decide
  by_cases hdb : d = b
  · subst d
    by_cases heb : e = b
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b c
      cases t
      · exact (impossible ok b k k (by simp only [desc,hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide) (by simp only [desc,hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide)).elim
      · simp only [hcb,↓reduceIte,union_empty]; decide
    by_cases hec : e = c
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b c
      cases t
      · simp only [hcb,↓reduceIte,union_empty]; decide
      · exact (impossible ok b c k (by simp only [desc,hcb,Ne.symm hcb,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty]; decide)).elim
    cases t
    · simp only [hcb,heb,↓reduceIte,union_empty]; decide
    · exact (impossible ok b e e (by simp only [desc,hcb,heb,Ne.symm heb,Ne.symm hec,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,hcb,heb,Ne.symm heb,Ne.symm hec,↓reduceIte,union_empty,empty_union]; decide)).elim
  by_cases hdc : d = c
  · subst d
    by_cases heb : e = b
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b c
      cases t
      · simp only [Ne.symm hcb,↓reduceIte,union_empty,empty_union]; decide
      · exact (impossible ok c b k (by simp only [desc,hcb,Ne.symm hcb,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,Ne.symm hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty,empty_union]; decide)).elim
    by_cases hec : e = c
    · subst e
      obtain ⟨k,hk,hk'⟩ := outside hn b c
      cases t
      · exact (impossible ok c k k (by simp only [desc,Ne.symm hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,Ne.symm hcb,Ne.symm hk,Ne.symm hk',↓reduceIte,union_empty,empty_union]; decide)).elim
      · simp only [Ne.symm hcb,↓reduceIte,empty_union]; decide
    cases t
    · simp only [Ne.symm hcb,hec,↓reduceIte,union_empty,empty_union]; decide
    · exact (impossible ok c e e (by simp only [desc,Ne.symm hcb,Ne.symm heb,hec,Ne.symm hec,↓reduceIte,union_empty,empty_union]; decide) (by simp only [desc,Ne.symm hcb,Ne.symm heb,hec,Ne.symm hec,↓reduceIte,union_empty,empty_union]; decide)).elim
  by_cases heb : e = b
  · subst e
    cases t
    · have f := force ok c d (by simp only [desc,Ne.symm hcb,Ne.symm hdb,hdc,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      have g := force ok b d (by simp only [desc,hcb,hdb,Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      exact False.elim <| Ne.symm hcb (g.trans f.symm)
    · simp only [Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide
  by_cases hec : e = c
  · subst e
    cases t
    · have f := force ok b d (by simp only [desc,hcb,hdb,Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      have g := force ok c d (by simp only [desc,Ne.symm hcb,Ne.symm hdb,hdc,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      exact False.elim <| hcb (g.trans f.symm)
    · simp only [Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide
  by_cases hed : e = d
  · subst e
    cases t
    · simp only [Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide
    · have f := force ok b d (by simp only [desc,hcb,hdb,Ne.symm hdb,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      have g := force ok c d (by simp only [desc,Ne.symm hcb,Ne.symm hdb,hdc,Ne.symm hdc,↓reduceIte,union_empty,empty_union]; decide)
      exact False.elim <| hcb (g.trans f.symm)
  cases t
  · have f := force ok b d (by simp only [desc,hcb,hdb,Ne.symm hdb,Ne.symm hdc,heb,hed,↓reduceIte,union_empty,empty_union]; decide)
    have g := force ok c d (by simp only [desc,Ne.symm hcb,Ne.symm hdb,hdc,Ne.symm hdc,hec,hed,↓reduceIte,union_empty,empty_union]; decide)
    exact False.elim <| hcb (g.trans f.symm)
  · simp only [Ne.symm hdb,Ne.symm hdc,hed,↓reduceIte,union_empty,empty_union]; decide

lemma examples {s : Fin n} (hn : 3 ≤ n) (t : Bool) :
    ∃ a : Fin 4 → Fin n, Works t a s := by
  obtain ⟨j,hj,_⟩ := outside hn s s
  obtain ⟨k,hk,hkj⟩ := outside hn s j
  cases t
  · let a : Fin 4 → Fin n := ![s,j,k,k]
    have patterns (i) : slot a i = {0} ∨ slot a i = {1} ∨
        slot a i = {2,3} ∨ slot a i = ∅ := by
      by_cases e : i = s
      · subst i
        left
        simp [read,a,hj,hk]
      by_cases f : i = j
      · subst i
        right; left
        simp [read,a,hkj,hj.symm]
      by_cases r : i = k
      · subst i
        right; right; left
        simp [read,a,hk.symm,hkj.symm]
      right; right; right
      simp [read,a,Ne.symm e,Ne.symm f,Ne.symm r]
    have p : slot a s = {0} := by simp [read,a,hj,hk]
    refine ⟨a,fun i _ r => ?_,fun r => ?_⟩
    · rcases patterns i with e|e|e|e <;> rcases patterns r with f|f|f|f <;>
        rw [e,f] <;> unfold Test <;> decide
    rw [p]
    rcases patterns r with f|f|f|f <;> rw [f] <;> unfold Test <;> decide
  let a : Fin 4 → Fin n := fun _ => j
  have patterns (i) : slot a i = univ ∨ slot a i = ∅ := by
    by_cases e : j = i
    · left; simp [slot,a,e]
    right; simp [slot,a,e]
  have p : slot a s = ∅ := by simp [slot,a,hj]
  refine ⟨a,fun i _ r => ?_,fun r => ?_⟩
  · rcases patterns i with e|e <;> rcases patterns r with f|f <;>
      rw [e,f] <;> unfold Test <;> decide
  rw [p]
  rcases patterns r with f|f <;> rw [f] <;> unfold Test <;> decide

end EfBonus

open EfBonus EfVacant in
theorem ef1_bonus_size_switch :
    (∀ X : Bag 4, rate true X = rate false X + if 3 ∈ X then 4 else 0) ∧
    (∀ X : Bag 4, ∀ g : Fin 4, g ∉ X →
      ((rate false X < rate false (insert g X) ↔ rate true X < rate true (insert g X)) ∧
       (rate false (insert g X) < rate false X ↔ rate true (insert g X) < rate true X))) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (s : Fin n) (t : Bool), ∃ a, Works t a s) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (a : Fin 4 → Fin n) (s : Fin n) (t : Bool),
      Works t a s → ((slot a (a 2)).card = 2 ↔ t = false)) := by
  refine ⟨fun X => by simp [EfBonus.rate],?_,fun n hn _ t => examples hn t,fun n hn _ _ _ h => size hn h⟩
  decide +kernel
