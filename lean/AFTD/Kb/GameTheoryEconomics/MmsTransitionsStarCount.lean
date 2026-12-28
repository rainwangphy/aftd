import AFTD.Prelude

/-!
# mms_transitions_star_count

Topic: fair_division   Node: 3fdf6fd10e67

Provenance: helper lemma. IN-3213, OP-4106. Test of the route from mms_five_self_dual_rainbow to subadditive_half_mms. See state/campaigns/subadditive_half_mms/six_transitions.md. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4. Experiment 86370.

On n positions, n at least five, let F be a relation on ordered triples. For every two disjoint pairs and a separate singleton, one can order the pairs so that all triples from the first pair to the second, followed by either the other member of the second pair or the singleton, satisfy F. At most n(n−2) ordered triples of distinct positions fail F.
-/

set_option maxHeartbeats 2000000
namespace MmsTransitionStar

open scoped Classical

variable {n : ℕ}

def Rule (F : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∀ (p x i y j : Fin n), [p,x,i,y,j].Nodup →
    ((F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
      F x i y ∧ F x i j ∧ F x y i ∧ F x y j) ∨
     (F i p x ∧ F i p j ∧ F i x p ∧ F i x j ∧
      F y p x ∧ F y p j ∧ F y x p ∧ F y x j))

theorem spare (hn : 5 ≤ n) (a b c j : Fin n) :
    ∃ v : Fin n, v ∉ [a,b,c,j] := by
  by_contra! h
  have sub : (Finset.univ : Finset (Fin n)) ⊆ [a,b,c,j].toFinset :=
    fun v _ => List.mem_toFinset.mpr (h v)
  have h4 : n ≤ 4 := by
    simpa using (Finset.card_le_card sub).trans (List.toFinset_card_le [a,b,c,j])
  omega

variable (F : Fin n → Fin n → Fin n → Prop)

-- If the starts and ends both differ, group the first start with the second end
-- and the second start with the first end. Pad repeated coordinates with spares.
theorem conflict (hn : 5 ≤ n) (h : Rule F) (a b c d j : Fin n)
    (hab : [a,b,j].Nodup) (hcd : [c,d,j].Nodup)
    (h₁ : ¬ F a b j) (h₂ : ¬ F c d j) : a = c ∨ b = d := by
  by_contra! ne
  simp [List.nodup_cons, not_or] at hab hcd
  obtain ⟨x,hx,dx⟩ : ∃ x, x ∉ [a,b,c,j] ∧ (d = a ∨ d = x) := by
    by_cases hd : d = a
    · obtain ⟨v,hv⟩ := spare hn a b c j
      exact ⟨v,hv,.inl hd⟩
    · exact ⟨d, by simp [not_or]; grind, .inr rfl⟩
  simp [not_or] at hx
  obtain ⟨y,hy,cy⟩ : ∃ y, y ∉ [a,x,b,j] ∧ (c = b ∨ c = y) := by
    by_cases hc : c = b
    · obtain ⟨v,hv⟩ := spare hn a x b j
      exact ⟨v,hv,.inl hc⟩
    · exact ⟨c, by simp [not_or]; grind, .inr rfl⟩
  have nd : [a,x,b,y,j].Nodup := by
    simp [List.nodup_cons, not_or] at hy ⊢
    grind
  rcases h a x b y j nd with t | t
  · exact h₁ t.2.1
  · apply h₂
    rcases t with ⟨_,ba,_,bx,_,ya,_,yx⟩
    grind

noncomputable def fiber (j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun t => [t.1,t.2,j].Nodup ∧ ¬ F t.1 t.2 j

theorem missing (a b j : Fin n) (nd : [a,b,j].Nodup) (no : ¬ F a b j) : (a,b) ∈ fiber F j :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd,no⟩

theorem eraseTwo (j k : Fin n) (hk : k ≠ j) :
    ((Finset.univ.erase j).erase k).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

theorem fiberBound (hn : 5 ≤ n) (h : Rule F) (j : Fin n) :
    (fiber F j).card ≤ n - 2 := by
  have pair (p q : Fin n × Fin n) (hp : p ∈ fiber F j) (hq : q ∈ fiber F j) :
      p.1 = q.1 ∨ p.2 = q.2 := by
    obtain ⟨nd₁,no₁⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨nd₂,no₂⟩ := (Finset.mem_filter.mp hq).2
    exact conflict F hn h _ _ _ _ j nd₁ nd₂ no₁ no₂
  have distinct (p : Fin n × Fin n) (hp : p ∈ fiber F j) :
      p.1 ≠ p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j := by
    have nd := (Finset.mem_filter.mp hp).2.1
    simp [List.nodup_cons, not_or] at nd
    grind
  by_cases hs : (fiber F j).Nonempty
  · obtain ⟨w,hw⟩ := hs
    by_cases starts : ∀ p ∈ fiber F j, p.1 = w.1
    · rw [← eraseTwo j w.1 (distinct w hw).2.1]
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        have hne := distinct p hp
        exact Finset.mem_erase.mpr ⟨by rw [← starts p hp]; exact hne.1.symm,
          Finset.mem_erase.mpr ⟨hne.2.2, Finset.mem_univ _⟩⟩
      · intro p hp q hq he
        exact Prod.ext ((starts p hp).trans (starts q hq).symm) he
    · push Not at starts
      obtain ⟨v,hv,ne⟩ := starts
      have vw := (pair v w hv hw).resolve_left ne
      have ends (p) (hp : p ∈ fiber F j) : p.2 = w.2 := by
        rcases pair p w hp hw with eq | eq
        · exact ((pair p v hp hv).resolve_left (fun e => ne (e.symm.trans eq))).trans vw
        · exact eq
      rw [← eraseTwo j w.2 (distinct w hw).2.2]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have hne := distinct p hp
        exact Finset.mem_erase.mpr ⟨by rw [← ends p hp]; exact hne.1,
          Finset.mem_erase.mpr ⟨hne.2.1, Finset.mem_univ _⟩⟩
      · intro p hp q hq he
        exact Prod.ext he ((ends p hp).trans (ends q hq).symm)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem sumRotate (f : Fin n → Fin n → Fin n → ℕ) :
    (∑ a, ∑ b, ∑ j, f a b j) = ∑ j, ∑ a, ∑ b, f a b j := by
  calc
    _ = ∑ a, ∑ j, ∑ b, f a b j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem count :
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card =
      ∑ j, (fiber F j).card := by
  simp only [fiber, Finset.card_filter, Fintype.sum_prod_type]
  exact sumRotate (fun a b j : Fin n => if [a,b,j].Nodup ∧ ¬ F a b j then 1 else 0)

end MmsTransitionStar

open MmsTransitionStar

open scoped Classical

theorem mms_transitions_star_count {n : ℕ} (hn : 5 ≤ n)
    (F : Fin n → Fin n → Fin n → Prop)
    (h : ∀ (p x i y j : Fin n), [p,x,i,y,j].Nodup →
      ((F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
        F x i y ∧ F x i j ∧ F x y i ∧ F x y j) ∨
       (F i p x ∧ F i p j ∧ F i x p ∧ F i x j ∧
        F y p x ∧ F y p j ∧ F y x p ∧ F y x j))) :
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card ≤ n * (n - 2) := by
  rw [MmsTransitionStar.count]
  calc
    _ ≤ ∑ _j : Fin n, (n - 2) := Finset.sum_le_sum fun j _ => fiberBound F hn h j
    _ = _ := by simp
