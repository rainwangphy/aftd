import AFTD.Prelude

/-!
# condorcet_rank_avoidance_order

Topic: social_choice   Node: 2511de534ba3

Provenance: helper lemma. OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/square.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. Conditional association in directed percolation is discussed in https://arxiv.org/abs/math/0408176 (Theorems 1.2 and 3.1).

Fix a natural number n and Q of type RankOrder.Cond. If RankOrder.Transition Q k holds for each k below n, then RankOrder.rising Q n holds. Moreover for every two finite subsets S and C of the first n indices, Q n S applied to the function sending x to the negative of RankOrder.cold S x is at most Q n (S union C) applied to the same function.
-/

open Finset

namespace RankOrder

abbrev State := ℕ → ℕ
abbrev Obs := State → ℝ
abbrev Cond := ℕ → Finset ℕ → Obs → ℝ

noncomputable def av (S : Finset ℕ) (x : State) : ℝ := by
  classical
  exact if ∀ i ∈ S, 1 ≤ x i then 1 else 0

noncomputable def cold (S : Finset ℕ) (x : State) : ℝ := by
  classical
  exact if ∀ i ∈ S, x i ≤ 1 then 1 else 0

lemma av_inc (C : Finset ℕ) : Monotone (av C) := by
  intro x y h
  unfold av
  split_ifs with a b b
  · exact le_rfl
  · exact False.elim (b fun i hi => (a i hi).trans (h i))
  · norm_num
  · exact le_rfl

lemma cold_inc (S : Finset ℕ) : Monotone (fun x => -cold S x) := by
  intro x y h
  apply neg_le_neg
  unfold cold
  split_ifs with a b b
  · exact le_rfl
  · exact False.elim (b fun i hi => (h i).trans (a i hi))
  · norm_num
  · exact le_rfl

def rising (Q : Cond) (k : ℕ) :=
  ∀ S T : Finset ℕ, S ⊆ T → T ⊆ range k → ∀ f : Obs, Monotone f → Q k S f ≤ Q k T f

noncomputable def blend (x a b : ℝ) := (1-x)*a+x*b

structure Transition (Q : Cond) (k : ℕ) : Prop where
  order : ∀ S ⊆ range k, ∀ f g : Obs, f ≤ g → Q k S f ≤ Q k S g
  update : ∃ (C : Finset ℕ) (u : ℝ → ℝ) (F G : Obs → Obs),
    C ⊆ range k ∧ Monotone u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
    (∀ f, Monotone f → Monotone (F f) ∧ Monotone (G f) ∧ F f ≤ G f) ∧
    (∀ S ⊆ range k, ∀ f, Q (k+1) S f = Q k S (F f)) ∧
    (∀ S ⊆ range k, ∀ f, Q (k+1) (insert k S) f =
      blend (u (Q k S (av C))) (Q k S (G f)) (Q k (S ∪ C) (G f)))

lemma advance (Q : Cond) (k : ℕ) (tr : Transition Q k) (R : rising Q k) :
    rising Q (k+1) := by
  obtain ⟨C,u,F,G,sub,ui,ub,mc,free,pin⟩ := tr.update
  intro S T st tt f mf
  obtain ⟨ff,gg,fg⟩ := mc f mf
  have later (U : Finset ℕ) (h : U ⊆ range k) :
      Q (k+1) U f ≤ Q (k+1) (insert k U) f := by
    rw [free _ h,pin _ h]
    have le := R U (U ∪ C) subset_union_left (union_subset h sub) (G f) gg
    apply le_trans (tr.order _ h _ _ fg)
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left le (ub (Q k U (av C))).1]
  rw [range_add_one] at tt
  have small (U : Finset ℕ) (ut : U ⊆ T) (h : k ∉ U) : U ⊆ range k := by
    intro i hi
    exact (mem_insert.mp (tt (ut hi))).resolve_left (fun e => h (e ▸ hi))
  by_cases hT : k ∈ T
  · have t := small (T.erase k) (erase_subset _ _) (notMem_erase _ _)
    by_cases hS : k ∈ S
    · have s := small (S.erase k) ((erase_subset _ _).trans st) (notMem_erase _ _)
      have l := erase_subset_erase k st
      have w := ui (R _ _ l t _ (av_inc C))
      have a := R _ _ l t _ gg
      have b := R _ _ (union_subset_union l (Subset.refl C)) (union_subset t sub) _ gg
      have c := R (T.erase k) _ subset_union_left (union_subset t sub) _ gg
      have d := (ub (Q k (S.erase k) (av C)))
      have ps := pin _ s f
      have pt := pin _ t f
      rw [insert_erase hS] at ps
      rw [insert_erase hT] at pt
      rw [ps,pt]
      unfold blend
      linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr d.2),
        mul_le_mul_of_nonneg_left b d.1,mul_le_mul_of_nonneg_right w (sub_nonneg.mpr c)]
    · have l : S ⊆ T.erase k := by
        intro i hi
        exact mem_erase.mpr ⟨fun e => hS (e ▸ hi),st hi⟩
      have z := later _ t
      rw [insert_erase hT] at z
      apply le_trans _ z
      rw [free _ (small S st hS),free _ t]
      exact R _ _ l t _ ff
  · have t := small T Subset.rfl hT
    rw [free _ (st.trans t),free _ t]
    exact R _ _ st t _ ff

end RankOrder

theorem condorcet_rank_avoidance_order (n : ℕ) (Q : RankOrder.Cond)
    (updates : ∀ k<n, RankOrder.Transition Q k) :
    RankOrder.rising Q n ∧
    ∀ S C : Finset ℕ, S ⊆ range n → C ⊆ range n →
      Q n S (fun x => -RankOrder.cold S x) ≤ Q n (S ∪ C) (fun x => -RankOrder.cold S x) := by
  have H : RankOrder.rising Q n := by
    induction n with
    | zero =>
      intro S T st t f _
      have ht : T = ∅ := by simpa using t
      have hs : S = ∅ := by simpa using st.trans t
      rw [hs,ht]
    | succ n ih =>
      exact RankOrder.advance Q n (updates n (by omega))
        (ih fun k hk => updates k (by omega))
  exact ⟨H,fun S C s c => H S _ subset_union_left (union_subset s c) _ (RankOrder.cold_inc S)⟩
