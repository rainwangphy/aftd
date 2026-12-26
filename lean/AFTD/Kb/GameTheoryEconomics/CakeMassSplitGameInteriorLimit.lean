import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameClosed
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame

/-!
# cake_mass_split_game_interior_limit

Topic: fair_division   Node: bc6cfa7db855

Provenance: helper lemma. OP-4379, proof of cake_cut_minimax_threshold, session 1. Uses the finite-table approach from cake_finite_query_game_criterion.

With positive surrounding columns and a positive parent, if the mass game wins after every strictly interior split matching each interior coordinate of a prescribed legal split, it also wins after that prescribed split.
-/

set_option maxHeartbeats 1000000

theorem cake_mass_split_game_interior_limit {n : ℕ} {C : WithTop ℕ} {ε : ℝ} {B : ℕ}
    (L R : List (Fin n → ℝ)) (u v : Fin n → ℝ)
    (hL : ∀ a ∈ L, ∀ i, 0 < a i) (hR : ∀ a ∈ R, ∀ i, 0 < a i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ u i)
    (h : ∀ w : Fin n → ℝ, (∀ i, 0 < w i ∧ w i < u i) →
      (∀ i, 0 < v i → v i < u i → w i = v i) →
      cake_mass_split_game ε C B (L ++ w :: (u - w) :: R)) :
    cake_mass_split_game ε C B (L ++ v :: (u - v) :: R) := by
  classical
  let a (t : ℝ) := min 1 (max 0 t)
  let m (i : Fin n) := if 0 < v i ∧ v i < u i then v i else u i / 2
  let w (t : ℝ) (i : Fin n) := (1 - a t) * v i + a t * m i
  have hm (i : Fin n) : 0 < m i ∧ m i < u i := by
    unfold m
    split
    · assumption
    exact ⟨half_pos (hu i),half_lt_self (hu i)⟩
  have bounds (t : ℝ) (i : Fin n) :
      0 ≤ w t i ∧ w t i ≤ u i ∧ (0 < a t → 0 < w t i ∧ w t i < u i) := by
    have p : 0 ≤ a t := le_min zero_le_one (le_max_left _ _)
    have q : 0 ≤ 1 - a t := sub_nonneg.mpr (min_le_left _ _)
    have A := mul_nonneg q (hv i).1
    have D := mul_le_mul_of_nonneg_left (hv i).2 q
    unfold w
    refine ⟨add_nonneg A (mul_nonneg p (hm i).1.le),?_,fun e => ⟨?_,?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_left (hm i).2.le p]
    · exact add_pos_of_nonneg_of_pos A (mul_pos e (hm i).1)
    linarith [mul_lt_mul_of_pos_left (hm i).2 e]
  have cw : Continuous w := by unfold w a; fun_prop
  let lift := fun (f : Fin n → ℝ) (_ : ℝ) => f
  let S := L.map lift ++ w :: (lift u - w) :: R.map lift
  have hs : ∀ f ∈ S, CakeClosure.Good f := by
    simp only [S,List.mem_append,List.mem_cons,List.mem_map]
    rintro _ (⟨f,hf,rfl⟩ | rfl | rfl | ⟨f,hf,rfl⟩)
    · exact ⟨continuous_const,fun _ i => (hL f hf i).le⟩
    · exact ⟨cw,fun t i => (bounds t i).1⟩
    · exact ⟨continuous_const.sub cw,fun t i => sub_nonneg.mpr (bounds t i).2.1⟩
    exact ⟨continuous_const,fun _ i => (hR f hf i).le⟩
  have cc := CakeClosure.closed C B (fun _ : ℝ => ε) continuous_const S hs
  have eq (t : ℝ) : CakeClosure.atX S t = L ++ w t :: (u - w t) :: R := by
    simp [S,CakeClosure.atX,List.map_map,Function.comp_def,lift]
  have sub : Set.Ioo (0:ℝ) 1 ⊆ {t | cake_mass_split_game ε C B (CakeClosure.atX S t)} := by
    intro t ht
    simp only [Set.mem_setOf_eq,eq]
    apply h _ (fun i => (bounds t i).2.2 (lt_min zero_lt_one (lt_max_of_lt_right ht.1)))
    intro i hi ei
    simp only [w,m,hi,ei,and_self,↓reduceIte]
    ring
  have at0 : (0:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  have H := cc.closure_subset (closure_mono sub at0)
  have wz : w 0 = v := by ext; simp [w,a]
  simpa only [Set.mem_setOf_eq,eq,wz] using H
