import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTransitionsStarCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_transitions_star_sharp

Topic: fair_division   Node: 2d582f12fc39

Provenance: helper lemma. IN-3213, OP-4106. Test of the route from mms_five_self_dual_rainbow to subadditive_half_mms. See state/campaigns/subadditive_half_mms/six_transitions.md. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4. Experiment 86370.

For every n at least five there is a relation satisfying the two-pair and singleton condition of mms_transitions_star_count with exactly n(n−2) missing ordered triples of distinct positions.
-/

open MmsTransitionStar
open scoped Classical

theorem mms_transitions_star_sharp {n : ℕ} (hn : 5 ≤ n) :
    ∃ F : Fin n → Fin n → Fin n → Prop,
      (∀ (p x i y j : Fin n), [p,x,i,y,j].Nodup →
        ((F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
          F x i y ∧ F x i j ∧ F x y i ∧ F x y j) ∨
         (F i p x ∧ F i p j ∧ F i x p ∧ F i x j ∧
          F y p x ∧ F y p j ∧ F y x p ∧ F y x j))) ∧
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
        [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card = n * (n - 2) := by
  -- Fail precisely when the middle position is the least one outside the last.
  let F := fun (_ b j : Fin n) => ∃ z : Fin n, z ≠ j ∧ z < b
  have hr : Rule F := by
    intro p x i y j nd
    simp [List.nodup_cons, not_or] at nd
    have sides : (∃ z, (z = p ∨ z = x) ∧ z < i ∧ z < y) ∨
        (∃ z, (z = i ∨ z = y) ∧ z < p ∧ z < x) := by
      by_cases hp : p < i ∧ p < y
      · exact .inl ⟨p,.inl rfl,hp⟩
      by_cases hx : x < i ∧ x < y
      · exact .inl ⟨x,.inr rfl,hx⟩
      by_cases hi : i < p ∧ i < x
      · exact .inr ⟨i,.inl rfl,hi⟩
      exact .inr ⟨y,.inr rfl,by omega⟩
    rcases sides with ⟨z,hz,hi,hy⟩ | ⟨z,hz,hp,hx⟩
    · have zi : z ≠ i := hi.ne
      have zy : z ≠ y := hy.ne
      have zj : z ≠ j := by grind
      exact .inl ⟨⟨z,zy,hi⟩,⟨z,zj,hi⟩,⟨z,zi,hy⟩,⟨z,zj,hy⟩,
                   ⟨z,zy,hi⟩,⟨z,zj,hi⟩,⟨z,zi,hy⟩,⟨z,zj,hy⟩⟩
    · have zp : z ≠ p := hp.ne
      have zx : z ≠ x := hx.ne
      have zj : z ≠ j := by grind
      exact .inr ⟨⟨z,zx,hp⟩,⟨z,zj,hp⟩,⟨z,zp,hx⟩,⟨z,zj,hx⟩,
                   ⟨z,zx,hp⟩,⟨z,zj,hp⟩,⟨z,zp,hx⟩,⟨z,zj,hx⟩⟩
  refine ⟨F,hr,le_antisymm (mms_transitions_star_count hn F hr) ?_⟩
  rw [MmsTransitionStar.count]
  calc
    _ = ∑ _j : Fin n, (n - 2) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      let U := Finset.univ.erase j
      have hu : U.Nonempty := by
        apply Finset.card_pos.mp
        unfold U
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let b := U.min' hu
      have hb : b ≠ j := (Finset.mem_erase.mp (Finset.min'_mem U hu)).1
      rw [← eraseTwo j b hb]
      refine Finset.card_le_card_of_injOn (fun a => (a,b)) ?_ ?_
      · intro a ha
        obtain ⟨ab,ha'⟩ := Finset.mem_erase.mp ha
        have aj := (Finset.mem_erase.mp ha').1
        refine missing F a b j (by simp [ab,aj,hb]) ?_
        rintro ⟨z,hz,lt⟩
        have hzU : z ∈ U := Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩
        exact lt.not_ge (Finset.min'_le U z hzU)
      · intro a _ c _ eq
        exact congrArg Prod.fst eq
