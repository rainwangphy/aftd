import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCriticalRows
import AFTD.Kb.GameTheoryEconomics.Ef1FourCriticalCompletion
import AFTD.Kb.GameTheoryEconomics.Ef1FourLabelCriterion

/-!
# ef1_four_two_pending_labels

Topic: fair_division   Node: 360a1b0558ed

Provenance: helper lemma. Step toward ef1_arbitrary_valuations_four_agents (OP-4560), extending the local argument of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, §4 to four agents.

Suppose no complete EF1 allocation exists for four agents, and all but two items x,y are partitioned into slots so that each agent weakly prefers its own slot. There are choices of favorite slots after adding just x or just y to each possible slot such that for every popular label rule, either the x-row or the y-row of labels is constant or a label is absent from both rows.
-/

namespace EfCritical
open Finset
variable {m : ℕ} {v : Fin 4 → Finset (Fin m) → ℝ} {A : Fin 4 → Finset (Fin m)}
  {x y : Fin m} {d : Fin 4 → Fin 4} {X Y : Fin 4 → Fin 4 → Fin 4}

lemma row_pick (ht : ∀ i j, v i (A j) ≤ v i (A i)) (hd : ∀ i, d i ≠ i)
    (hr : ∀ i j, j ≠ i → v i (A j) ≤ v i (A (d i))) (z : Fin m) :
    ∃ U, Row d U ∧ Tops v A z U := by
  have pick (p i : Fin 4) : ∃ k, (k = p ∨ k = (if i = p then d i else i)) ∧
      ∀ j, v i (update A z p j) ≤ v i (update A z p k) := by
    let t := if i = p then d i else i
    have htp : t ≠ p := by
      by_cases h : i = p
      · subst i
        simpa [t] using hd p
      · simpa [t,h] using h
    have top (j : Fin 4) (hj : j ≠ p) :
        v i (update A z p j) ≤ v i (update A z p t) := by
      rw [update_other hj,update_other htp]
      by_cases h : i = p
      · subst i
        simpa [t] using hr p j hj
      · simpa only [t,if_neg h] using ht i j
    rcases le_total (v i (update A z p t)) (v i (update A z p p)) with h|h
    · refine ⟨p,Or.inl rfl,fun j => ?_⟩
      by_cases hj : j = p
      · rw [hj]
      exact (top j hj).trans h
    · refine ⟨t,Or.inr rfl,fun j => ?_⟩
      by_cases hj : j = p
      · rw [hj]; exact h
      exact top j hj
  choose U hU htop using pick
  refine ⟨U,⟨?_,?_⟩,htop⟩
  · intro p i hip
    simpa only [if_neg hip,or_comm] using hU p i
  · intro p
    simpa using hU p p

lemma from_weak_values (hxy : x ≠ y) (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (ht : ∀ i j, v i (A j) ≤ v i (A i)) (hno : NoMatch v A x y) :
    ∃ d X Y, (∀ i, d i ≠ i) ∧ (∀ i j, j ≠ i → v i (A j) ≤ v i (A (d i))) ∧
      Tops v A x X ∧ Tops v A y Y ∧ Row d X ∧ Row d Y ∧ Blocked X Y := by
  have choose_d (i : Fin 4) :
      ∃ j, j ≠ i ∧ ∀ k, k ≠ i → v i (A k) ≤ v i (A j) := by
    have hne : (univ.erase i).Nonempty := by
      rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      decide
    obtain ⟨j,hj,h⟩ := exists_max_image _ (fun k => v i (A k)) hne
    exact ⟨j,(mem_erase.mp hj).1,fun k hk => h k (mem_erase.mpr ⟨hk,mem_univ _⟩)⟩
  choose d hd hr using choose_d
  obtain ⟨X,rx,hX⟩ := row_pick ht hd hr x
  obtain ⟨Y,ry,hY⟩ := row_pick ht hd hr y
  exact ⟨d,X,Y,hd,hr,hX,hY,rx,ry,blocked_of_values hxy hx hy ht hX hY hno⟩

lemma global_blocks_completions
    (hxy : x ≠ y) (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (hA : ∀ g, g ≠ x → g ≠ y → ∃! j, g ∈ A j)
    (hn : ¬ ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let B : Fin 4 → Finset (Fin m) := fun k => univ.filter (fun g => a g = k)
      v i (B j) ≤ v i (B i) ∨ ∃ g ∈ B i ∪ B j, v i ((B j).erase g) ≤ v i ((B i).erase g)) :
    NoMatch v A x y := by
  rintro p q ⟨σ,hσ⟩
  have slot (g : Fin m) : ∃ k, ∀ j, g ∈ full A x y p q j ↔ k = j := by
    by_cases hgx : g = x
    · subst g
      refine ⟨p,fun j => ?_⟩
      unfold full update
      split_ifs <;> simp [hxy,hx] <;> grind
    by_cases hgy : g = y
    · subst g
      refine ⟨q,fun j => ?_⟩
      unfold full update
      split_ifs <;> simp [hxy.symm,hy] <;> grind
    obtain ⟨k,hk,hu⟩ := hA g hgx hgy
    refine ⟨k,fun j => ?_⟩
    have hm : g ∈ A j ↔ k = j :=
      ⟨fun h => (hu j h).symm,fun e => e ▸ hk⟩
    unfold full update
    split_ifs <;> simp only [mem_insert,hgx,hgy,false_or,hm]
  choose r hr using slot
  have he (i : Fin 4) :
      univ.filter (fun g => σ.symm (r g) = i) = full A x y p q (σ i) := by
    ext g
    simp only [mem_filter,mem_univ,true_and,hr,Equiv.symm_apply_eq]
  apply hn
  refine ⟨fun g => σ.symm (r g),fun i j => ?_⟩
  dsimp only
  rw [he,he]
  exact hσ i (σ j)

end EfCritical

open EfCritical FourVotes in
theorem ef1_four_two_pending_labels {m : ℕ} (v : Fin 4 → Finset (Fin m) → ℝ)
    (A : Fin 4 → Finset (Fin m)) (x y : Fin m) (hxy : x ≠ y)
    (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (hA : ∀ g, g ≠ x → g ≠ y → ∃! j, g ∈ A j)
    (ht : ∀ i j, v i (A j) ≤ v i (A i))
    (hn : ¬ ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let B : Fin 4 → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (B j) ≤ v i (B i) ∨ ∃ g ∈ B i ∪ B j, v i ((B j).erase g) ≤ v i ((B i).erase g)) :
    ∃ X Y, Tops v A x X ∧ Tops v A y Y ∧
      ∀ L : Rule, Selects L →
        (∃ p, ∀ i, L (X i) = p) ∨ (∃ p, ∀ i, L (Y i) = p) ∨
        ∃ p, (∀ i, L (X i) ≠ p) ∧ (∀ i, L (Y i) ≠ p) := by
  have hno := global_blocks_completions hxy hx hy hA hn
  obtain ⟨d,X,Y,hd,_,htx,hty,rx,ry,h⟩ := from_weak_values hxy hx hy ht hno
  refine ⟨X,Y,htx,hty,fun L hl => ?_⟩
  have hp (p) : Popular (X p) (L (X p)) := hl _ fun hi =>
    h p p _ hi fun i => Or.inl rfl
  have hq (p) : Popular (Y p) (L (Y p)) := hl _ fun hi =>
    h p p _ hi fun i => Or.inr (Or.inl rfl)
  by_cases hcov : ∀ p, (∃ i, L (X i) = p) ∨ ∃ i, L (Y i) = p
  · rcases ef1_four_critical_rows d (L ∘ X) (L ∘ Y) X Y hd rx ry h hp hq hcov with h1|h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · push Not at hcov
    exact Or.inr (Or.inr hcov)
