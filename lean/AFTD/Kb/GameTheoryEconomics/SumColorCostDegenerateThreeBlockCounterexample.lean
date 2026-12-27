import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SlowColorTwelveScores
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive

/-!
# sum_color_cost_degenerate_three_block_counterexample

Topic: combinatorial_games   Node: cb3b225fed8b

Provenance: original. Related work: Counterexample to OP-4562, Hexagon 2612.07336v1 Question 7.1. The paper reports checks of 2-degenerate graphs through ten vertices and asks whether every k-degenerate graph has slow-color cost at most (k+2)n/2.

There exists a 2-degenerate graph on 36 vertices with slow-coloring game cost at least 73. This exceeds twice its order and refutes the proposed bound for all k-degenerate graphs.
-/

open Finset in
theorem sum_color_cost_degenerate_three_block_counterexample :
    ∃ G : SimpleGraph (Fin 3 × Fin 12),
      simple_graph_is_degenerate G 2 ∧ 73 ≤ sumColorCost G ∧
        (2+2) * Fintype.card (Fin 3 × Fin 12) < 2 * sumColorCost G := by
  let N := (![1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66] : Fin 12 → ℕ)
  let E := fun i j : Fin 12 => (N i).testBit j.val = true
  have sym : ∀ i j, E i j → E j i := by unfold E N; decide +kernel
  have irr : ∀ i, ¬ E i i := by unfold E N; decide +kernel
  let G : SimpleGraph (Fin 3 × Fin 12) := {
    Adj := fun a b => (a.1 = b.1 ∧ E a.2 b.2) ∨
      (a.1 ≠ b.1 ∧ a.2 = 11 ∧ b.2 = 11)
    symm := ⟨fun _ _ h => h.elim (fun z => Or.inl ⟨z.1.symm,sym _ _ z.2⟩)
      (fun z => Or.inr ⟨Ne.symm z.1,z.2.2,z.2.1⟩)⟩
    loopless := ⟨fun a h => h.elim (fun z => irr a.2 z.2) (fun z => z.1 rfl)⟩ }
  have deg : simple_graph_is_degenerate G 2 := by
    let r : Fin 12 → ℕ := ![3,9,5,0,1,2,10,4,6,7,8,11]
    let F := fun i => (univ : Finset (Fin 12)).filter (fun j => E i j ∧ r i ≤ r j)
    have bound : ∀ i, (F i).card ≤ 2 := by unfold F E N r; decide +kernel
    have last : ∀ j, E 11 j → ¬ r 11 ≤ r j := by unfold E N r; decide +kernel
    intro S hs
    obtain ⟨⟨i,j⟩,h,minimal⟩ := Set.exists_min_image S (fun a => r a.2) (Set.toFinite S) hs
    refine ⟨(i,j),h,?_⟩
    by_cases z : j = 11
    · subst j
      let R := (univ.erase i).image (fun c : Fin 3 => (c,(11 : Fin 12)))
      have sub : S ∩ G.neighborSet (i,11) ⊆ (R : Set (Fin 3 × Fin 12)) := by
        rintro ⟨c,b⟩ ⟨hs',adj⟩
        rcases (show G.Adj (i,11) (c,b) from adj) with ⟨_,e⟩|⟨ne,_,eb⟩
        · exact (last b e (minimal (c,b) hs')).elim
        · change b = 11 at eb
          subst b
          exact mem_image.mpr ⟨c,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,rfl⟩
      have count : R.card ≤ 2 := card_image_le.trans (by simp)
      exact (Set.encard_le_encard sub).trans (by simpa using count)
    · let R := (F j).image (fun b => (i,b))
      have sub : S ∩ G.neighborSet (i,j) ⊆ (R : Set (Fin 3 × Fin 12)) := by
        rintro ⟨c,b⟩ ⟨hs',adj⟩
        rcases (show G.Adj (i,j) (c,b) from adj) with ⟨eq,e⟩|⟨_,z',_⟩
        · change i = c at eq
          subst c
          exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e,minimal (i,b) hs'⟩,rfl⟩
        · exact (z z').elim
      have count : R.card ≤ 2 := card_image_le.trans (bound j)
      exact (Set.encard_le_encard sub).trans (by simpa using count)
  let e := fun (i : Fin 3) (j : Fin 12) => (i,j)
  let X := fun i => univ.image (e i)
  let Y := fun i => (univ.erase 11).image (e i)
  let cost := fun S : Finset (Fin 3 × Fin 12) => sumColorCost.aux G S.card S le_rfl
  have blocks (i : Fin 3) : 22 ≤ cost (Y i) ∧ 24 ≤ cost (X i) :=
    slow_color_twelve_scores G (e i) (fun _ _ h => congrArg Prod.snd h)
      (fun _ _ h => Or.inl ⟨rfl,h⟩)
  let M := univ.image (fun i : Fin 3 => (i,(11 : Fin 12)))
  obtain ⟨I,u,hu,im,ne,ind,b⟩ := slow_color_aux_reply G univ M (subset_univ M)
    (Fintype.card (Fin 3 × Fin 12)) (by simp)
  obtain ⟨x,hx⟩ := ne (by unfold M; simp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp (im hx)
  have eq : I = {(i,(11 : Fin 12))} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp (im hy)
    by_cases ij : i = j
    · simp [ij]
    · have g : G.Adj (i,11) (j,11) := Or.inr ⟨ij,rfl,rfl⟩
      exact (ind hx hy g.ne g).elim
  have others : ∀ c : Fin 3, ∃ j k : Fin 3, j ≠ c ∧ k ≠ c ∧ j ≠ k := by decide
  obtain ⟨j,k,ji,ki,jk⟩ := others i
  have fst (c : Fin 3) (x : Fin 3 × Fin 12) (h : x ∈ X c) : x.1 = c := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    rfl
  have sub (c : Fin 3) (ci : c ≠ i) : X c ⊆ univ \ I := by
    intro x h
    rw [eq]
    exact mem_sdiff.mpr ⟨mem_univ _,fun g => ci ((fst c x h).symm.trans
      (congrArg Prod.fst (mem_singleton.mp g)))⟩
  have yi : Y i ⊆ univ \ I := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [eq]
    exact mem_sdiff.mpr ⟨mem_univ _,fun g => (mem_erase.mp hy).1
      (congrArg Prod.snd (mem_singleton.mp g))⟩
  have yc : Y i ⊆ X i := image_subset_image (erase_subset _ _)
  have dj : Disjoint (X j) (X k) :=
    disjoint_left.mpr (fun x hj hk => jk ((fst j x hj).symm.trans (fst k x hk)))
  have dy : Disjoint (Y i) (X j ∪ X k) := by
    apply disjoint_left.mpr
    intro x h g
    have fi := fst i x (yc h)
    rcases mem_union.mp g with j'|k'
    · exact ji ((fst j x j').symm.trans fi)
    · exact ki ((fst k x k').symm.trans fi)
  have a : cost (X j) + cost (X k) ≤ cost (X j ∪ X k) :=
    slow_color_aux_superadditive G _ _ _ subset_union_left subset_union_right dj
      _ _ _ le_rfl le_rfl le_rfl
  have c : cost (Y i) + cost (X j ∪ X k) ≤ sumColorCost.aux G u (univ \ I) hu :=
    slow_color_aux_superadditive G _ _ _ yi (union_subset (sub j ji) (sub k ki)) dy
      _ _ _ le_rfl le_rfl hu
  have mc : M.card = 3 := by unfold M; decide
  change M.card + sumColorCost.aux G u (univ \ I) hu ≤ sumColorCost G at b
  have lo : 73 ≤ sumColorCost G := by
    have h := (blocks i).1
    have h' := (blocks j).2
    have h'' := (blocks k).2
    omega
  exact ⟨G,deg,lo,by simp; omega⟩
