import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainJointMass

/-!
# balanced_chain_block_mass

Topic: combinatorics   Node: 81a6c8cb1de5

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Part of the construction of the probability measure in balanced_chain_eight_rank_law.

Partition n sites into h blocks of positive even sizes 2m_j. Consider finitely many product measures with site probabilities in [1/4,3/4]. For every two distinct indices suppose there are a block j and a number a with 4m_j a≥1 such that the probabilities differ by at most 32a everywhere and, in one direction, by at least a on the block except at most m_j/100000 sites. The sum over the measures of the probabilities of any event requiring exactly m_j selected sites in each block is at most 2048^h.
-/

open Finset in
set_option maxHeartbeats 2300000 in
theorem balanced_chain_block_mass {n h : ℕ} {α : Type} [DecidableEq α] (E : Finset α)
    (B : Fin h → Finset (Fin n)) (m : Fin h → ℕ)
    (dis : (↑(univ : Finset (Fin h)) : Set _).PairwiseDisjoint B) (cov : univ.biUnion B = univ)
    (sz : ∀ j, (B j).card = 2*m j) (hp : ∀ j, 0 < m j)
    (T : Finset (Finset (Fin n))) (target : ∀ Z ∈ T, ∀ j, (B j ∩ Z).card = m j)
    (p : α → Fin n → ℝ) (bounds : ∀ x ∈ E, ∀ i, 1/4 ≤ p x i ∧ p x i ≤ 3/4)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      ∃ (j : Fin h) (a : ℝ), 1 ≤ (4 : ℝ)*m j*a ∧
        (∀ i, |p x i - p y i| ≤ 32*a) ∧
        (100000 * ((B j).filter (fun i => p y i - p x i < a)).card ≤ m j ∨
         100000 * ((B j).filter (fun i => p x i - p y i < a)).card ≤ m j)) :
    (∑ x ∈ E, ∑ Z ∈ T, ∏ i, if i ∈ Z then p x i else 1-p x i) ≤ (2048 : ℝ)^h := by
  classical
  let e (j : Fin h) : Fin (2*m j) ≃ ↥(B j) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(B j) = 2*m j by
      rw [Fintype.card_coe,sz])).symm
  let f (j) (i : Fin (2*m j)) := (e j i).val
  have inj (j) : Function.Injective (f j) :=
    fun _ _ he => (e j).injective (Subtype.ext he)
  have sur (j) (i) (hi : i ∈ B j) : ∃ a, f j a = i :=
    ⟨(e j).symm ⟨i,hi⟩,by simp [f]⟩
  have ct (j) (P : Fin n → Prop) [DecidablePred P] :
      (univ.filter (fun i => P (f j i))).card = ((B j).filter P).card := by
    refine card_bij (fun i _ => f j i) ?_ (fun _ _ _ _ h => inj j h) ?_
    · intro i hi
      exact mem_filter.mpr ⟨(e j i).property,(mem_filter.mp hi).2⟩
    intro i hi
    obtain ⟨a,ea⟩ := sur _ i (mem_filter.mp hi).1
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ea.symm ▸ (mem_filter.mp hi).2⟩,ea⟩
  let q (x : α) (j) (i : Fin (2*m j)) := p x (f j i)
  have cap := balanced_chain_joint_mass E m hp q (fun x hx _ _ => bounds x hx _) (by
    intro x hx y hy ne
    obtain ⟨j,a,ha,bd,cut⟩ := sep x hx y hy ne
    refine ⟨j,a,ha,fun i => bd _,?_⟩
    dsimp only [q]
    rw [ct j (fun i => p y i - p x i < a),ct j (fun i => p x i - p y i < a)]
    exact cut)
  rw [Fintype.card_fin] at cap
  refine le_trans (sum_le_sum ?_) cap
  intro x hx
  let V (j) := univ.filter (fun S : Finset (Fin (2*m j)) => S.card = m j)
  let g (j) (S : Finset (Fin (2*m j))) := ∏ i, if i ∈ S then q x j i else 1-q x j i
  let R (Z : Finset (Fin n)) (j) := univ.filter (fun i => f j i ∈ Z)
  have ri : Function.Injective R := by
    intro X Y he
    ext i
    obtain ⟨j,_,hi⟩ := mem_biUnion.mp (cov.symm ▸ mem_univ i : i ∈ univ.biUnion B)
    obtain ⟨a,rfl⟩ := sur _ i hi
    have eq : a ∈ R X j ↔ a ∈ R Y j := by rw [he]
    simpa only [R,mem_filter,mem_univ,true_and] using eq
  have sub : T.image R ⊆ Fintype.piFinset V := by
    intro U hu
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hu
    refine Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr ⟨mem_univ _,?_⟩)
    dsimp only [R]
    rw [ct j (fun i => i ∈ Z)]
    have eq : (B j).filter (fun i => i ∈ Z) = B j ∩ Z := by ext; simp
    rw [eq,target _ hz]
  rw [prod_univ_sum V g]
  calc
    _ = ∑ U ∈ T.image R, ∏ j, g j (U j) := by
      rw [sum_image ri.injOn]
      refine sum_congr rfl ?_
      intro Z _
      let w (i) := if i ∈ Z then p x i else 1-p x i
      calc
        _ = ∏ i ∈ univ.biUnion B, w i := by rw [cov]
        _ = ∏ j, ∏ i ∈ B j, w i := prod_biUnion dis
        _ = _ := by
          refine prod_congr rfl ?_
          intro j _
          rw [← prod_coe_sort]
          symm
          apply Fintype.prod_equiv (e j)
          intro i
          simp only [R,q,mem_filter,mem_univ,true_and,w,f]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro U _ _
      apply prod_nonneg
      intro j _
      apply prod_nonneg
      intro i _
      have := bounds x hx (f j i)
      dsimp only [q]
      split <;> linarith
