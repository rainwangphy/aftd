import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyReserveMatrix
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementOrder
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementLines

/-!
# subsidy_reserve_local_gains

Topic: fair_division   Node: e0b6d4c9eb20

Provenance: helper lemma. OP-4525, IN-3336. Matrix lemma for monotone_goods_one_dollar_subsidy_local_gains, extending the placement argument of subsidy_reserve_matrix using reassignment on the free labels. The open question is in arXiv:2612.40813, Section 6. See experiments 90585, 90602, 90606.

Let D and S be disjoint subsets of n labels, with D nonempty. Put h=n−|D|−|S| and assume |D|·h ≤ |S|+h+1. Choose one exceptional agent z. Use arbitrary real base scores X(i,c) and extended scores Y(i,j,c) for extra j at label c. For each i other than z the base scores have spread at most one, all extended scores over j in D∪S and all destinations together have spread at most one, and every extension increases its corresponding base score by an amount between zero and one. For each j in S, each label c and every h-element set H of labels other than c, assume some real d ≤ 1 satisfies the following two tests. Use any permutation r assigning labels to agents. First, for each a in H, use the set K={c}∪(H minus a) and require z outside r(K). With c extended by j and the other labels in K at their base values, the total on K is at most d plus the total using only bases on K after some reassignment of its agents. Second, take K={c}∪H, again with z outside r(K). Given only base values, there is a reassignment on K with c extended by j that raises the total by at least d. Each test quantifies over all r meeting its exclusion, with the reassignment fixing every label outside K. Then some permutation p placing each extra j in D∪S at label p(j) has the following property. For all labels a,b, any permutation of agents to labels assigning z to a can be replaced by one assigning z to b with the sum outside z decreasing by at most one. Each p(j) has its extended scores and unoccupied labels have their base scores.
-/

set_option maxHeartbeats 2400000
open Finset SubsidyPlacement SubsidyReserve

namespace SubsidyPatch
variable {n : ℕ}

lemma localize (z : Fin n) (A B : Fin n → Fin n → ℝ) (a : Fin n)
    (K : Finset (Fin n)) (ha : a ∉ K) (δ : ℝ)
    (h : ∀ i k, k ∉ K → k ≠ a → A i k = B i k)
    (hp : ∀ r : P n, (∀ k ∈ K, r k ≠ z) →
        ∃ t : P n, (∀ k ∉ K, t k = r k) ∧
          (∑ k ∈ K, A (r k) k) ≤ (∑ k ∈ K, B (t k) k) + δ) :
    W z A a ≤ W z B a + δ := by
  classical
  have calcScore (M : Fin n → Fin n → ℝ) (p : P n) (hpa : p z = a) :
      score z M p = ∑ k, if k = a then 0 else M (p.symm k) k := by
    rw [← Equiv.sum_comp p (fun k => if k = a then 0 else M (p.symm k) k)]
    simp only [score,← hpa,p.symm_apply_apply,p.injective.eq_iff]
  obtain ⟨p,hpa,hm⟩ := attains z A a
  obtain ⟨t,ht,hle⟩ := hp p.symm (by
    intro k hk e
    apply ha
    rwa [← hpa,← e,p.apply_symm_apply])
  have hta : t.symm z = a := t.symm_apply_eq.mpr (by rw [ht a ha,← hpa,p.symm_apply_apply])
  refine le_trans ?_ (add_le_add_left (upper z B a _ hta) _)
  rw [← hm,calcScore A p hpa,calcScore B _ hta,Equiv.symm_symm]
  have splitSum (M : Fin n → Fin n → ℝ) (r : P n) :
      (∑ k, if k = a then 0 else M (r k) k) =
      (∑ k ∈ K, M (r k) k) + ∑ k ∈ Kᶜ, if k = a then 0 else M (r k) k := by
    rw [← sum_add_sum_compl K (fun k => if k = a then 0 else M (r k) k)]
    congr 1
    exact sum_congr rfl fun k hk => if_neg (by rintro rfl; exact ha hk)
  rw [splitSum,splitSum,add_right_comm _ _ δ]
  refine add_le_add hle (le_of_eq (sum_congr rfl ?_))
  intro k hk
  rw [ht k (mem_compl.mp hk)]
  split
  · rfl
  · rename_i ne
    exact h _ k (mem_compl.mp hk) ne

end SubsidyPatch

theorem subsidy_reserve_local_gains {n : ℕ} (z : Fin n) (D S : Finset (Fin n))
    (hD : D.Nonempty) (hDS : Disjoint D S)
    (hd : D.card * (Dᶜ.card - S.card) ≤ Dᶜ.card + 1)
    (X : Fin n → Fin n → ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (hx : ∀ i, i ≠ z → ∀ a b, X i a ≤ X i b + 1)
    (hy : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, ∀ a b, Y i j a ≤ Y i k b + 1)
    (hg : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ a, X i a ≤ Y i j a ∧ Y i j a ≤ X i a + 1)
    (hs : ∀ j ∈ S, ∀ (c : Fin n) (H : Finset (Fin n)), c ∉ H →
      H.card = (D ∪ S)ᶜ.card →
      ∃ d : ℝ, d ≤ 1 ∧
        (∀ a ∈ H, ∀ r : Equiv.Perm (Fin n), (∀ k ∈ insert c (H.erase a), r k ≠ z) →
          ∃ t : Equiv.Perm (Fin n), (∀ k ∉ insert c (H.erase a), t k = r k) ∧
            Y (r c) j c + (∑ k ∈ H.erase a, X (r k) k) ≤
              X (t c) c + (∑ k ∈ H.erase a, X (t k) k) + d) ∧
        (∀ r : Equiv.Perm (Fin n), (∀ k ∈ insert c H, r k ≠ z) →
          ∃ t : Equiv.Perm (Fin n), (∀ k ∉ insert c H, t k = r k) ∧
            X (r c) c + (∑ k ∈ H, X (r k) k) ≤
              Y (t c) j c + (∑ k ∈ H, X (t k) k) - d)) :
    ∃ p : Equiv.Perm (Fin n),
      let w := fun i a => if p.symm a ∈ D ∪ S then Y i (p.symm a) a else X i a
      ∀ (a b : Fin n) (π : Equiv.Perm (Fin n)), π z = a →
        ∃ ρ : Equiv.Perm (Fin n), ρ z = b ∧
          (∑ i, if i = z then 0 else w i (π i)) ≤
          (∑ i, if i = z then 0 else w i (ρ i)) + 1 := by
  classical
  let F := fun (u : P n) => W z (table D X Y u)
  obtain ⟨p,hp⟩ := subsidy_placement_order D S hD hDS hd F
    (fun u v h => congrArg (W z) (agree D X Y u v h))
    (donor z D X Y (fun i hi j hj a => (hg i hi j (mem_union_left _ hj) a).2))
  let V (R : Finset (Fin n)) := table (D ∪ R) X Y p
  let H := (D ∪ S)ᶜ.image p
  have hmem (a : Fin n) : a ∈ H ↔ p.symm a ∉ D ∪ S := by
    simp [H,← Equiv.eq_symm_apply]
  have hsize : H.card = (D ∪ S)ᶜ.card := card_image_of_injective _ p.injective
  have good (a b : Fin n) (ha : a ∈ H) (hb : b ∉ H)
      (R : Finset (Fin n)) (hR : R ⊆ S) :
      W z (V R) a ≤ W z (V R) b + if p.symm b ∈ D ∪ R then 1 else 0 := by
    induction R using Finset.induction_on with
    | empty =>
      have hm := hp _ ((hmem a).mp ha) _ (not_not.mp (mt (hmem b).mpr hb))
      simpa only [F,V,union_empty,p.apply_symm_apply] using hm
    | @insert j R hj ih =>
      have hjS := hR (mem_insert_self j R)
      have sub : R ⊆ S := (subset_insert j R).trans hR
      specialize ih sub
      let c := p j
      have nD : j ∉ D := fun h => disjoint_left.mp hDS h hjS
      have hpc : p.symm c = j := p.symm_apply_apply _
      have hc : c ∉ H := fun h => (hmem c).mp h (hpc.symm ▸ mem_union_right D hjS)
      have hca : c ≠ a := by rintro rfl; exact hc ha
      obtain ⟨d,hd1,hlo,hhi⟩ := hs j hjS c H hc hsize
      have same (i k : Fin n) (hne : k ≠ c) : V (insert j R) i k = V R i k := by
        have nk : p.symm k ≠ j := by
          intro h
          exact hne ((p.apply_symm_apply k).symm.trans (congrArg p h))
        simp [V,table,nk]
      have free (i k : Fin n) (hk : k ∈ H) : V R i k = X i k := by
        have nh : p.symm k ∉ D ∪ R := fun h =>
          (hmem k).mp hk (union_subset_union (Subset.refl _) sub h)
        simp [V,table,nh]
      have free' (i k : Fin n) (hk : k ∈ H) : V (insert j R) i k = X i k :=
        (same i k (by rintro rfl; exact hc hk)).trans (free i k hk)
      have old (i : Fin n) : V R i c = X i c := by simp [V,table,hpc,nD,hj]
      have new (i : Fin n) : V (insert j R) i c = Y i j c := by simp [V,table,hpc]
      have qs (K : Finset (Fin n)) (hK : K ⊆ H) (r : P n) :
          (∑ k ∈ insert c K, V R (r k) k) = X (r c) c + ∑ k ∈ K, X (r k) k := by
        rw [sum_insert (fun h => hc (hK h)),old]
        exact congrArg (_ + ·) (sum_congr rfl fun k hk => free _ k (hK hk))
      have qt (K : Finset (Fin n)) (hK : K ⊆ H) (r : P n) :
          (∑ k ∈ insert c K, V (insert j R) (r k) k) =
            Y (r c) j c + ∑ k ∈ K, X (r k) k := by
        rw [sum_insert (fun h => hc (hK h)),new]
        exact congrArg (_ + ·) (sum_congr rfl fun k hk => free' _ k (hK hk))
      have upperA : W z (V (insert j R)) a ≤ W z (V R) a + d := by
        refine SubsidyPatch.localize z _ _ a (insert c (H.erase a))
          (by simp [Ne.symm hca]) d
          (fun i k hk _ => same i k (fun e => hk (mem_insert.mpr (.inl e)))) ?_
        intro r hr
        obtain ⟨t,ht,le⟩ := hlo a ha r hr
        refine ⟨t,ht,?_⟩
        rw [qt _ (erase_subset _ _), qs _ (erase_subset _ _)]
        exact le
      by_cases eq : b = c
      · subst b
        have eb : W z (V R) c ≤ W z (V (insert j R)) c + 0 := by
          refine SubsidyPatch.localize z _ _ c ∅ (notMem_empty _) 0
            (fun i k _ h => (same i k h).symm) ?_
          exact fun r _ => ⟨r,fun _ _ => rfl,by simp⟩
        simp only [hpc,mem_union,mem_insert,hj,nD,or_self,or_true,true_or,if_true,if_false] at ih ⊢
        linarith only [ih,eb,hd1,upperA]
      · have lowerB : W z (V R) b ≤ W z (V (insert j R)) b + (-d) := by
          refine SubsidyPatch.localize z _ _ b (insert c H) (by simp [eq,hb]) (-d)
            (fun i k hk _ => (same i k (fun e => hk (mem_insert.mpr (.inl e)))).symm) ?_
          intro r hr
          obtain ⟨t,ht,le⟩ := hhi r hr
          refine ⟨t,ht,?_⟩
          rw [qs _ (Subset.refl H), qt _ (Subset.refl H)]
          exact le
        have nj : p.symm b ≠ j := fun h => eq (p.symm_apply_eq.mp h)
        simp only [mem_union,mem_insert,nj,false_or] at ih ⊢
        linarith only [ih,upperA,lowerB]
  refine ⟨p,?_⟩
  dsimp only
  intro a b π hπ
  obtain ⟨ρ,hρ,hr⟩ := attains z (V S) b
  refine ⟨ρ,hρ,(upper z (V S) a π hπ).trans ?_⟩
  change W z (V S) a ≤ score z (V S) ρ + 1
  rw [hr]
  by_cases hb : p.symm b ∈ D ∪ S
  · by_cases ha : p.symm a ∈ D ∪ S
    · apply changeOmission
      intro i hi
      simpa only [V,table,if_pos ha,if_pos hb] using hy i hi _ hb _ ha b a
    simpa only [if_pos hb] using good a b ((hmem a).mpr ha)
      (fun h => (hmem b).mp h hb) S (Subset.refl _)
  · apply changeOmission
    intro i hi
    simp only [V,table,if_neg hb]
    split
    · rename_i ha
      exact (hx i hi b a).trans (add_le_add_left (hg i hi _ ha a).1 1)
    · exact hx i hi b a
