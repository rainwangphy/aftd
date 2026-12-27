import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcPartition
import AFTD.Kb.Tcs.BalancedChainSparseSample
import AFTD.Kb.Tcs.BalancedChainVcSampleLength
import AFTD.Kb.Tcs.BalancedChainVcChunks
import AFTD.Kb.Tcs.BalancedChainVcCrossing
import AFTD.Kb.Tcs.BalancedChainVcChoose

/-!
# balanced_chain_vc_representatives

Topic: combinatorics   Node: 2a6abda465cf

Provenance: helper lemma. OP-4444, bounded VC dimension route toward balanced_chain_quadratic. See the campaign blueprint and the interval construction in Theorem 12 of https://doi.org/10.4230/LIPIcs.CCC.2026.22.

For fixed r,b,h a family of VC dimension at most r on sufficiently many labels has b disjoint equally sized blocks of linear size, each with a representative. For each family member, at most r blocks have more than a 1/h fraction of labels disagreeing in membership with the representative. The constraint at h zero is vacuous.
-/

theorem balanced_chain_vc_representatives (r b h : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n ≥ c, ∀ F : Finset (Finset (Fin n)), F.vcDim ≤ r →
    ∃ t : ℕ, 0 < t ∧ n ≤ c*t ∧ ∃ B : ℕ → Finset (Fin n), ∃ f : ℕ → Fin n,
      (∀ i < b, (B i).card = t ∧ f i ∈ B i) ∧
      (∀ i < b, ∀ j < b, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ S ∈ F, ∃ bad : Finset ℕ, bad.card ≤ r ∧ ∀ i < b, i ∉ bad →
        h*((B i).filter (fun x => ¬ (x ∈ S ↔ f i ∈ S))).card ≤ t := by
  classical
  obtain ⟨l,_,hl⟩ := balanced_chain_vc_sample_length r (2*(b+1)^(r+1) * h^(r+1) * 2)
  obtain ⟨M,hm,hp⟩ := balanced_chain_vc_partition r (8*l)
  let T := M + 4*(b+1)^2
  have mt : M ≤ T := Nat.le_add_right _ _
  have tp := lt_of_lt_of_le hm mt
  refine ⟨4*T,by omega,?_⟩
  intro n hn F hr
  obtain ⟨P,pc,pu,pd,pmin⟩ := hp n F hr
  obtain ⟨m,t,tm,ht,size,num,B,hi,sub⟩ := balanced_chain_vc_chunks P pc pu pd mt tp hn
  have mp : 4*(b+1)^2 ≤ m := (Nat.le_add_left _ M).trans tm
  obtain ⟨x,hx,hbad⟩ := balanced_chain_vc_choose h b ht mp hl F hr B
    (fun S hs => balanced_chain_vc_crossing B hi num P sub S (pmin S hs))
  let C := fun i : Fin b => Finset.univ.image (B (x i).1)
  let g := fun i : Fin b => B (x i).1 (x i).2
  let a : Fin n := ⟨0,by omega⟩
  let D := fun i : ℕ => if z : i < b then C ⟨i,z⟩ else ∅
  let f := fun i : ℕ => if z : i < b then g ⟨i,z⟩ else a
  refine ⟨t,ht,size,D,f,?_,?_,?_⟩
  · intro i ib
    simp only [D,f,dif_pos ib,C,g]
    constructor
    · rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
      intro j k eq
      have e : ((x ⟨i,ib⟩).1,j) = ((x ⟨i,ib⟩).1,k) := hi eq
      exact (Prod.mk.inj e).2
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro i ib j jb ne
    simp only [D,dif_pos ib,dif_pos jb,C]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp hz'
    have e : ((x ⟨i,ib⟩).1,p) = ((x ⟨j,jb⟩).1,q) := hi eq.symm
    exact ne (congrArg Fin.val (hx (Prod.mk.inj e).1))
  · intro S hs
    let V := Finset.univ.filter (fun i => t < h*(Finset.univ.filter (fun j =>
      ¬ (B (x i).1 (x i).2 ∈ S ↔ B (x i).1 j ∈ S))).card)
    refine ⟨V.image Fin.val,Finset.card_image_le.trans (hbad S hs),?_⟩
    intro i ib ni
    let u : Fin b := ⟨i,ib⟩
    have no : u ∉ V := fun h => ni (Finset.mem_image.mpr ⟨u,h,rfl⟩)
    have upper : h*(Finset.univ.filter (fun j =>
        ¬ (g u ∈ S ↔ B (x u).1 j ∈ S))).card ≤ t :=
      le_of_not_gt fun h => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [D,f,dif_pos ib]
    apply le_trans _ upper
    apply Nat.mul_le_mul_left
    apply le_trans _ (Finset.card_image_le (f := B (x u).1))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,fun h => ne h.symm⟩,rfl⟩
