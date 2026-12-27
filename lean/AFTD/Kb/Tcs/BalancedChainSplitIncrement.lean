import AFTD.Prelude

/-!
# balanced_chain_split_increment

Topic: combinatorics   Node: bb223d13a663

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Given three consecutive observations of two nested tracks of equal length spaced L apart, with balanced unions and at least one endpoint in a prescribed library at each observation, some balanced increment takes half its sites from one nested difference of members of the library.
-/

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_split_increment {α : Type} [DecidableEq α]
    (L k : ℕ) (F D : Finset (Finset α)) (Y : Finset α) (a b : ℕ → Finset α)
    (ma : Monotone a) (mb : Monotone b)
    (info : ∀ i ≤ 2, let X := a i ∪ b i;
      X ∈ F ∧ (Y ∩ X).card = k+i*L ∧ (a i).card = k+i*L ∧
      (b i).card = k+i*L ∧ Disjoint (a i) (b i) ∧ (a i ∈ D ∨ b i ∈ D)) :
    ∃ X ∈ F, (Y ∩ X).card = k ∧
      ∃ S ∈ F, ∃ T ∈ F, X ⊆ S ∧ S ⊆ T ∧ (T \ X).card ≤ 4*L ∧
        2*L ≤ (T \ S).card ∧ 2*((T \ S) ∩ Y).card = (T \ S).card ∧
        ∃ A ∈ D, ∃ B ∈ D, A ⊆ B ∧ B \ A ⊆ T \ S ∧
          (T \ S).card ≤ 2*(B \ A).card := by
  let U (i : ℕ) := a i ∪ b i
  have monoU : Monotone U := by
    intro i j e
    exact union_subset_union (ma e) (mb e)
  have cu (i : ℕ) (hi : i ≤ 2) : (U i).card = (k+i*L) + (k+i*L) := by
    obtain ⟨_,_,ca,cb,dis,_⟩ := info i hi
    exact (card_union_of_disjoint dis).trans (by rw [ca,cb])
  have side (i : ℕ) (hi : i ≤ 2) := (info i hi).2.2.2.2.2
  have pick : ∃ i j : ℕ, i < j ∧ j ≤ 2 ∧
      ((a i ∈ D ∧ a j ∈ D) ∨ (b i ∈ D ∧ b j ∈ D)) := by
    rcases side 0 (by decide) with u | u
    · rcases side 1 (by decide) with v | v
      · exact ⟨0,1,by decide,by decide,Or.inl ⟨u,v⟩⟩
      rcases side 2 (by decide) with w | w
      · exact ⟨0,2,by decide,by decide,Or.inl ⟨u,w⟩⟩
      · exact ⟨1,2,by decide,by decide,Or.inr ⟨v,w⟩⟩
    · rcases side 1 (by decide) with v | v
      · rcases side 2 (by decide) with w | w
        · exact ⟨1,2,by decide,by decide,Or.inl ⟨v,w⟩⟩
        · exact ⟨0,2,by decide,by decide,Or.inr ⟨u,w⟩⟩
      · exact ⟨0,1,by decide,by decide,Or.inr ⟨u,v⟩⟩
  obtain ⟨i,j,lt,hj,pair⟩ := pick
  have hi := lt.le.trans hj
  obtain ⟨x,cx,_⟩ := info 0 (by decide)
  obtain ⟨s,ys,ai,bi,_,_⟩ := info i hi
  obtain ⟨t,yt,aj,bj,dj,_⟩ := info j hj
  have xs : U 0 ⊆ U i := monoU (Nat.zero_le _)
  have st : U i ⊆ U j := monoU lt.le
  have step : i*L + L ≤ j*L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L lt
  have up := Nat.mul_le_mul_right L hj
  have inc : (U j \ U i).card = (k+j*L + (k+j*L)) - (k+i*L + (k+i*L)) := by
    rw [card_sdiff_of_subset st,cu j hj,cu i hi]
  refine ⟨U 0,x,by simpa [U] using cx,U i,s,U j,t,xs,st,?_,by omega,?_,?_⟩
  · rw [card_sdiff_of_subset (xs.trans st),cu j hj,cu 0 (by decide),Nat.zero_mul]
    omega
  · have eq : (U j \ U i) ∩ Y = (Y ∩ U j) \ (Y ∩ U i) := by
      ext z
      simp only [mem_inter,mem_sdiff]
      tauto
    rw [eq,card_sdiff_of_subset (inter_subset_inter (Subset.refl Y) st)]
    change (Y ∩ U i).card = k+i*L at ys
    change (Y ∩ U j).card = k+j*L at yt
    rw [ys,yt]
    omega
  rcases pair with ⟨u,v⟩ | ⟨u,v⟩
  · refine ⟨a i,u,a j,v,ma lt.le,?_,?_⟩
    · intro z hz
      obtain ⟨za,na⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inl za),?_⟩
      intro h
      change z ∈ a i ∪ b i at h
      exact (mem_union.mp h).elim na (fun zb => disjoint_left.mp dj za (mb lt.le zb))
    · rw [card_sdiff_of_subset (ma lt.le),ai,aj]
      omega
  · refine ⟨b i,u,b j,v,mb lt.le,?_,?_⟩
    · intro z hz
      obtain ⟨zb,nb⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inr zb),?_⟩
      intro h
      change z ∈ a i ∪ b i at h
      exact (mem_union.mp h).elim (fun za => disjoint_left.mp dj (ma lt.le za) zb) nb
    · rw [card_sdiff_of_subset (mb lt.le),bi,bj]
      omega
