import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels

/-!
# cyclic_sparse_progress_block_selection

Topic: graphs   Node: 79f50d81a6aa

Provenance: helper lemma. Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

For a direction class with ordered progress, at most L labels at every source and target, and fewer than nL labels, every unfinished source starts a consecutive block of unfinished labels that can all advance while preserving the capacity bound.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace SparseCycleBlock
variable {n k : ℕ} [NeZero n]

theorem successor_live (M L : ℕ) (hn : 2 ≤ n) (A : Finset (Fin k))
    (x y : Fin k → Fin n) (r : Fin k→ℕ) (age : ∀ i∈A, r i≤M)
    (ord : ∀ i∈A, ∀ j∈A, x i≠x j → r j ≤ r i+(x j-x i).val)
    (goal : ∀ i∈A, y i=x i+((M-r i:ℕ):Fin n)) (cap : ∀ v, pop A y v≤L)
    (u : Fin n) (live : ∃ i∈A, x i=u ∧ r i<M)
    (full : pop A x (u+1)=L) (hL : 0<L) : ∃ j∈A, x j=u+1 ∧ r j<M := by
  classical
  obtain ⟨i,ia,xi,ri⟩ := live
  let J := A.filter fun j => x j=u+1
  have size : J.card=L := full
  have une : u≠u+1 := by
    intro eq
    have one : (1:Fin n)=0 := by linear_combination -eq
    have := congrArg Fin.val one; rw [TokenCycleFIFO.oneVal hn,Fin.val_zero] at this; omega
  have ij : i∉J := fun h => une (xi.symm.trans (mem_filter.mp h).2)
  by_contra! dead
  have done_ (j) (hj : j∈J) : r j=M := by
    obtain ⟨ja,site⟩ := mem_filter.mp hj
    have := dead j ja site
    have := age j ja; omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<J.card by omega)
  obtain ⟨ja,site⟩ := mem_filter.mp hj
  have o := ord i ia j ja (by simpa [xi,site] using une)
  rw [xi,site,add_sub_cancel_left,TokenCycleFIFO.oneVal hn,done_ j hj] at o
  have yi : y i=u+1 := by rw [goal i ia,xi,show M-r i=1 by omega,Nat.cast_one]
  have sub : insert i J ⊆ A.filter fun j => y j=u+1 := by
    intro q hq
    rcases mem_insert.mp hq with rfl|qJ
    · exact mem_filter.mpr ⟨ia,yi⟩
    · obtain ⟨qa,site⟩ := mem_filter.mp qJ
      exact mem_filter.mpr ⟨qa,by simp [goal q qa,done_ q qJ,site]⟩
  have low := card_le_card sub
  rw [card_insert_of_notMem ij,size] at low
  have high := cap (u+1)
  change (A.filter fun j => y j=u+1).card ≤ L at high
  omega

theorem step_arc (u v : Fin n) (b : ℕ) (hb : 0<b) (bn : b≤n)
    (off : ¬(v-u).val<b) (prev : ((v-1)-u).val<b) : v=u+(b:Fin n) := by
  have ne : v≠u := by intro q; subst v; simp [hb] at off
  have eq : (v-1)-u=v-(u+1) := by abel
  rw [eq] at prev
  have := TokenCycleFIFO.minusVal ne
  have coord : (v-u).val=b := by omega
  have z := congrArg (fun t : ℕ => (t:Fin n)) coord
  simpa using (show v-u=(b:Fin n) from by simpa using z) |> (fun q => (sub_eq_iff_eq_add.mp q).trans (add_comm _ _))

end SparseCycleBlock
open SparseCycleBlock

theorem cyclic_sparse_progress_block_selection {n k : ℕ} [NeZero n] (M L : ℕ)
    (hn : 2 ≤ n) (hL : 0<L) (A : Finset (Fin k)) (x y : Fin k→Fin n)
    (r : Fin k→ℕ) (age : ∀ i∈A, r i≤M)
    (ord : ∀ i∈A, ∀ j∈A, x i≠x j → r j ≤ r i+(x j-x i).val)
    (goal : ∀ i∈A, y i=x i+((M-r i:ℕ):Fin n))
    (capX : ∀ v, TokenCycleBalanced.pop A x v≤L)
    (capY : ∀ v, TokenCycleBalanced.pop A y v≤L)
    (gap : A.card<n*L) (u : Fin n) (live : ∃ i∈A, x i=u ∧ r i<M) :
    ∃ (b : ℕ) (F : Finset (Fin k)), 0<b ∧ b≤n ∧ F⊆A ∧ F.card=b ∧
      (∀ v, TokenCycleBalanced.pop F x v=if (v-u).val<b then 1 else 0) ∧
      (∀ i∈F, r i<M) ∧
      (∀ i∈F, ∀ j∈A, j∉F → x j=x i → r i≤r j) ∧
      (∀ v, TokenCycleBalanced.pop A (TokenCycleBalanced.mv F (·+1) x) v≤L) := by
  classical
  have missing : ∃ v, pop A x v<L := by
    by_contra! allFull
    have z := sum_le_sum (fun v (_ : v∈(univ : Finset (Fin n))) => allFull v)
    simp only [TokenCycleLayers.sumPop,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
    exact (not_le_of_gt gap) (by simpa using z)
  obtain ⟨v,low⟩ := missing
  let hit (b : ℕ) : Prop := 0<b ∧ pop A x (u+(b:Fin n))<L
  have found : ∃ b, hit b ∧ b≤n := by
    by_cases eq : v=u
    · refine ⟨n,⟨NeZero.pos _,?_⟩,le_rfl⟩; simpa [eq] using low
    · refine ⟨(v-u).val,⟨?_,by simpa using low⟩,(v-u).isLt.le⟩
      exact Nat.pos_of_ne_zero (fun h => eq (sub_eq_zero.mp (Fin.ext h)))
  let b := Nat.find found
  have smallest := Nat.find_spec found
  change hit b ∧ b≤n at smallest
  obtain ⟨⟨bpos,space⟩,bn⟩ := smallest
  have filled (j : ℕ) (hj : 0<j) (jb : j<b) : pop A x (u+(j:Fin n))=L := by
    have no := Nat.find_min found jb
    have yes := capX (u+(j:Fin n))
    exact le_antisymm yes (by by_contra! less; exact no ⟨⟨hj,less⟩,by omega⟩)
  have running (j : ℕ) (hj : j<b) : ∃ i∈A, x i=u+(j:Fin n) ∧ r i<M := by
    induction j with
    | zero => simpa using live
    | succ j ih =>
      have ih' := ih (by omega)
      have full := filled (j+1) (by omega) hj
      rw [Nat.cast_succ,←add_assoc] at full ⊢
      exact successor_live M L hn A x y r age ord goal capY _ ih' full hL
  let a (v : Fin n) := if (v-u).val<b then 1 else 0
  have liveAt (v : Fin n) (h : (v-u).val<b) : ∃ i∈A, x i=v ∧ r i<M := by
    simpa using running (v-u).val h
  have room (v : Fin n) : a v≤pop A x v := by
    dsimp [a]; split
    · rename_i h
      obtain ⟨i,ia,iv,_⟩ := liveAt v h
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨ia,iv⟩⟩
    · omega
  obtain ⟨F,sub,count,firstPick⟩ := select A x r a room
  have one (i) (fi : i∈F) : pop F x (x i)=1 := by
    have z : 0<pop F x (x i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨fi,rfl⟩⟩
    rw [count] at z ⊢; dsimp [a] at z ⊢; split_ifs at z ⊢ <;> omega
  have pickLive (i) (fi : i∈F) : r i<M := by
    have eq := one i fi
    have hi : (x i-u).val<b := by by_contra! no; simpa [count,a,not_lt.mpr no] using eq
    obtain ⟨j,ja,jx,jr⟩ := liveAt (x i) hi
    by_cases jf : j∈F
    · have same : i=j := card_le_one.mp eq.le _ (mem_filter.mpr ⟨fi,rfl⟩) _ (mem_filter.mpr ⟨jf,jx⟩)
      simpa [same] using jr
    · exact lt_of_le_of_lt (firstPick i fi j ja jf jx) jr
  have sz : F.card=b := by
    rw [←TokenCycleLayers.sumPop F x]
    simp only [count,a,sum_boole]
    let f (j : ℕ) : Fin n := u+(j:Fin n)
    have bij : (range b).image f=univ.filter (fun v : Fin n => (v-u).val<b) := by
      ext v
      constructor
      · intro hv; obtain ⟨j,jb,rfl⟩ := mem_image.mp hv; have jlt := mem_range.mp jb
        simpa [f,Fin.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le jlt bn)] using jlt
      · intro hv
        exact mem_image.mpr ⟨(v-u).val,mem_range.mpr (mem_filter.mp hv).2,by simp [f]⟩
    rw [←bij,card_image_of_injOn]
    · exact card_range _
    · intro i hi j hj eq
      have vi := lt_of_lt_of_le (mem_range.mp hi) bn
      have vj := lt_of_lt_of_le (mem_range.mp hj) bn
      have e : (i:Fin n)=(j:Fin n) := add_left_cancel eq
      have z := congrArg Fin.val e
      simpa [Fin.val_natCast,Nat.mod_eq_of_lt vi,Nat.mod_eq_of_lt vj] using z
  refine ⟨b,F,bpos,bn,sub,sz,count,pickLive,firstPick,?_⟩
  intro v
  have shifted_ := shifted A F sub (·+1) (·-1) (fun _ _ => eq_sub_iff_add_eq.symm) x v
  rw [count,count] at shifted_
  have init := capX v
  dsimp only [a] at shifted_
  split_ifs at shifted_ with inc prev prev <;> try omega
  have e := step_arc u v b bpos bn inc prev
  rw [←e] at space
  omega
