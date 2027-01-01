import AFTD.Prelude
import AFTD.Kb.Tcs.UlamInsertionCardBound
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_outsider_cost

Topic: combinatorics   Node: 54730af2ca60

Provenance: original. Related work: IN-3880, OP-4544, from the t = 3 campaign. Related work arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Reuses the chain estimate from ulam_insertion_card_bound. See state/campaigns/ulam_three_anticode/orbits.md for the extremal example at t = 3.

For any n, let Q be a set of d labels out of n and put t = n − d. Fix two permutations a and z of the n labels. Write C for the cylinder of all permutations whose relative order outside Q is that of a. If z is outside C, then at least (t − 1)^d distinct permutations p in C have longest common subsequence with z of length strictly less than t.
-/

namespace UHole
open UBound Finset
variable {n : ℕ} {S T : Pool n} {a b z : Word n} {x : Fin n}

def Opp (a z : Word n) (S T : Pool n) :=
  ∃ c : Fin n → Fin n, (∀ y ∈ S, c y ∈ T) ∧
    ∀ y ∈ S, ∀ v ∈ S, c y = c v → (pos a y < pos a v ↔ pos z v < pos z y)

noncomputable def pre (a : Word n) (S : Pool n) (x : Fin n) :=
  S.filter fun y => pos a y < pos a x

lemma new_order {c : Fin n → Fin n} (cov : ∀ y ∈ S, c y ∈ T)
    (ord : ∀ y ∈ S, ∀ v ∈ S, c y = c v → (pos a y < pos a v ↔ pos z v < pos z y))
    (nx : x ∉ S) (ab : Same a b S) (t : Fin n) (ht : t ∈ T)
    (num : ((pre b S x).filter fun y => c y = t).card =
           ((S.filter fun y => pos z x < pos z y).filter fun y => c y = t).card) :
    Opp b z (insert x S) T := by
  classical
  let R := (pre b S x).filter fun y => c y = t
  let V := (S.filter fun y => pos z x < pos z y).filter fun y => c y = t
  have e : R = V := by
    refine eq_of_subset_of_card_le ?_ (le_of_eq num.symm)
    intro y hy
    obtain ⟨⟨ys,yp⟩,yc⟩ : (y ∈ S ∧ pos b y < pos b x) ∧ c y = t := by
      simpa only [R,pre,mem_filter] using hy
    by_contra out
    have zy : ¬pos z x < pos z y := fun r => out (mem_filter.mpr ⟨mem_filter.mpr ⟨ys,r⟩,yc⟩)
    have sub : V ⊆ R := by
      intro v hv
      obtain ⟨⟨vs,vp⟩,vc⟩ : (v ∈ S ∧ pos z x < pos z v) ∧ c v = t := by
        simpa only [V,mem_filter] using hv
      have vy := (ord v vs y ys (vc.trans yc.symm)).mpr ((not_lt.mp zy).trans_lt vp)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨vs,((ab v vs y ys).mp vy).trans yp⟩,vc⟩
    exact out ((eq_of_subset_of_card_le sub (le_of_eq num)).symm ▸ hy)
  have test (y : Fin n) (ys : y ∈ S) (yc : c y = t) :
      pos b y < pos b x ↔ pos z x < pos z y := by
    have k : y ∈ R ↔ y ∈ V := by rw [e]
    simpa only [R,V,pre,mem_filter,ys,yc,true_and,and_true] using k
  refine ⟨fun y => if y = x then t else c y,?_,?_⟩
  · intro y hy
    dsimp only
    split
    · exact ht
    · rename_i ny
      exact cov y ((mem_insert.mp hy).resolve_left ny)
  intro y hy v hv
  by_cases yx : y = x
  · subst y
    by_cases vx : v = x
    · simp [vx]
    have vs := (mem_insert.mp hv).resolve_left vx
    simp only [if_neg vx]
    intro w
    have h := test v vs w.symm
    have nz := UPoint.npos z nx vs
    have nb := UPoint.npos b nx vs
    omega
  have ys := (mem_insert.mp hy).resolve_left yx
  by_cases vx : v = x
  · subst v
    simp only [if_neg yx]
    exact test y ys
  have vs := (mem_insert.mp hv).resolve_left vx
  simp only [if_neg vx,if_neg yx]
  exact fun w => (ab y ys v vs).symm.trans (ord y ys v vs w)

lemma slots (h : Opp a z S T) (nt : T.card ≤ S.card) (nx : x ∉ S) :
    ∃ H : Fam n, T.card ≤ H.card ∧
      (∀ b ∈ H, Same a b S ∧ Opp b z (insert x S) T) ∧
      ∀ b ∈ H, ∀ b' ∈ H, Same b b' (insert x S) → b = b' := by
  classical
  obtain ⟨c,cov,ord⟩ := h
  have lift (r : ℕ) : ∃ b : Word n, Same a b S ∧
      (r ≤ S.card → (pre b S x).card = r) := by
    obtain ⟨b,ab,gap,_⟩ := UPacket.arrange a a S (fun _ => min r S.card)
      (fun _ _ => min_le_right _ _)
    exact ⟨b,ab,fun h => (gap _ nx).trans (min_eq_left h)⟩
  choose w same occ using lift
  let R := range (S.card+1)
  let D := R.filter fun r => ¬ Opp (w r) z (insert x S) T
  let P (r : ℕ) := pre (w r) S x
  have sub (r) (hr : r ∈ D) : r ∈ R := (mem_filter.mp hr).1
  have count (r) (hr : r ∈ R) : (P r).card = r :=
    occ r (Nat.le_of_lt_succ (mem_range.mp hr))
  have cap : D.card + T.card ≤ S.card + 1 := by
    by_cases empty : D = ∅
    · rw [empty,card_empty]; omega
    let A := D.image P
    have ac : A.card = D.card := card_image_of_injOn (by
      intro i hi j hj eq
      exact (count i (sub i hi)).symm.trans ((congrArg Finset.card eq).trans (count j (sub j hj))))
    have chain (U) (hu : U ∈ A) (V) (hv : V ∈ A) : U ⊆ V ∨ V ⊆ U := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      by_cases h : P i ⊆ P j
      · exact Or.inl h
      obtain ⟨y,yi,yj⟩ := not_subset.mp h
      obtain ⟨ys,yp⟩ := mem_filter.mp yi
      have yq : pos (w j) x ≤ pos (w j) y :=
        not_lt.mp (fun e => yj (mem_filter.mpr ⟨ys,e⟩))
      refine Or.inr (fun v hv => ?_)
      obtain ⟨vs,vp⟩ := mem_filter.mp hv
      have vj := (same j v vs y ys).mpr (vp.trans_le yq)
      exact mem_filter.mpr ⟨vs,((same i v vs y ys).mp vj).trans yp⟩
    have bound := chain_card T A c (by
      intro U hu y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact cov y (mem_filter.mp hy).1) chain ((nonempty_iff_ne_empty.mpr empty).image _)
    let C (t : Fin n) := S.filter fun y => c y = t
    have bench (t) (ht : t ∈ T) :
        (A.image (fun U => (U.filter fun y => c y = t).card)).card ≤ (C t).card := by
      let v := ((S.filter fun y => pos z x < pos z y).filter fun y => c y = t).card
      have vm : v ∈ range ((C t).card+1) := by
        apply mem_range.mpr
        exact Nat.lt_succ_of_le (card_le_card (filter_subset_filter _ (filter_subset _ _)))
      have ss : A.image (fun U => (U.filter fun y => c y = t).card) ⊆
          (range ((C t).card+1)).erase v := by
        intro r hr
        obtain ⟨U,hu,rfl⟩ := mem_image.mp hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        refine mem_erase.mpr ⟨fun e => (mem_filter.mp hi).2 (new_order cov ord nx (same i) t ht e),?_⟩
        exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset_filter _ (filter_subset _ _))))
      simpa only [card_erase_of_mem vm,card_range,Nat.add_sub_cancel] using card_le_card ss
    have total : ∑ t ∈ T, (C t).card = S.card :=
      (sum_card_fiberwise_eq_card_filter S T c).trans (congrArg card (filter_true_of_mem cov))
    have m := (sum_le_sum bench).trans_eq total
    rw [ac] at bound
    exact (bound.trans (Nat.add_le_add_left m _)).trans_eq (Nat.add_comm _ _)
  have out (r) (hr : r ∈ R \ D) : Opp (w r) z (insert x S) T := by
    obtain ⟨rR,rD⟩ := mem_sdiff.mp hr
    exact of_not_not (fun h => rD (mem_filter.mpr ⟨rR,h⟩))
  have uniq (i) (hi : i ∈ R \ D) (j) (hj : j ∈ R \ D)
      (eq : Same (w i) (w j) (insert x S)) : i = j := by
    have f : P i = P j := filter_congr (fun y hy => eq y (mem_insert_of_mem hy) x (mem_insert_self _ _))
    exact (count i (mem_sdiff.mp hi).1).symm.trans
      ((congrArg Finset.card f).trans (count j (mem_sdiff.mp hj).1))
  refine ⟨(R \ D).image w,?_,?_,?_⟩
  · have inj : Set.InjOn w ((R \ D : Finset ℕ) : Set ℕ) := by
      intro i hi j hj e
      exact uniq i hi j hj (by rw [e]; exact Same.refl _ _)
    rw [card_image_of_injOn inj, card_sdiff_of_subset (show D ⊆ R from fun {_} hi => sub _ hi)]
    unfold R
    rw [card_range]
    omega
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨same _,out i hi⟩
  intro u hu v hv eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact congrArg w (uniq i hi j hj eq)


lemma grow (h : Opp a z S T) (nt : T.card ≤ S.card) (Q : Pool n) (dis : Disjoint Q S) :
    ∃ H : Fam n, T.card ^ Q.card ≤ H.card ∧
      (∀ b ∈ H, Same a b S ∧ Opp b z (S ∪ Q) T) ∧
      ∀ b ∈ H, ∀ b' ∈ H, Same b b' (S ∪ Q) → b = b' := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨{a},by simp,?_,?_⟩
    · intro b hb
      obtain rfl := mem_singleton.mp hb
      exact ⟨Same.refl _ _,by simpa using h⟩
    intro b hb b' hb' _
    exact (mem_singleton.mp hb).trans (mem_singleton.mp hb').symm
  | @insert x Q hx ih =>
    rw [disjoint_insert_left] at dis
    obtain ⟨H,sz,ok,u⟩ := ih dis.2
    have ns : x ∉ S ∪ Q := by simp [hx,dis.1]
    have get (b) (hb : b ∈ H) := slots (ok b hb).2
      (nt.trans (card_le_card subset_union_left)) ns
    choose! G cnt extn inj using get
    have parent (b) (hb : b ∈ H) (b') (hb' : b' ∈ H)
        (v) (hv : v ∈ G b) (v') (hv' : v' ∈ G b') (e : Same v v' (S ∪ Q)) : b = b' :=
      u _ hb _ hb' (((extn b hb v hv).1.trans e).trans (extn b' hb' v' hv').1.symm)
    rw [union_insert]
    refine ⟨H.biUnion G,?_,?_,?_⟩
    · have pd : Set.PairwiseDisjoint (H : Set (Word n)) G := by
        intro b hb b' hb' ne
        exact disjoint_left.mpr (fun v hv hv' => ne (parent _ hb _ hb' v hv v hv' (Same.refl _ _)))
      rw [card_biUnion pd,card_insert_of_notMem hx,pow_succ]
      exact (Nat.mul_le_mul_right _ sz).trans (by simpa using sum_le_sum cnt)
    · intro b hb
      obtain ⟨v,hv,m⟩ := mem_biUnion.mp hb
      obtain ⟨e,t⟩ := extn v hv _ m
      exact ⟨(ok v hv).1.trans (e.mono subset_union_left),t⟩
    intro b hb b' hb' e
    obtain ⟨v,hv,m⟩ := mem_biUnion.mp hb
    obtain ⟨w,hw,r⟩ := mem_biUnion.mp hb'
    obtain rfl := parent v hv w hw _ m _ r (e.mono (subset_insert _ _))
    exact inj v hv _ m _ r e

lemma start (fail : ¬ Same a z S) :
    ∃ T : Pool n, T.card + 1 = S.card ∧ Opp a z S T := by
  have rev : ∃ u ∈ S, ∃ v ∈ S, pos a u < pos a v ∧ pos z v < pos z u := by
    by_contra! h
    refine fail (fun u hu v hv => ?_)
    by_cases e : u = v
    · simp [e]
    have na := mt (pos_inj a) e
    have nz := mt (pos_inj z) e
    have hvu := h _ hv _ hu
    have huv := h _ hu _ hv
    omega
  obtain ⟨u,hu,v,hv,p,q⟩ := rev
  have ne : v ≠ u := fun e => p.ne (congrArg (pos a) e.symm)
  refine ⟨S.erase u,card_erase_add_one hu,
    fun y => if y = u then v else y,?_,?_⟩
  · intro y hy
    dsimp only
    split
    · exact mem_erase.mpr ⟨ne,hv⟩
    · rename_i e
      exact mem_erase.mpr ⟨e,hy⟩
  intro y hy w hw e
  dsimp only at e
  split_ifs at e <;> subst_vars <;> omega

lemma many (Q : Pool n) (h : z ∉ cylinder a Q) :
    (n - Q.card - 1) ^ Q.card ≤
      ((cylinder a Q).filter fun p => ulam_lcs n p z < n - Q.card).card := by
  classical
  have fail : ¬Same a z (univ \ Q) := fun e => h (mem_cylinder.mpr e.symm)
  obtain ⟨T,sz,op⟩ := start fail
  obtain ⟨H,count,extn,_⟩ := grow op (by omega) Q (disjoint_left.mpr
    (fun _ hq hs => (mem_sdiff.mp hs).2 hq))
  have total : (univ \ Q).card = n-Q.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [show n-Q.card-1 = T.card by omega]
  refine count.trans (card_le_card (fun p hp => ?_))
  obtain ⟨ap,hp'⟩ := extn p hp
  rw [show (univ \ Q) ∪ Q = univ by ext; simp] at hp'
  obtain ⟨c,inside,rev⟩ := hp'
  refine mem_filter.mpr ⟨mem_cylinder.mpr ap.symm,?_⟩
  by_contra! le
  obtain ⟨U,cc,same⟩ := UPoint.large (S:=univ \ Q) (u:=p) (v:=z) (by rwa [total])
  have b : U.card ≤ T.card := card_le_card_of_injOn c
    (fun y _ => inside y (mem_univ y)) (UPoint.unique_color c same
      (fun y w => rev y (mem_univ y) w (mem_univ w)))
  omega
end UHole

theorem ulam_outsider_cost {n : ℕ} (Q : UBound.Pool n)
    (a z : UBound.Word n) (h : z ∉ UBound.cylinder a Q) :
    (n - Q.card - 1)^Q.card ≤
      ((UBound.cylinder a Q).filter fun p => ulam_lcs n p z < n - Q.card).card := by
  exact UHole.many Q h
