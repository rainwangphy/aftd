import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSortedShifts
import AFTD.Kb.GameTheoryEconomics.RankPairReflectedParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_dyck_signs

Topic: social_choice   Node: 4db72af4a5b7

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. New construction of displacements for arXiv:2612.15764 §10, via the displacement criterion for transfer keys. Compare https://gustavnordh.com/perfskolfinal.pdf#page=11 for displacement specifications without sign positions. Experiments 101354, 101426–101427.

For any natural b and any b-element subset S of positions 0 through 2b−1 whose i-th smallest position is at most 2i (indices start at zero), there are permutations f,P of these 2b positions such that f(x)−x equals b−P(x) minus one more if P(x)≥b, and x belongs to S exactly when P(x)<b. Equivalently the displacements are each of ±1 through ±b exactly once and the positions with positive displacement are precisely S.
-/

open Finset
open scoped Classical

namespace RankDyck

noncomputable section

variable {m b : ℕ}

/-- Number of selected positions strictly before k. -/
def before (S : Finset (Fin m)) (k : ℕ) := (S.filter fun x => x.val < k).card

lemma before_index {S : Finset (Fin m)} (hs : S.card = b) (i : Fin b) :
    before S (S.orderEmbOfFin hs i).val = i.val := by
  let e := S.orderEmbOfFin hs
  have eq : (S.filter fun x => x.val < (e i).val) = (Iio i).map e.toEmbedding := by
    have f : univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hs
    have a : (univ.map e.toEmbedding).filter (fun x => x.val < (e i).val) =
        (Iio i).map e.toEmbedding := by
      rw [filter_map]
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_Iio,Function.comp_apply]
      exact e.lt_iff_lt
    rwa [f] at a
  unfold before
  rw [eq,card_map,Fin.card_Iio]

lemma before_partition (S : Finset (Fin m)) (x : Fin m) :
    before S x.val + before Sᶜ x.val = x.val := by
  have h := card_filter_add_card_filter_not (s:=Iio x) (fun y => y ∈ S)
  have l : ((Iio x).filter fun y => y ∈ S) = (S.filter fun y => y.val < x.val) := by
    ext y
    simp only [mem_filter,mem_Iio,and_comm]
    rfl
  have r : ((Iio x).filter fun y => y ∉ S) = (Sᶜ.filter fun y => y.val < x.val) := by
    ext y
    simp only [mem_filter,mem_Iio,mem_compl,and_comm]
    rfl
  rw [l,r,Fin.card_Iio] at h
  exact h

lemma before_step (S : Finset (Fin m)) (x : Fin m) :
    before S (x.val+1) = before S x.val + if x ∈ S then 1 else 0 := by
  have step (y : Fin m) : (if y.val < x.val+1 then 1 else 0) =
      (if y.val < x.val then 1 else 0) + if y = x then 1 else 0 := by
    split_ifs <;> omega
  simp only [before,card_filter,step,sum_add_distrib,sum_ite_eq']

lemma compl_size {S : Finset (Fin (2*b))} (hs : S.card = b) : Sᶜ.card = b := by
  rw [card_compl,Fintype.card_fin,hs]
  omega

variable {S : Finset (Fin (2*b))}

def start (hs : S.card = b) (i : Fin b) := S.orderEmbOfFin hs i
def stop (hs : S.card = b) (i : Fin b) := Sᶜ.orderEmbOfFin (compl_size hs) i.rev

lemma start_mem (hs : S.card = b) (i : Fin b) : start hs i ∈ S := S.orderEmbOfFin_mem hs i

lemma stop_notMem (hs : S.card = b) (i : Fin b) : stop hs i ∉ S :=
  mem_compl.mp (Sᶜ.orderEmbOfFin_mem (compl_size hs) i.rev)

lemma separated (hs : S.card = b) (i j : Fin b) : start hs i ≠ stop hs j :=
  fun h => stop_notMem hs j (h ▸ start_mem hs i)

def positions (hs : S.card = b) : RankReflect.X b ≃ Fin (2*b) :=
  Equiv.ofBijective (Sum.elim (start hs) (stop hs)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · rintro (i|i) (j|j) e
      · exact congrArg Sum.inl ((S.orderEmbOfFin hs).injective e)
      · exact (separated hs i j e).elim
      · exact (separated hs j i e.symm).elim
      · exact congrArg Sum.inr (Fin.revPerm.injective
          ((Sᶜ.orderEmbOfFin (compl_size hs)).injective e))
    · simp [RankReflect.X,two_mul]

def left (hs : S.card = b) (i : Fin b) : ℤ := (start hs i).val
def right (hs : S.card = b) (i : Fin b) : ℤ := (stop hs i).rev.val

lemma left_strict (hs : S.card = b) : StrictMono (left hs) := by
  intro i j ij
  have e : start hs i < start hs j := (S.orderEmbOfFin hs).strictMono ij
  unfold left
  omega

lemma right_strict (hs : S.card = b) : StrictMono (right hs) := by
  intro i j ij
  have e : stop hs j < stop hs i :=
    (Sᶜ.orderEmbOfFin (compl_size hs)).strictMono (Fin.rev_lt_rev.mpr ij)
  have f := Fin.rev_lt_rev.mpr e
  unfold right
  omega

def shift (T : Fin b → ℤ) (i : Fin b) := T i - 2 * (i.val : ℤ)

def height (S : Finset (Fin m)) (k : ℕ) := (k:ℤ) - 2 * (before S k : ℤ)

lemma first_step (hs : S.card = b) (i : Fin b) :
    height S (start hs i).val = shift (left hs) i ∧
    height S ((start hs i).val+1) = shift (left hs) i - 1 := by
  have e : before S (start hs i).val = i.val := before_index hs _
  simp only [height,shift,left,before_step,if_pos (start_mem hs i),e,true_and]
  omega

lemma last_step (hs : S.card = b) (i : Fin b) :
    height S (stop hs i).val = shift (right hs) i - 1 ∧
    height S ((stop hs i).val+1) = shift (right hs) i := by
  have e : before Sᶜ (stop hs i).val = i.rev.val := before_index (compl_size hs) _
  have f := before_partition S (stop hs i)
  rw [e,Fin.val_rev] at f
  simp only [height,shift,right,before_step,if_neg (stop_notMem hs i),Fin.val_rev]
  omega

/-- Truncate the walk at an arbitrary height. The total upward and
    downward variation of this truncated walk agree. -/
lemma distribution (hs : S.card = b) (z : ℤ) :
    (univ.filter fun i => shift (left hs) i ≤ z).card =
      (univ.filter fun i => shift (right hs) i ≤ z).card := by
  let G (k : ℕ) := min z (height S k)
  let D (k : ℕ) := G k - G (k+1)
  have endpt : G 0 = G (2*b) := by
    simp [G,height,before,hs]
  have total : ∑ i : Fin (2*b), D i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range D,show D = (fun k => G k - G (k+1)) from rfl,
      sum_range_sub',endpt,sub_self]
  have l (i : Fin b) : D (positions hs (.inl i)).val =
      if shift (left hs) i ≤ z then 1 else 0 := by
    change G (start hs i).val - G ((start hs i).val+1) = _
    unfold G
    rw [(first_step hs i).1,(first_step hs i).2]
    split <;> omega
  have r (i : Fin b) : D (positions hs (.inr i)).val =
      -(if shift (right hs) i ≤ z then 1 else 0) := by
    change G (stop hs i).val - G ((stop hs i).val+1) = _
    unfold G
    rw [(last_step hs i).1,(last_step hs i).2]
    split <;> omega
  rw [← Equiv.sum_comp (positions hs) (fun i => D i.val),Fintype.sum_sum_type] at total
  simp only [l,r,sum_neg_distrib,sum_boole] at total
  omega

def ordered (T : Fin b → ℤ) := T ∘ Tuple.sort T

lemma stat (T : Fin b → ℤ) (z : ℤ) (i : Fin b) :
    i.val < (univ.filter fun j => T j ≤ z).card ↔ ordered T i ≤ z := by
  have eq := Equiv.sum_comp (Tuple.sort T) (fun j => if T j ≤ z then 1 else 0)
  have e : (univ.filter fun j => ordered T j ≤ z).card =
      (univ.filter fun j => T j ≤ z).card := by
    rw [card_filter,card_filter]
    exact eq
  rw [← e]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort T)

lemma same (hs : S.card = b) :
    ordered (shift (left hs)) = ordered (shift (right hs)) := by
  funext i
  have eq (z : ℤ) :
      ordered (shift (left hs)) i ≤ z ↔ ordered (shift (right hs)) i ≤ z := by
    rw [← stat,← stat,distribution hs z]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

lemma original (T : Fin b → ℤ) :
    ∃ Q : Equiv.Perm (Fin b), ∀ i, T i - 2 * (i.val : ℤ) = ordered (shift T) (Q i) := by
  refine ⟨(Tuple.sort (shift T)).symm,fun i => ?_⟩
  simp only [ordered,Function.comp_apply,Equiv.apply_symm_apply]
  rfl

def labels (L : Fin b → ℤ) (i : Fin b) := (i.val:ℤ) + L i

lemma complement (L : Fin b → ℤ) (ord : Monotone L)
    (lim : ∀ i, -(b:ℤ) ≤ L i ∧ L i ≤ 0) :
    ∃ V : Fin b → ℤ, RankReflect.full (Sum.elim V (fun i => -1 - labels L i)) := by
  let f (i : Fin b) := -1 - labels L i
  have inj : Function.Injective f := by
    intro i j h
    unfold f labels at h
    rcases le_total i j with a|a
    · have := ord a
      omega
    · have := ord a
      omega
  let W := Ico (-(b:ℤ)) (b:ℤ)
  let K := univ.image f
  have mem (i : Fin b) : f i ∈ W := by
    obtain ⟨a,c⟩ := lim i
    apply mem_Ico.mpr
    unfold f labels
    omega
  have sub : K ⊆ W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have card : (W \ K).card = b := by
    rw [card_sdiff_of_subset sub]
    simp only [W,K,Int.card_Ico,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega
  let v := (W \ K).orderEmbOfFin card
  have prop (i : Fin b) : v i ∈ W ∧ v i ∉ K :=
    mem_sdiff.mp ((W \ K).orderEmbOfFin_mem card i)
  have dis (i j : Fin b) : v i ≠ f j := fun h =>
    (prop i).2 (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
  refine ⟨v,?_,?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (v.injective e)
    · exact (dis i j e).elim
    · exact (dis j i e.symm).elim
    · exact congrArg Sum.inr (inj e)
  · rintro (i|j)
    · exact mem_Ico.mp (prop i).1
    · exact mem_Ico.mp (mem j)

lemma limits (hs : S.card = b) (dyck : ∀ i, (start hs i).val ≤ 2*i.val)
    (i : Fin b) : -(b:ℤ) ≤ ordered (shift (left hs)) i ∧ ordered (shift (left hs)) i ≤ 0 := by
  let j := Tuple.sort (shift (left hs)) i
  change -(b:ℤ) ≤ shift (left hs) j ∧ shift (left hs) j ≤ 0
  have f := before_partition S (start hs j)
  have e : before S (start hs j).val = j.val := before_index hs j
  have h := dyck j
  unfold shift left
  omega

lemma pair {T V : Fin b → ℤ}
    (h : (∑ x : Equiv.Perm (Fin b) × Equiv.Perm (Fin b),
      if ∀ i, T i = (x.1 i).val + V (x.2 i) then (1 : ZMod 2) else 0) = 1) :
    ∃ A B : Equiv.Perm (Fin b), ∀ i, T i = (A i).val + V (B i) := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨x.1,x.2,by by_contra bad; exact hx (if_neg bad)⟩

/- The reflected and ordinary pairing counts are odd for the two
    position lists. The two inventories together fill the target block. -/
lemma two (hs : S.card = b) (dyck : ∀ i, (start hs i).val ≤ 2*i.val) :
    ∃ (U V : Fin b → ℤ) (A B C D : Equiv.Perm (Fin b)),
      RankReflect.full (Sum.elim V (fun i => -1 - U i)) ∧
      (∀ i, left hs i = (A i).val + U (B i)) ∧
      (∀ i, right hs i = (C i).val + V (D i)) := by
  let L := ordered (shift (left hs))
  have ord : Monotone L := Tuple.monotone_sort _
  obtain ⟨V,hV⟩ := complement L ord (limits hs dyck)
  have first := rank_pair_sorted_shifts b _ L (left_strict hs) ord (original _)
  have second := rank_pair_sorted_shifts b _ L (right_strict hs) ord
    (by unfold L; rw [same hs]; exact original _)
  have a := rank_pair_reflected_parity b (right hs) (labels L) V
    (fun i => by unfold right; omega) hV
  obtain ⟨A,B,ab⟩ := pair (T:=left hs) (V:=labels L)
    (by simpa only [labels,← add_assoc] using first)
  obtain ⟨C,D,cd⟩ := pair (T:=right hs) (V:=V)
    (by rw [← a]; simpa only [labels,← add_assoc] using second)
  exact ⟨_,_,A,B,C,D,hV,ab,cd⟩

abbrev SidePerm (b : ℕ) := Equiv.Perm (Fin b)

/-- Join two reflected label blocks into one permutation of landing positions. -/
def landing {U V : Fin b → ℤ} (B D : SidePerm b)
    (h : RankReflect.full (Sum.elim V (fun i => -1 - U i))) :
    RankReflect.X b ≃ Fin (2*b) :=
  let e : Equiv.Perm (RankReflect.X b) := (Equiv.sumCongr B D).trans (Equiv.sumComm _ _)
  let f : RankReflect.X b → ℤ := Sum.elim V (fun i => -1 - U i)
  let g (i : RankReflect.X b) : Fin (2*b) :=
    ⟨((b:ℤ)-1-f (e i)).toNat,by
      have hi : -(b:ℤ) ≤ f (e i) ∧ f (e i) < b := h.2 _
      omega⟩
  Equiv.ofBijective g <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro i j eq
      apply e.injective
      apply h.1
      change f (e i) = f (e j)
      have hi : -(b:ℤ) ≤ f (e i) ∧ f (e i) < b := h.2 _
      have hj : -(b:ℤ) ≤ f (e j) ∧ f (e j) < b := h.2 _
      have z := congrArg Fin.val eq
      change ((b:ℤ)-1-f (e i)).toNat = ((b:ℤ)-1-f (e j)).toNat at z
      omega
    · simp [RankReflect.X,two_mul]

def slot (A C : SidePerm b) : RankReflect.X b ≃ Fin (2*b) :=
  let f : RankReflect.X b → Fin (2*b) := Sum.elim
    (fun i => ⟨(A i).val,by omega⟩)
    (fun i => ⟨2*b-1-(C i).val,by omega⟩)
  Equiv.ofBijective f <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · rintro (i|i) (j|j) e <;> have h := congrArg Fin.val e <;>
        simp only [f,Sum.elim_inl,Sum.elim_inr] at h
      · exact congrArg Sum.inl (A.injective (Fin.ext h))
      · omega
      · omega
      · exact congrArg Sum.inr (C.injective (by omega))
    · simp [RankReflect.X,two_mul]

lemma join (hs : S.card = b) {U V : Fin b → ℤ} {A B C D : SidePerm b}
    (h : RankReflect.full (Sum.elim V (fun i => -1 - U i)))
    (ab : ∀ i, left hs i = (A i).val + U (B i))
    (cd : ∀ i, right hs i = (C i).val + V (D i)) :
    ∃ f P : Equiv.Perm (Fin (2*b)), ∀ x,
      ((f x).val : ℤ) - x.val = b - ((P x).val : ℤ) - (if b ≤ (P x).val then 1 else 0) ∧
      (x ∈ S ↔ (P x).val < b) := by
  refine ⟨(positions hs).symm.trans (landing B D h),
    (positions hs).symm.trans (slot A C), fun x => ?_⟩
  obtain ⟨i,rfl⟩ := (positions hs).surjective x
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases i with i|i
  · have eq : (landing B D h (.inl i)).val = ((b:ℤ)-1-(-1-U (B i))).toNat := rfl
    have e : (slot A C (.inl i)).val = (A i).val := rfl
    rw [eq,e,show positions hs (.inl i) = start hs i from rfl,if_neg (A i).isLt.not_ge]
    have a := ab i
    unfold left at a
    exact ⟨by omega,iff_of_true (start_mem hs i) (A i).isLt⟩
  · have eq : (landing B D h (.inr i)).val = ((b:ℤ)-1-V (D i)).toNat := rfl
    have e : (slot A C (.inr i)).val = 2*b-1-(C i).val := rfl
    have hi : V (D i) < b := (h.2 (.inl (D i))).2
    rw [eq,e,show positions hs (.inr i) = stop hs i from rfl,if_pos (by omega)]
    have a := cd i
    unfold right at a
    rw [Fin.val_rev] at a
    exact ⟨by omega,iff_of_false (stop_notMem hs i) (by omega)⟩

end

end RankDyck

namespace RankDyck

def insert {n : ℕ} (p : Equiv.Perm (Fin n)) (m : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr p).trans (finSuccEquiv' m).symm)

lemma insert_last {n : ℕ} (p : Equiv.Perm (Fin n)) (m : Fin (n+1)) :
    insert p m (Fin.last n) = m := by simp [insert]

lemma insert_step {n : ℕ} (p : Equiv.Perm (Fin n)) (m : Fin (n+1)) (x : Fin n) :
    insert p m x.castSucc = m.succAbove (p x) := by
  simp [insert,finSuccEquiv'_below x.castSucc_lt_last]

lemma center {b : ℕ} {S : Finset (Fin (2*b))} (f P : Equiv.Perm (Fin (2*b)))
    (h : ∀ x, ((f x).val : ℤ) - x.val =
      b - ((P x).val : ℤ) - (if b ≤ (P x).val then 1 else 0) ∧
      (x ∈ S ↔ (P x).val < b)) :
    ∃ G H : Equiv.Perm (Fin (2*b+1)),
      (∀ i, (G i).val + b = i.val + (H i).val) ∧
      G ⟨b,by omega⟩ = Fin.last (2*b) ∧
      ∀ x : Fin (2*b), x ∈ S ↔ (G.symm x.castSucc).val < b := by
  let m : Fin (2*b+1) := ⟨b,by omega⟩
  let U := insert P m
  refine ⟨U.symm,U.symm.trans (insert f (Fin.last (2*b))),?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := U.surjective i
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases j.eq_castSucc_or_eq_last with ⟨x,rfl⟩|rfl
    · unfold U
      rw [insert_step,insert_step,Fin.succAbove_last_apply]
      have a := (h x).1
      by_cases p : (P x).val < b
      · rw [Fin.succAbove_of_castSucc_lt m (P x) p]
        simp only [Fin.val_castSucc]
        rw [if_neg p.not_ge] at a
        omega
      · rw [Fin.succAbove_of_le_castSucc m (P x) (le_of_not_gt p)]
        simp only [Fin.val_castSucc,Fin.val_succ]
        rw [if_pos (le_of_not_gt p)] at a
        omega
    · simp [U,insert_last,m,add_comm]
  · exact U.symm_apply_eq.mpr (insert_last P m).symm
  · intro x
    change x ∈ S ↔ (insert P m x.castSucc).val < b
    rw [insert_step,(h x).2]
    exact (m.succAbove_lt_iff_castSucc_lt _).symm

end RankDyck

theorem rank_pair_dyck_signs (b : ℕ) (S : Finset (Fin (2*b))) (hs : S.card = b)
    (dyck : ∀ i, (S.orderEmbOfFin hs i).val ≤ 2*i.val) :
    ∃ f P : Equiv.Perm (Fin (2*b)), ∀ x,
      ((f x).val : ℤ) - x.val = b - ((P x).val : ℤ) - (if b ≤ (P x).val then 1 else 0) ∧
      (x ∈ S ↔ (P x).val < b) := by
  obtain ⟨U,V,A,B,C,D,h,ab,cd⟩ :=
    RankDyck.two hs dyck
  exact RankDyck.join hs h ab cd
