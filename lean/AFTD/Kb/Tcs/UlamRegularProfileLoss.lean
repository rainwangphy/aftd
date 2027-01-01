import AFTD.Prelude
import AFTD.Kb.Tcs.UlamProfileMatchings
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamStoppedTransport
import AFTD.Kb.Tcs.UlamExteriorExpansion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamProfileRedistribution
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_regular_profile_loss

Topic: combinatorics   Node: a9cfe6a98418

Provenance: helper lemma. IN-3890, OP-4544. Uniform sparse implication for ulam_growing_anticode. See state/campaigns/ulam_anticode_conjecture/redistribution.md and arXiv:2403.02276 Conjecture 1.

On a prime grid of N cells take two nondecreasing rank maps with counts bounded by L and sets E,Z of strings of length d. For every x in E assume Z contains every y for which some D' bounds the exterior common subsequence length and all corresponding rank differences are greater than D'. With the displayed bounds on m,K,B,D,L and J, the smaller of N^d and 2^J times the size of E is at most twice the size of Z.
-/

set_option maxHeartbeats 1200000
namespace USolid
open Finset UBound UFibre UPath
variable {N t d n : ℕ} [NeZero N]

def Short (f g : Gap N t) (x y : Row d N) : Prop :=
  ∃ D : ℕ, (∀ i, (f (cell (x i))).val + D < (g (cell (y i))).val ∨
      (g (cell (y i))).val + D < (f (cell (x i))).val) ∧
    ∀ S : Pool d, (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (cell (x i) < cell (x j) ∧ cell (y i) ≤ cell (y j)) ∨
      (cell (x j) < cell (x i) ∧ cell (y j) ≤ cell (y i))) → S.card ≤ D

lemma conflict (a b : Word n) (V : Pool n) (idx : Fin n → Fin d)
    (inj : ∀ i ∉ V, ∀ j ∉ V, idx i = idx j → i = j)
    {x y : Row d N} {f g : Gap N t}
    (ax : ∀ i ∉ V, rk a V i = (f (cell (x (idx i)))).val)
    (by' : ∀ i ∉ V, rk b V i = (g (cell (y (idx i)))).val)
    (ord : ∀ i ∉ V, ∀ j ∉ V, pos a i < pos a j → (x (idx i)).val < (x (idx j)).val)
    (mono : ∀ i ∉ V, ∀ j ∉ V, pos b i < pos b j → (y (idx i)).val ≤ (y (idx j)).val)
    (long : V.card ≤ ulam_lcs n a b) (short : Short f g x y) : Same a b V := by
  obtain ⟨D,sep,cap⟩ := short
  obtain ⟨U,_,sz,same⟩ := deletion a b univ
  let L : Pool n := univ \ U
  have vl : V.card ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz,dist_univ]
    have := card_le_univ V
    rw [Fintype.card_fin] at this
    omega
  have bound : (L \ V).card ≤ D := by
    have ii : Set.InjOn idx ↑(L \ V) :=
      fun i hi j hj => inj i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2
    rw [← card_image_of_injOn ii]
    apply cap
    intro i hi j hj ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨pl,pv⟩ := mem_sdiff.mp hp
    obtain ⟨ql,qv⟩ := mem_sdiff.mp hq
    rcases lt_trichotomy (pos a p) (pos a q) with lt|eq|gt
    · exact Or.inl ⟨ord p pv q qv lt,mono p pv q qv ((same p pl q ql).mp lt)⟩
    · exact (ne (congrArg idx (pos_inj a eq))).elim
    exact Or.inr ⟨ord q qv p pv gt,mono q qv p pv ((same q ql p pl).mp gt)⟩
  have sum : (L \ V).card + (L ∩ V).card = L.card := card_sdiff_add_card_inter _ _
  have lv : L ⊆ V := by
    intro i hi
    by_contra iv
    have u := UPacket.match_rank (S := V) (show Same a b L from same) hi
    have v := UPacket.match_rank (S := V) (show Same b a L from same.symm) hi
    have s := sep (idx i)
    rw [← ax i iv,← by' i iv] at s
    omega
  exact (show Same a b L from same).mono ((eq_of_subset_of_card_le lv vl).symm.subset)

def toFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun := cell
  invFun i := i.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def changeCells (p : Equiv.Perm (Fin N)) : Equiv.Perm (Row d N) :=
  Equiv.piCongrRight fun _ => ((toFin N).trans p).trans (toFin N).symm

lemma changed (p : Equiv.Perm (Fin N)) (u : Row d N) (i : Fin d) :
    cell (changeCells p u i) = p (cell (u i)) :=
  (toFin N).apply_symm_apply _

lemma four (f g : Gap N t) (q : Equiv.Perm (Fin N)) (c : Fin N → Fin 4)
    (far : ∀ i, (f i).val+4 < (g (q i)).val ∨ (g (q i)).val+4 < (f i).val)
    (rev : ∀ i j, i < j → c i = c j → q j < q i) (x : Row d N) :
    Short f g x (changeCells q x) := by
  refine ⟨4,fun i => by rw [changed]; exact far _,fun S good => ?_⟩
  let h := fun i => c (cell (x i))
  have inj : Set.InjOn h ↑S := by
    intro i hi j hj eq
    by_contra ne
    rcases good i hi j hj ne with ⟨lt,le⟩|⟨lt,le⟩
    · rw [changed,changed] at le
      exact (rev _ _ lt eq).not_ge le
    rw [changed,changed] at le
    exact (rev _ _ lt eq.symm).not_ge le
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin 4)

end USolid

namespace USolid
open Finset UPath UStop
open scoped Classical

-- Sum the compulsory hits of Z over the K choices, then use each
-- permutation to transfer the column bound to its outputs.
private lemma hit_cost {N d K : ℕ} [Fact N.Prime] (kp : 0 < K)
    (E Z : Finset (Row d N)) (en : E.Nonempty)
    (s : Pair N) (p : Fin K → Equiv.Perm (Row d N))
    (step : ∀ x ∈ E, ∀ u,
      (univ.filter fun j => p j u ∉ Z).card ≤ 3*(ULong.exceptions s x u).card)
    (W : Row d N → Row d N → ℝ) (wn : ∀ x u, 0 ≤ W x u)
    (row : ∀ x, (∑ u, W x u) = uniformOn E x)
    (R : ℝ) (rp : 0 < R) (col : ∀ u, R*(∑ x, W x u) ≤ 1)
    (fee : 6 * (∑ x, ∑ u, W x u * ((ULong.exceptions s x u).card:ℝ)) ≤ (K:ℝ)) :
    R ≤ 2 * (Z.card:ℝ) := by
  let hit (v : Row d N) : ℝ := if v ∈ Z then 1 else 0
  let score (x u : Row d N) (j : Fin K) := W x u * hit (p j u)
  have inner (x u : Row d N) :
      (K:ℝ) * W x u - 3 * (W x u * ((ULong.exceptions s x u).card:ℝ)) ≤
        ∑ j, score x u j := by
    unfold score
    rw [←mul_sum]
    by_cases h : x ∈ E
    · have total := card_filter_add_card_filter_not (s:=univ) (fun j => p j u ∈ Z)
      rw [card_univ,Fintype.card_fin] at total
      have cnt : K ≤ (univ.filter fun j => p j u ∈ Z).card + 3*(ULong.exceptions s x u).card :=
        total.symm.le.trans (Nat.add_le_add_left (step x h u) _)
      have good : (K:ℝ) - 3 * ((ULong.exceptions s x u).card:ℝ) ≤ ∑ j, hit (p j u) := by
        unfold hit
        rw [sum_boole,sub_le_iff_le_add]
        exact_mod_cast cnt
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left good (wn x u))
      ring
    have le := single_le_sum (f:=W x) (fun j _ => wn x j) (mem_univ u)
    rw [row,uniformOn,if_neg h] at le
    rw [le_antisymm le (wn x u)]
    simp
  have total : (∑ x, ∑ u, W x u) = 1 := by simp_rw [row]; exact UPath.unit E en
  have low : (K:ℝ) * (1/2) ≤ ∑ x, ∑ u, ∑ j, score x u j := by
    refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun u _ => inner x u)
    simp only [←mul_sum,sum_sub_distrib,total]
    linarith only [fee]
  have upper (j : Fin K) : R * (∑ u, ∑ x, score x u j) ≤ (Z.card:ℝ) := by
    have count : (∑ v, hit v) = (Z.card:ℝ) := by
      simp only [hit,sum_boole,filter_mem_eq_inter,univ_inter]
    rw [←count,←Equiv.sum_comp (p j) hit,mul_sum]
    refine sum_le_sum fun u _ => ?_
    unfold score
    rw [←sum_mul,←mul_assoc]
    have nn : 0 ≤ hit (p j u) := by unfold hit; split <;> norm_num
    exact mul_le_of_le_one_left nn (col u)
  have bound : R * ((K:ℝ) * (1/2)) ≤ (K:ℝ) * (Z.card:ℝ) := by
    refine (mul_le_mul_of_nonneg_left low rp.le).trans ?_
    have swap :
        (∑ x, ∑ u, ∑ j, score x u j) = ∑ j, ∑ u, ∑ x, score x u j := by
      rw [sum_comm]
      simp_rw [sum_comm (f:=fun x j => score x _ j)]
      exact sum_comm
    rw [swap,mul_sum]
    exact (sum_le_sum fun j _ => upper j).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ))
  linarith only [bound]

lemma cost {N d J K : ℕ} [Fact N.Prime] (fee : 6*1024*(J+2) ≤ K)
    (E Z : Finset (Row d N))
    (step : ∀ s : Pair N, ∃ p : Fin K → Equiv.Perm (Row d N),
      ∀ x ∈ E, ∀ u, (univ.filter fun j => p j u ∉ Z).card ≤
        3*(ULong.exceptions s x u).card) :
    min (N^d) (2^J * E.card) ≤ 2*Z.card := by
  classical
  by_cases en : E.Nonempty
  · have ep : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr en
    have cnt : E.card ≤ N^d := by
      simpa [Row,Fintype.card_fun,ZMod.card] using card_le_univ E
    let L := min ((N:ℝ)^d / E.card) (2^J)
    have lp : 1 ≤ L := le_min (by rw [le_div_iff₀ ep,one_mul]; exact_mod_cast cnt)
      (one_le_pow₀ (by norm_num))
    have big : L * E.card ≤ (N:ℝ)^d := (le_div_iff₀ ep).mp (min_le_left _ _)
    obtain ⟨W,wn,row,col,loss⟩ := ulam_stopped_transport E en L lp big
    let charge (s : Pair N) := ∑ x, ∑ u, W s x u * ((ULong.exceptions s x u).card:ℝ)
    have total : (∑ s, charge s) ≤ (N:ℝ)^2 * (1024*(Real.log L + 2)) := by
      unfold charge
      simp_rw [← ULong.misses]
      rw [←mul_assoc]
      exact loss
    obtain ⟨s,_,lo⟩ := exists_min_image univ charge univ_nonempty
    have bound : charge s ≤ 1024*(Real.log L+2) := by
      have all := (sum_le_sum lo).trans total
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,←sq] at all
      have np : 0 < (N:ℝ) := by exact_mod_cast (Fact.out (p:=N.Prime)).pos
      exact le_of_mul_le_mul_left all (by positivity)
    have lim : Real.log L ≤ J := by
      have h := Real.log_le_log (zero_lt_one.trans_le lp) (show L ≤ 2^J from min_le_right _ _)
      rw [Real.log_pow] at h
      have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith only [l2]))
    have pay : 6 * charge s ≤ (K:ℝ) := by
      have h : (6:ℝ)*1024*((J:ℝ)+2) ≤ (K:ℝ) := by exact_mod_cast fee
      linarith only [h,lim,bound]
    obtain ⟨p,ok⟩ := step s
    have est := hit_cost (by omega : 0 < K) E Z en s p ok (W s) (wn s) (row s)
      _ (mul_pos (zero_lt_one.trans_le lp) ep) (col s) pay
    unfold L at est
    rw [min_mul_of_nonneg _ _ ep.le,div_mul_cancel₀ _ ep.ne'] at est
    exact_mod_cast est
  simp [not_nonempty_iff_eq_empty.mp en]

end USolid

namespace USolid
open Finset UPath UStop UFibre
open scoped Classical

variable {N d t m K B D : ℕ} [Fact N.Prime]

def offs (s : Pair N) : Fin 4 → ZMod N := ![0,1,s.1,s.2]

lemma unmarked (s : Pair N) (x u : Row d N) (i) (hi : i ∉ ULong.exceptions s x u) :
    ∃ a : Fin 4, u i = x i + offs s a := by
  have h : u i = x i ∨ u i = x i+1 ∨ u i = x i+s.1 ∨ u i = x i+s.2 :=
    by_contra fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  rcases h with h|h|h|h
  · refine ⟨0,?_⟩
    change u i = x i + 0
    rw [add_zero,h]
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  exact ⟨3,h⟩

def undo (s : Pair N) (a : Fin 4) : Equiv.Perm (Fin N) :=
  ((toFin N).symm.trans (Equiv.addRight (-(offs s a)))).trans (toFin N)

lemma recover (s : Pair N) (a : Fin 4) (x : ZMod N) :
    undo s a (cell (x + offs s a)) = cell x := by
  change toFin N ((toFin N).symm (toFin N (x + offs s a)) + -offs s a) = _
  rw [Equiv.symm_apply_apply,add_neg_cancel_right]
  rfl

lemma pieces (s : Pair N) (x u : Row d N) (p : Equiv.Perm (Fin N))
    (Y : Fin N → ℕ) (small : ∀ i, Y i < B)
    (rev : ∀ i j, i < j → Y (p i) = Y (p j) → p j < p i)
    (few : (ULong.exceptions s x u).card ≤ K) (price : 8*B+K ≤ D)
    (f g : Gap N t)
    (far : ∀ i, (f (cell (x i))).val + D < (g (p (cell (u i)))).val ∨
      (g (p (cell (u i)))).val + D < (f (cell (x i))).val) :
    Short f g x (changeCells p u) := by
  refine ⟨D,fun i => by rw [changed]; exact far i,fun S good => ?_⟩
  let T := S \ ULong.exceptions s x u
  have pick (i) : ∃ a : Fin 4, i ∈ T → u i = x i + offs s a := by
    by_cases hi : i ∈ T
    · obtain ⟨a,ha⟩ := unmarked s x u i (mem_sdiff.mp hi).2
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose a ha using pick
  let carry (i : Fin d) : Bool := decide (N ≤ (x i).val + (offs s (a i)).val)
  let c (i : Fin d) : Fin B := ⟨Y (p (cell (u i))),small _⟩
  let key (i : Fin d) := (a i,carry i,c i)
  have strict (i) (hi : i ∈ T) (j) (hj : j ∈ T) (eq : key i = key j)
      (lt : cell (x i) < cell (x j)) (le : cell (changeCells p u i) ≤ cell (changeCells p u j)) :
      False := by
    obtain ⟨aa,cc,bb⟩ : a i=a j ∧ carry i=carry j ∧ c i=c j := by
      simpa only [key,Prod.mk.injEq] using eq
    have same : Y (p (cell (u i))) = Y (p (cell (u j))) := congrArg Fin.val bb
    rw [changed,changed] at le
    apply (rev _ _ _ same).not_ge le
    change (u i).val < (u j).val
    change (x i).val < (x j).val at lt
    rw [ha i hi,ha j hj,aa]
    unfold carry at cc
    rw [aa] at cc
    by_cases h : N ≤ (x i).val + (offs s (a j)).val
    · have h' : N ≤ (x j).val + (offs s (a j)).val := by omega
      have e1 := ZMod.val_add_val_of_le (a:=x i) (b:=offs s (a j)) h
      have e2 := ZMod.val_add_val_of_le (a:=x j) (b:=offs s (a j)) h'
      omega
    have h' : (x j).val + (offs s (a j)).val < N := by
      by_contra! no
      simp [h,no] at cc
    rw [ZMod.val_add_of_lt (lt_of_not_ge h),ZMod.val_add_of_lt h']
    omega
  have inj : Set.InjOn key ↑T := by
    intro i hi j hj eq
    by_contra ne
    rcases good i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 ne with l|l
    · exact strict i hi j hj eq l.1 l.2
    exact strict j hj i hi eq.symm l.1 l.2
  have lim : T.card ≤ 8*B := by
    rw [← card_image_of_injOn inj]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega
  have split : S.card ≤ T.card + (ULong.exceptions s x u).card := by
    have h := card_sdiff_add_card_inter S (ULong.exceptions s x u)
    have h' := card_le_card (inter_subset_right (s₁:=S) (s₂:=ULong.exceptions s x u))
    unfold T
    omega
  omega

end USolid

namespace USolid
open Finset UBound UPath UStop UFibre
open scoped Classical

end USolid

open Finset USolid UBound UPath UStop UFibre
open scoped Classical

theorem ulam_regular_profile_loss {N d t m K B D L J : ℕ} [Fact N.Prime]
    (mp : 0 < m) (lm : L ≤ m) (budget : 2*(D*L) ≤ m)
    (size : 3*(12+K)*(2*m) ≤ N) (width : N+N < B*m)
    (price : 8*B+K ≤ D) (fee : 6*1024*(J+2) ≤ K)
    {f g : Gap N t} (tf : Thin L f) (tg : Thin L g)
    (E Z : Finset (Row d N)) (cross : ∀ x ∈ E, ∀ y, Short f g x y → y ∈ Z) :
    min (N^d) (2^J * E.card) ≤ 2*Z.card := by
  let X := fun i => bins f g m (f i)
  let Y := fun i => bins f g m (g i)
  have capX : ∀ c, (univ.filter fun i => X i = c).card ≤ 2*m :=
    bins_cap mp lm tf g
  have capY : ∀ c, (univ.filter fun i => Y i = c).card ≤ 2*m := by
    intro c
    have swap (i) : Y i = bins g f m (g i) := by unfold Y bins; rw [add_comm]
    simp_rw [swap]
    exact bins_cap mp lm tg f c
  have few (i) : Y i < B := (Nat.div_lt_iff_lt_mul mp).mpr
    ((Nat.add_le_add (before_le f (g i)) (before_le g (g i))).trans_lt width)
  apply USolid.cost fee
  intro s
  obtain ⟨p,far,diff,rev⟩ := ulam_profile_matchings (m:=2*m) (by omega) size X Y capX capY (undo s)
  refine ⟨fun j => changeCells (p j),?_⟩
  intro x hx u
  let A := ULong.exceptions s x u
  by_cases large : K ≤ A.card
  · exact (card_le_univ _).trans ((Fintype.card_fin _).le.trans (by change K ≤ 3*A.card; omega))
  let bad (i : Fin d) := univ.filter fun j =>
    X (cell (x i)) ≤ Y (p j (cell (u i))) + 1 ∧ Y (p j (cell (u i))) ≤ X (cell (x i)) + 1
  have rare (i : Fin d) : (bad i).card ≤ 3 := by
    rw [← card_image_of_injective (bad i) (diff (cell (u i)))]
    refine (card_le_card (t:=Icc (X (cell (x i))-1) (X (cell (x i))+1)) ?_).trans ?_
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨l,r⟩ := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,r⟩
    rw [Nat.card_Icc]
    omega
  have sub : (univ.filter fun j => changeCells (p j) u ∉ Z) ⊆ A.biUnion bad := by
    intro j hj
    by_contra no
    apply (mem_filter.mp hj).2
    apply cross x hx
    apply USolid.pieces s x u (p j) Y few (rev j) (le_of_not_ge large) price
    intro i
    by_contra! close
    have l : X (cell (x i)) ≤ Y (p j (cell (u i))) + 1 :=
      bins_near mp budget tf tg _ _ close.2
    have r : Y (p j (cell (u i))) ≤ X (cell (x i)) + 1 :=
      bins_near mp budget tf tg _ _ close.1
    by_cases mark : i ∈ A
    · exact no (mem_biUnion.mpr ⟨i,mark,mem_filter.mpr ⟨mem_univ _,l,r⟩⟩)
    obtain ⟨a,ha⟩ := USolid.unmarked s x u i mark
    have ff := far j (cell (u i)) a
    rw [ha,USolid.recover] at ff
    rw [ha] at l r
    omega
  calc
    _ ≤ ∑ i ∈ A, (bad i).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ A, 3 := sum_le_sum fun i _ => rare i
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
