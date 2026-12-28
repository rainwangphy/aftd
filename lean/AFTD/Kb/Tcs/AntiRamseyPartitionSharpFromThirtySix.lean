import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleEnd
import AFTD.Kb.Tcs.AntiRamseyPartitionResidualLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RainbowPartitionJointLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_sharp_from_thirty_six

Topic: combinatorics   Node: 894990a8e8a2

Provenance: formalization of a published result. Source: For OP-4114, arXiv:2612.30376, Question 6.1. Uses the representative and collision ideas of Sections 2 and 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Replace the two end segments by a matching on a cycle and use one balanced factorial inequality. Theorem 1 of that preprint for r ≥ 36 with a different proof.

For every r ≥ 36 the anti-Ramsey partition number is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum parameter c(ceil(r/2)).
-/

namespace ARCol

open Finset ARMix

variable {r c k : ℕ} (d : Data r c k) {i j : Fin c}

def collision (d : Data r c k) (i j : Fin c) : Prop :=
  i ≠ j ∧ (d.R i ⊆ d.R j ∨ (Disjoint (d.R i) (d.R j) ∧ i < j))

def rem (d : Data r c k) (i j : Fin c) : SetR r :=
  if d.R i ⊆ d.R j then d.R j \ d.R i else (d.R i ∪ d.R j)ᶜ

lemma not_sub (dj : Disjoint (d.R i) (d.R j)) : ¬ d.R i ⊆ d.R j := by
  intro h
  obtain ⟨x,hx⟩ := (d.rank i).1
  exact disjoint_left.mp dj hx (h hx)

lemma one_way (h : collision d i j) : ¬ collision d j i := by
  rintro ⟨_,hs|⟨dj,lt⟩⟩
  · rcases h.2 with sub|⟨a,_⟩
    · exact h.1 (d.injective (Subset.antisymm sub hs))
    exact not_sub d a.symm hs
  rcases h.2 with sub|⟨_,l⟩
  · exact not_sub d dj.symm sub
  exact lt_asymm lt l

/-- The remainder identifies the first colour directly and the other by a union. -/
structure Code (d : Data r c k) (i j : Fin c) (X : SetR r) : Prop where
  pos : X.Nonempty
  proper : X ≠ univ
  apart : Disjoint (d.R (d.f X)) X
  room : d.R (d.f X) ∪ X ≠ univ
  read : (d.f X = i ∧ d.f (d.R (d.f X) ∪ X) = j) ∨
    (d.f X = j ∧ d.f (d.R (d.f X) ∪ X) = i)

lemma nested (ne : i ≠ j) (sub : d.R i ⊆ d.R j) :
    Code d i j (rem d i j) ∧ 2 * (d.R i).card ≤ (d.R j).card := by
  rw [rem, if_pos sub]
  obtain ⟨hi,_,ei⟩ := d.rank i
  obtain ⟨_,uj,ej⟩ := d.rank j
  have lt := card_lt_card (show d.R i ⊂ d.R j from
    ⟨sub,fun h => ne (d.injective (Subset.antisymm sub h))⟩)
  have sp := d.size
  have pi := card_pos.mpr hi
  have sz := card_sdiff_of_subset sub
  have pos : (d.R j \ d.R i).Nonempty := card_pos.mp (by omega)
  have pr : d.R j \ d.R i ≠ univ := ARMix.ne_top (by omega)
  have pj : d.R j ≠ univ := ARMix.ne_top (by omega)
  have eq := union_sdiff_of_subset sub
  have col := d.tri _ _ hi pos disjoint_sdiff_self_right (by rw [eq]; exact pj)
  rw [eq, ei, ej] at col
  have lo := d.lo _ pos pr
  have same : d.f (d.R j \ d.R i) = i := by
    rcases col with h|h|h
    · exact h.symm
    · exact (ne h.symm).elim
    rw [← h] at lo
    omega
  rw [same] at lo
  refine ⟨⟨pos,pr,?_,?_,?_⟩,by omega⟩
  · rw [same]
    exact disjoint_sdiff_self_right
  · rw [same,eq]
    exact pj
  · exact Or.inl ⟨same, by rw [same,eq,ej]⟩

lemma join_compl {A B : SetR r} (dj : Disjoint A B) :
    A ∪ (A ∪ B)ᶜ = Bᶜ := by
  ext x
  have sep : x ∈ A → x ∉ B := fun hx => disjoint_left.mp dj hx
  rw [mem_union,mem_compl,mem_compl,mem_union]
  tauto

lemma separate (ne : i ≠ j) (dj : Disjoint (d.R i) (d.R j)) :
    Code d i j (rem d i j) ∧
      2 * min (d.R i).card (d.R j).card + max (d.R i).card (d.R j).card ≤ r := by
  rw [rem, if_neg (not_sub d dj)]
  obtain ⟨hi,_,ei⟩ := d.rank i
  obtain ⟨hj,_,ej⟩ := d.rank j
  have ui := join_compl dj
  have uj := join_compl dj.symm
  rw [union_comm (d.R j) (d.R i)] at uj
  have hu : d.R i ∪ d.R j ≠ univ := by
    intro eq
    rw [eq,compl_univ,union_empty] at ui
    exact ne (ei.symm.trans ((congrArg d.f ui).trans ((d.flip _).trans ej)))
  have pos : (d.R i ∪ d.R j)ᶜ.Nonempty := by
    apply (compl_ne_univ_iff_nonempty _).mp
    rw [compl_compl]
    exact hu
  have pr : (d.R i ∪ d.R j)ᶜ ≠ univ := (compl_ne_univ_iff_nonempty _).mpr hi.inl
  have col := d.tri _ _ hi hj dj hu
  rw [ei,ej] at col
  have choose : d.f (d.R i ∪ d.R j)ᶜ = i ∨ d.f (d.R i ∪ d.R j)ᶜ = j := by
    rw [d.flip]
    exact col.resolve_left ne
  constructor
  · rcases choose with same|same
    · refine ⟨pos,pr,?_,?_,Or.inl ⟨same,?_⟩⟩
      · rw [same]
        exact disjoint_compl_right_iff.mpr subset_union_left
      · rw [same,ui]
        exact (compl_ne_univ_iff_nonempty _).mpr hj
      · rw [same,ui,d.flip,ej]
    · refine ⟨pos,pr,?_,?_,Or.inr ⟨same,?_⟩⟩
      · rw [same]
        exact disjoint_compl_right_iff.mpr subset_union_right
      · rw [same,uj]
        exact (compl_ne_univ_iff_nonempty _).mpr hi
      · rw [same,uj,d.flip,ei]
  have lo := d.lo _ pos pr
  have sz := card_add_card_compl (d.R i ∪ d.R j)
  rw [card_union_of_disjoint dj,Fintype.card_fin] at sz
  rcases choose with e|e <;> rw [e] at lo <;> omega

lemma decode (h : collision d i j) : Code d i j (rem d i j) := by
  rcases h.2 with sub|⟨dj,_⟩
  · exact (nested d h.1 sub).1
  exact (separate d h.1 dj).1

lemma rem_colour (h : collision d i j) : d.f (rem d i j) = i ∨ d.f (rem d i j) = j :=
  (decode d h).read.imp And.left And.left

lemma unchosen (h : collision d i j) (a : Fin c) :
    rem d i j ≠ d.R a ∧ (rem d i j)ᶜ ≠ d.R a := by
  have e := decode d h
  constructor
  · intro eq
    have dj := e.apart
    rw [eq,(d.rank a).2.2] at dj
    obtain ⟨x,hx⟩ := (d.rank a).1
    exact disjoint_left.mp dj hx hx
  · intro eq
    have col : d.f (rem d i j) = a := by rw [← d.flip (rem d i j),eq,(d.rank a).2.2]
    apply e.room
    rw [col,← eq,union_comm,union_compl]

end ARCol

open Finset ARMix in
theorem anti_ramsey_partition_unique_collision {r c k : ℕ} (d : ARMix.Data r c k)
    (i j a b : Fin c) (hij : ARCol.collision d i j) (hab : ARCol.collision d a b)
    (he : ARCol.rem d i j = ARCol.rem d a b ∨ ARCol.rem d i j = (ARCol.rem d a b)ᶜ) :
    i = a ∧ j = b

:= by
  have H := ARCol.decode d hij
  have G := ARCol.decode d hab
  have same : ARCol.rem d i j = ARCol.rem d a b := by
    rcases he with eq|eq
    · exact eq
    have dj := H.apart
    rw [eq,d.flip] at dj
    obtain ⟨x,hx⟩ := (d.rank (d.f (ARCol.rem d a b))).1
    have mem : x ∈ ARCol.rem d a b := (disjoint_compl_right_iff.mp dj) hx
    exact (disjoint_left.mp G.apart hx mem).elim
  have bad (u : i = b) (v : j = a) : False := by
    apply ARCol.one_way d hij
    rw [u,v]
    exact hab
  have p := H.read
  rw [same] at p
  rcases p with ⟨u,v⟩|⟨u,v⟩ <;> rcases G.read with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨u.symm.trans s, v.symm.trans t⟩
  · exact (bad (u.symm.trans s) (v.symm.trans t)).elim
  · exact (bad (v.symm.trans t) (u.symm.trans s)).elim
  · exact ⟨v.symm.trans t, u.symm.trans s⟩

namespace ARWeight
open Finset ARMix ARCol ARArc
open scoped Classical
noncomputable section
variable {r k c : ℕ}
def target (k : ℕ) (X : SetR r) : SetR r :=
  if X.card ≤ k then X else Xᶜ

lemma target_choice (k : ℕ) (X : SetR r) : target k X = X ∨ target k X = Xᶜ := by
  unfold target;split <;> simp

lemma target_size (hr : 2*k ≤ r ∧ r ≤ 2*k+1) (X : SetR r) :
    (target k X).card = peak r X.card := by
  have e := card_add_card_compl X
  rw [Fintype.card_fin] at e
  unfold target peak
  split <;> omega

lemma target_inj (k : ℕ) (X Y : SetR r) (e : target k X = target k Y) :
    X = Y ∨ X = Yᶜ := by
  rcases target_choice k X with h|h <;> rcases target_choice k Y with g|g <;>
    rw [h,g] at e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inr (by rw [← e,compl_compl])
  exact Or.inl (compl_injective e)

variable (d : Data r c k)
abbrev Pair (c : ℕ) := Fin c × Fin c
def fold (p : Pair c) := target k (rem d p.1 p.2)
def wt (i : Fin c) := mass r k (d.R i).card
def bill (p : Pair c) := wt d p.1 * wt d p.2 * cost d.R p.1 p.2
def collide (p : Pair c) : Prop := collision d p.1 p.2

lemma no_cost {p : Pair c} (h : ¬collide d p) : bill d p = 0 := by
  have x : ¬(p.1 ≠ p.2 ∧ d.R p.1 ⊆ d.R p.2) := fun e => h ⟨e.1,Or.inl e.2⟩
  have y : ¬(p.1 < p.2 ∧ Disjoint (d.R p.1) (d.R p.2)) :=
    fun e => h ⟨e.1.ne,Or.inr ⟨e.2,e.1⟩⟩
  simp [bill,cost,x,y]

lemma unit_bound {p : Pair c} (h : collide d p) :
    bill d p * r.choose (fold d p).card ≤ 2 * price r k := by
  obtain ⟨i,j⟩ := p
  change collision d i j at h
  have hr := d.size
  have hi := (d.rank i).2.1
  have hj := (d.rank j).2.1
  change wt d i * wt d j * cost d.R i j * (r.choose (target k (rem d i j)).card : ℚ) ≤ _
  rw [target_size hr,reflect _ _ (by simpa using card_le_univ (rem d i j))]
  rcases h.2 with sub|⟨dj,lt⟩
  · have le := card_le_card sub
    rw [cost,if_pos ⟨h.1,sub⟩,rem,if_pos sub,card_sdiff_of_subset sub]
    apply le_trans _ (show price r k ≤ 2*price r k by linarith only [pp r k])
    refine norm_cost hr.1 _ _ _ (r-(d.R j).card) _ (by omega) hi hj ?_
    rw [Nat.choose_symm (show (d.R j).card ≤ r by omega),Nat.mul_comm]
  have ns := ARCol.not_sub d dj
  rw [cost,if_neg (fun e => ns e.2),if_pos ⟨lt,dj⟩,rem,if_neg ns,card_compl,
    Fintype.card_fin,card_union_of_disjoint dj]
  have a := norm_cost hr.1 _ _ (d.R j).card (r-((d.R i).card+(d.R j).card))
    (r-((d.R i).card+(d.R j).card)) (by omega) hi hj rfl
  unfold wt
  linarith only [a]

lemma range_fold {p : Pair c} (h : collide d p) :
    (fold d p).card ∈ Ico 1 (k+1) := by
  have hr := d.size
  have e := decode d h
  have a := card_pos.mpr e.pos
  have b := card_lt_card (show rem d p.1 p.2 ⊂ univ from ssubset_univ_iff.mpr e.proper)
  rw [card_univ,Fintype.card_fin] at b
  rw [fold,target_size hr,mem_Ico]
  unfold peak
  omega

lemma covered (P : Finset (Fin c)) (I : Finset (Fin c)) (hi : ∀ i ∈ I, i ∉ P)
    (p : Pair c) (pi : p ∈ I ×ˢ I) (h : collide d p) :
    fold d p ∈ exsets d P (fold d p).card := by
  have q := rem_colour d h
  have a : d.f (rem d p.1 p.2) ∉ P := q.elim
    (fun e => e.symm ▸ hi _ (mem_product.mp pi).1) (fun e => e.symm ▸ hi _ (mem_product.mp pi).2)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
  have b := unchosen d h (d.f (rem d p.1 p.2))
  unfold fold miss
  rcases target_choice k (rem d p.1 p.2) with e|e
  · rw [e];exact ⟨a,Ne.symm b.1,Ne.symm b.2⟩
  rw [e,compl_compl,d.flip]
  exact ⟨a,Ne.symm b.2,Ne.symm b.1⟩

end
end ARWeight

namespace ARWeight
open Finset ARMix ARCol ARArc
open scoped Classical
noncomputable section
variable {r k c : ℕ} (d : Data r c k)

lemma bill_bound (P I : Finset (Fin c)) (hi : ∀ i ∈ I, i ∉ P)
    (ε : ℚ) (ex : ∀ j : ℕ, 0 < j → j ≤ k → ((exsets d P j).card : ℚ) ≤ 7*ε*r.choose j) :
    (∑ i ∈ I, ∑ j ∈ I, wt d i * wt d j * cost d.R i j) ≤
      14*k*ε*price r k := by
  let L := (I ×ˢ I).filter (collide d)
  let W := Ico 1 (k+1)
  let F := fun p : Pair c => (fold d p).card
  have col (p) (hp : p ∈ L) := (mem_filter.mp hp).2
  have first : (∑ i ∈ I, ∑ j ∈ I, wt d i * wt d j * cost d.R i j) =
      ∑ p ∈ L, bill d p := by
    unfold L
    rw [sum_filter,← sum_product']
    refine sum_congr rfl (fun p _ => ?_)
    split
    · rfl
    next h => exact no_cost d h
  have one (j : ℕ) (hj : j ∈ W) :
      (∑ p ∈ L.filter (fun p => F p = j), bill d p) ≤ 14*ε*price r k := by
    let G := L.filter (fun p => F p = j)
    have b := mem_Ico.mp hj
    have sub : G.card ≤ (exsets d P j).card := by
      refine card_le_card_of_injOn (fold d) ?_ ?_
      · intro p hp
        obtain ⟨a,e⟩ := mem_filter.mp hp
        rw [← e]
        exact covered d P I hi p (mem_filter.mp a).1 (col _ a)
      intro p hp q hq eq
      obtain ⟨x,y⟩ := anti_ramsey_partition_unique_collision d _ _ _ _
        (col _ (mem_filter.mp hp).1) (col _ (mem_filter.mp hq).1)
        (target_inj k _ _ eq)
      exact Prod.ext x y
    have num : (G.card : ℚ) ≤ 7*ε*r.choose j :=
      (Nat.cast_le.mpr sub).trans (ex j b.1 (by omega))
    have z : (0:ℚ) < r.choose j := by
      have := d.size
      exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
    apply le_of_mul_le_mul_right _ z
    rw [sum_mul]
    calc
      _ ≤ ∑ _p ∈ G, 2*price r k := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨a,e⟩ := mem_filter.mp hp
        rw [← e]
        exact unit_bound d (col _ a)
      _ = (G.card:ℚ)*(2*price r k) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (7*ε*r.choose j)*(2*price r k) :=
        mul_le_mul_of_nonneg_right num (mul_nonneg (by norm_num) (pp _ _))
      _ = _ := by ring
  rw [first]
  have all : (∑ j ∈ W, ∑ p ∈ L.filter (fun p => F p = j), bill d p) =
      ∑ p ∈ L, bill d p := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    rw [sum_ite_eq,if_pos (show F p ∈ W from range_fold d (col _ hp))]
  rw [← all]
  refine (sum_le_sum one).trans ?_
  rw [sum_const,nsmul_eq_mul,show W.card = k by simp [W]]
  exact le_of_eq (by ring)

end
end ARWeight

namespace ARWeight
open Finset ARMix ARCol ARArc
open scoped Classical
noncomputable section
variable {r k c : ℕ}

lemma small_price (hi : 2*k ≤ r ∧ r ≤ 2*k+1) (hr : 36 ≤ r) :
    28*(r:ℚ)^3*k*price r k ≤ 1 := by
  have t := anti_ramsey_partition_factorial_gap r hr
  rw [show r/2 = k by omega,show r-k+1 = r-(k-1) by omega] at t
  have hn : 28*r^3*k*scale r k^2 ≤ balanced r := t
  unfold price
  rw [← mul_div_assoc,div_le_one (show (0:ℚ) < balanced r by exact_mod_cast bp _)]
  exact_mod_cast hn

lemma shrink {B D : ℕ} {ε x : ℚ} (hi : 2*k ≤ r ∧ r ≤ 2*k+1) (hr : 36 ≤ r)
    (cut : ε*(B:ℚ) ≤ 2*(r:ℚ)^2*D) (q : x ≤ 14*k*ε*price r k) :
    r*x*(B:ℚ) ≤ D := by
  have z := pp r k
  calc
    _ ≤ (r:ℚ)*(14*k*ε*price r k)*B := by gcongr
    _ = (ε*B)*(14*r*k*price r k) := by ring
    _ ≤ (2*(r:ℚ)^2*D)*(14*r*k*price r k) := by gcongr
    _ = 28*(r:ℚ)^3*k*price r k*D := by ring
    _ ≤ 1*(D:ℚ) := mul_le_mul_of_nonneg_right (small_price hi hr) (by positivity)
    _ = _ := one_mul _

lemma all_colours (d : Data r c k) (hr : 36 ≤ r) :
    c ≤ (r-1).choose (r-k) + rainbow_zero_sum_free_number (r-k) := by
  obtain ⟨ht,s,se,hm⟩ := anti_ramsey_partition_missing d
  obtain ⟨P,pc,ex⟩ := anti_ramsey_partition_residual_layers s hm
  let I := (univ : Finset (Fin c)) \ P
  have v := bill_bound d P I (fun _ h => (mem_sdiff.mp h).2) _ ex
  have q := shrink d.size hr se v
  have cap := anti_ramsey_partition_cycle_end d.size d.lower d.R
    (fun i => ⟨card_pos.mpr (d.rank i).1,(d.rank i).2.1⟩) I ht q
  have eq : I.card + P.card = c := by
    unfold I
    rw [card_sdiff_add_card_eq_card (subset_univ P),card_univ,Fintype.card_fin]
  omega

end
end ARWeight

theorem anti_ramsey_partition_sharp_from_thirty_six (r : ℕ) (hr : 36 ≤ r) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  unfold anti_ramsey_partition_number
  let S := {c : ℕ | ∃ f : {s : Finset (Fin r) // s.Nonempty ∧ s ≠ Finset.univ} → Fin c,
    Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,csSup_empty]
    exact Nat.zero_le _
  refine csSup_le h ?_
  rintro c ⟨f,sur,hf⟩
  obtain ⟨g,R,rank,lo,flip,tri⟩ := anti_ramsey_partition_rank_data (by omega) f sur hf
  let d : ARMix.Data r c (r/2) := ⟨g,R,rank,lo,flip,tri,by omega,by omega⟩
  rw [show (r+1)/2 = r-r/2 by omega]
  exact ARWeight.all_colours d hr
