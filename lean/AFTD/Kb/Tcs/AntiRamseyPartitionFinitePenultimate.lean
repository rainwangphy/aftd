import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionShadowBound
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.GameTheoryEconomics.PersuasionLymSumLe

/-!
# anti_ramsey_partition_finite_penultimate

Topic: combinatorics   Node: 7d135babce0c

Provenance: helper lemma. OP-4114, arXiv:2612.30376 Question 6.1. Auxiliary estimate for the remaining odd orders. Uses minimum representatives and the collision method of Section 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026).

For minimum representatives on 2k+1 points with k at least 4, an intersecting family of chosen representatives of size k−1 has at most u members if the deficit of chosen k-sets from the size of a star is less than the colex lower shadow bound for u+1 sets of size k+2.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ARSmall.Data
open Finset
open scoped FinsetFamily
variable {r c k j a : ℕ}

abbrev aligned (A S : Block r) : Prop := A ⊆ S ∨ Disjoint A S

def properTraces (d : Data r c) (k : ℕ) (A : Block r) :=
  (d.layer k).filter fun S => ¬ aligned A S

-- Orient each cut towards x, then delete x. The resulting sets on r-2
-- points form an antichain on the two middle levels.
lemma trace_pair (d : Data r c) (hr : r = 2*k+1) {A : Block r} (ha : A.card = 2) :
    (d.properTraces k A).card ≤ (r-2).choose (k-1) := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ha
  have low := d.hr
  have inter := d.inter k (by omega) (by omega) (by omega)
  let P := d.properTraces k {x,y}
  let U : Block r := ({x,y} : Block r)ᶜ
  let side (S : Block r) := if x ∈ S then S else Sᶜ
  let g (S : Block r) := (side S).erase x
  have cu : U.card = r-2 := by
    unfold U
    rw [card_compl,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have inH {S} (h : S ∈ P) : S ∈ d.layer k := (mem_filter.mp h).1
  have has (S : Block r) : x ∈ side S := by
    by_cases h : x ∈ S <;> simp [side,h]
  have misses {S} (h : S ∈ P) : y ∉ side S := by
    have e := (mem_filter.mp h).2
    change ¬ aligned {x,y} S at e
    simp only [aligned,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left] at e
    by_cases hx : x ∈ S
    · simp only [side,if_pos hx]
      exact fun hy => e (.inl ⟨hx,hy⟩)
    simp only [side,if_neg hx,mem_compl]
    exact fun hy => e (.inr ⟨hx,hy⟩)
  have key {S T} (hs : S ∈ P) (ht : T ∈ P) (sub : g S ⊆ g T) : S = T := by
    have cs := (d.at_layer (inH hs)).1
    have ct := (d.at_layer (inH ht)).1
    have inc : side S ⊆ side T := by
      intro z hz
      by_cases e : z = x
      · subst z
        exact has T
      exact mem_of_mem_erase (sub (mem_erase.mpr ⟨e,hz⟩))
    unfold side at inc
    by_cases sx : x ∈ S
    · rw [if_pos sx] at inc
      by_cases tx : x ∈ T
      · rw [if_pos tx] at inc
        exact eq_of_subset_of_card_le inc (by omega)
      rw [if_neg tx] at inc
      exact (inter (inH hs) (inH ht)
        (disjoint_left.mpr fun _ hz => mem_compl.mp (inc hz))).elim
    rw [if_neg sx] at inc
    by_cases tx : x ∈ T
    · rw [if_pos tx] at inc
      have v := card_le_card inc
      rw [card_compl,Fintype.card_fin] at v
      omega
    rw [if_neg tx] at inc
    have eq := eq_of_subset_of_card_le inc (by rw [card_compl,card_compl,ct,cs])
    simpa only [compl_compl] using congrArg (fun B : Block r => Bᶜ) eq
  have inj : Set.InjOn g P := fun _ hs _ ht e => key hs ht e.le
  have anti : IsAntichain (· ⊆ ·) ((P.image g : Finset _) : Set (Block r)) := by
    intro s hs t ht hne sub
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact hne (congrArg g (key hS hT sub))
  have incl (s) (hs : s ∈ P.image g) : s ⊆ U := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    intro z hz
    obtain ⟨nx,hz⟩ := mem_erase.mp hz
    apply mem_compl.mpr
    intro h
    have zy := mem_singleton.mp ((mem_insert.mp h).resolve_left nx)
    exact misses hS (zy ▸ hz)
  have lym := persuasion_lym_sum_le U (P.image g) incl anti (fun _ => 1)
    ((r-2).choose (k-1)) (by
      intro s hs
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
      have cs := (d.at_layer (inH hS)).1
      unfold g
      rw [one_mul,cu,card_erase_of_mem (has S)]
      by_cases sx : x ∈ S
      · simp only [side,if_pos sx,cs,le_refl]
      simp only [side,if_neg sx,card_compl,Fintype.card_fin,cs]
      exact (Nat.choose_symm_of_eq_add (show r-2 = r-k-1 + (k-1) by omega)).le)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_image_of_injOn inj] at lym
  exact lym

-- Every proper trace on three points cuts exactly two of the three pairs.
lemma trace_triple (d : Data r c) (hr : r = 2*k+1) {A : Block r} (ha : A.card = 3) :
    (d.properTraces k A).card ≤ 3 * (r-2).choose (k-1) / 2 := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp ha
  have cut : 2 * (d.properTraces k {x,y,z}).card =
      (d.properTraces k {x,y}).card + (d.properTraces k {x,z}).card +
      (d.properTraces k {y,z}).card := by
    simp only [properTraces,card_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    simp only [aligned,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left]
    by_cases ex : x ∈ S <;> by_cases ey : y ∈ S <;> by_cases ez : z ∈ S <;>
      simp [ex,ey,ez]
  have b₁ := d.trace_pair hr (card_pair_eq_two_iff.mpr xy)
  have b₂ := d.trace_pair hr (card_pair_eq_two_iff.mpr xz)
  have b₃ := d.trace_pair hr (card_pair_eq_two_iff.mpr yz)
  omega

-- The j-sets lying in no selected k-set.
def uncovered (d : Data r c) (k j : ℕ) :=
  powersetCard j (univ : Block r) \ ∂^[k-j] (d.layer k)

lemma mem_uncovered (d : Data r c) (hj : j ≤ k) {S : Block r} :
    S ∈ d.uncovered k j ↔ S.card = j ∧ ∀ T ∈ d.layer k, ¬ S ⊆ T := by
  rw [uncovered,mem_sdiff,mem_powersetCard]
  constructor
  · rintro ⟨⟨_,cs⟩,out⟩
    refine ⟨cs,fun T ht sub => out (mem_shadow_iterate_iff_exists_mem_card_add.mpr
      ⟨T,ht,sub,?_⟩)⟩
    rw [(d.at_layer ht).1,cs]
    omega
  rintro ⟨cs,h⟩
  refine ⟨⟨subset_univ _,cs⟩,?_⟩
  intro m
  obtain ⟨T,ht,sub,_⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp m
  exact h T ht sub

lemma uncovered_card (d : Data r c) (hj : j ≤ k) :
    (d.uncovered k j).card = r.choose j - (∂^[k-j] (d.layer k)).card := by
  have sub : ∂^[k-j] (d.layer k) ⊆ powersetCard j (univ : Block r) := by
    intro S hs
    obtain ⟨T,ht,_,e⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hs
    rw [(d.at_layer ht).1] at e
    exact mem_powersetCard.mpr ⟨subset_univ _,by omega⟩
  rw [uncovered,card_sdiff_of_subset sub,card_powersetCard,card_univ,Fintype.card_fin]

lemma uncovered_bound (d : Data r c) (hj : j ≤ k) {n : ℕ} (hn : n ≤ (d.layer k).card) :
    (d.uncovered k j).card ≤ r.choose j - ARShadow.shIter r n k (k-j) := by
  have sz : (d.layer k : Set (Block r)).Sized k := fun _ h => (d.at_layer h).1
  rw [d.uncovered_card hj]
  exact Nat.sub_le_sub_left (anti_ramsey_partition_shadow_bound (k-j) sz hn) _

-- Below a selected T of size k, a set of another colour must leave
-- at least as many points as the rank of that colour.
lemma not_sub_of_rank (d : Data r c) (hk : k < r) {S T : Block r}
    (hs : S.Nonempty) (ht : T ∈ d.layer k) (hne : d.R (d.f S) ≠ T)
    (big : k < S.card + (d.R (d.f S)).card) : ¬ S ⊆ T := by
  intro sub
  obtain ⟨ct,rt⟩ := d.at_layer ht
  have diff : d.f T ≠ d.f S := fun h => hne (by rw [← h,rt])
  have strict : S.card < T.card :=
    card_lt_card ⟨sub,fun rev => diff (congrArg d.f (Subset.antisymm rev sub))⟩
  have cs := card_pos.mpr hs
  have eq := card_sdiff_of_subset sub
  have ne : (T \ S).Nonempty := card_pos.mp (by omega)
  have small := d.least (T \ S) ne (lt_univ (by omega))
  have un := union_sdiff_of_subset sub
  have col := d.tri S (T \ S) hs ne disjoint_sdiff_self_right
    (by rw [un]; exact lt_univ (by omega))
  rw [un] at col
  rcases col with e|e|e
  · rw [← e] at small
    omega
  · exact diff e
  rw [← e,rt] at small
  omega

def traceRead (d : Data r c) (a : ℕ) (C : Block r) : Block r × Block r :=
  if (d.R (d.f C)).card = a then d.decode C else (d.decode C).swap

-- The separator recovers the ordered pair of representatives. In the
-- disjoint case it cannot be contained in any selected k-set.
lemma trace_sep (d : Data r c) (hr : r = 2*k+1) (lo : 0 < a) (hi : a < k)
    {A T : Block r} (ha : A ∈ d.layer a) (ht : T ∈ d.layer k) (hit : aligned A T) :
    sep (A,T) ∈ powersetCard (k-a) (univ : Block r) ∪ d.uncovered k (k+1-a) ∧
      d.traceRead a (sep (A,T)) = (A,T) := by
  obtain ⟨ca,ra⟩ := d.at_layer ha
  obtain ⟨ct,rt⟩ := d.at_layer ht
  have na := card_pos.mp (show 0 < A.card by omega)
  have nt := card_pos.mp (show 0 < T.card by omega)
  have diff : d.f T ≠ d.f A := by
    intro e
    have eq := rt.symm.trans ((congrArg d.R e).trans ra)
    rw [eq] at ct
    omega
  by_cases sub : A ⊆ T
  · have cs : (T \ A).card = k-a := by rw [card_sdiff_of_subset sub,ct,ca]
    have ns := card_pos.mp (show 0 < (T \ A).card by omega)
    have un := union_sdiff_of_subset sub
    have col := d.tri A (T \ A) na ns disjoint_sdiff_self_right
      (by rw [un]; exact lt_univ (by omega))
    rw [un] at col
    have same : d.f (T \ A) = d.f A := by
      rcases col with e|e|e
      · exact e.symm
      · exact (diff e).elim
      have small := d.least _ ns (lt_univ (by omega))
      rw [← e,rt] at small
      omega
    simp only [sep,if_pos sub]
    refine ⟨mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _,cs⟩),?_⟩
    have first : (d.R (d.f (T \ A))).card = a := by rw [same,ra,ca]
    rw [traceRead,if_pos first,decode,same,ra,un,rt]
  have dj : Disjoint A T := hit.resolve_left sub
  have cu : (A ∪ T).card = a+k := by rw [card_union_of_disjoint dj,ca,ct]
  let C := (A ∪ T)ᶜ
  have cc : C.card = k+1-a := by
    unfold C
    rw [card_compl,Fintype.card_fin,cu]
    omega
  have nc := card_pos.mp (show 0 < C.card by omega)
  have col := (d.tri A T na nt dj (lt_univ (by omega))).resolve_left diff.symm
  have info : (d.R (d.f C) = A ∧ d.decode C = (A,T)) ∨
      (d.R (d.f C) = T ∧ d.decode C = (T,A)) := by
    rcases col with e|e
    · have q : d.R (d.f (A ∪ T)ᶜ) = A := by rw [d.flip,e,ra]
      exact .inl ⟨q,d.decode_disjoint rt dj q⟩
    have q : d.R (d.f (A ∪ T)ᶜ) = T := by rw [d.flip,e,rt]
    have h := d.decode_disjoint ra dj.symm (show d.R (d.f (T ∪ A)ᶜ) = T by
      rw [union_comm]; exact q)
    rw [union_comm T A] at h
    exact .inr ⟨q,h⟩
  simp only [sep,if_neg sub]
  refine ⟨mem_union_right _ ((d.mem_uncovered (show k+1-a ≤ k by omega)).mpr
    ⟨cc,?_⟩),?_⟩
  · intro Z hz sz
    have notZ : d.R (d.f C) ≠ Z := by
      intro eq
      obtain ⟨x,hx⟩ := nc
      have h : x ∈ d.R (d.f C) := by rw [eq]; exact sz hx
      apply mem_compl.mp hx
      rcases info with ⟨e,_⟩|⟨e,_⟩
      · rw [e] at h
        exact mem_union_left _ h
      rw [e] at h
      exact mem_union_right _ h
    have big : k < C.card + (d.R (d.f C)).card := by
      rcases info with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> omega
    exact d.not_sub_of_rank (show k < r by omega) nc hz notZ big sz
  change d.traceRead a C = (A,T)
  rcases info with ⟨e,h⟩|⟨e,h⟩
  · rw [traceRead,e,ca,if_pos rfl,h]
  rw [traceRead,e,ct,if_neg (by omega : k ≠ a),h,Prod.swap_prod_mk]

lemma trace_capacity (d : Data r c) (hr : r = 2*k+1) (lo : 0 < a) (hi : a < k)
    (b : ℕ) (cap : ∀ A ∈ d.layer a, (d.properTraces k A).card ≤ b) :
    (d.layer a).card * ((d.layer k).card - b) ≤
      r.choose (k-a) + (d.uncovered k (k+1-a)).card := by
  let D := (d.layer a ×ˢ d.layer k).filter fun z => aligned z.1 z.2
  let W := powersetCard (k-a) (univ : Block r)
  have lower : (d.layer a).card * ((d.layer k).card - b) ≤ D.card := by
    calc
      _ = ∑ _A ∈ d.layer a, ((d.layer k).card - b) := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ A ∈ d.layer a, ((d.layer k).filter (aligned A)).card := by
        refine sum_le_sum fun A ha => ?_
        have h := card_filter_add_card_filter_not (s := d.layer k) (aligned A)
        have t := cap A ha
        unfold properTraces at t
        exact Nat.sub_le_iff_le_add.mpr (h.ge.trans (Nat.add_le_add_left t _))
      _ = D.card := by simp only [D,card_filter,sum_product]
  have decode_all (z) (hz : z ∈ D) :
      sep z ∈ W ∪ d.uncovered k (k+1-a) ∧ d.traceRead a (sep z) = z := by
    obtain ⟨m,u⟩ := mem_filter.mp hz
    obtain ⟨ha,ht⟩ := mem_product.mp m
    exact d.trace_sep hr lo hi ha ht u
  have bound : D.card ≤ (W ∪ d.uncovered k (k+1-a)).card := by
    apply card_le_card_of_injOn sep
    · exact fun z hz => (decode_all z hz).1
    intro x hx y hy e
    exact (decode_all x hx).2.symm.trans
      ((congrArg (d.traceRead a) e).trans (decode_all y hy).2)
  have h := (lower.trans bound).trans (card_union_le _ _)
  unfold W at h
  rwa [card_powersetCard,card_univ,Fintype.card_fin] at h

lemma trace_pair_capacity (d : Data r c) (hr : r = 2*k+1) (hk : 2 < k) :
    (d.layer 2).card * ((d.layer k).card - (r-2).choose (k-1)) ≤
      r.choose (k-2) + (d.uncovered k (k+1-2)).card :=
  d.trace_capacity hr (show 0 < 2 by decide) hk _ fun _ ha => d.trace_pair hr (d.at_layer ha).1

lemma trace_triple_capacity (d : Data r c) (hr : r = 2*k+1) (hk : 3 < k) :
    (d.layer 3).card * ((d.layer k).card - 3 * (r-2).choose (k-1) / 2) ≤
      r.choose (k-3) + (d.uncovered k (k+1-3)).card :=
  d.trace_capacity hr (show 0 < 3 by decide) hk _ fun _ ha => d.trace_triple hr (d.at_layer ha).1

lemma trace_singleton_capacity (d : Data r c) (hr : r = 2*k+1) :
    ((d.layer 1).card + 1) * (d.layer k).card ≤ r.choose (k-1) + r.choose k := by
  have low := d.hr
  have h := d.trace_capacity hr (show 0 < 1 by decide) (by omega) 0 (by
    intro A ha
    obtain ⟨x,rfl⟩ := card_eq_one.mp (d.at_layer ha).1
    unfold properTraces
    refine (card_filter_eq_zero_iff.mpr ?_).le
    intro S _ bad
    apply bad
    by_cases hs : x ∈ S
    · exact Or.inl (singleton_subset_iff.mpr hs)
    exact Or.inr (disjoint_singleton_left.mpr hs))
  rw [Nat.sub_zero,show k+1-1 = k by omega,d.uncovered_card le_rfl,Nat.sub_self] at h
  change (d.layer 1).card * (d.layer k).card ≤
    r.choose (k-1) + (r.choose k - (d.layer k).card) at h
  have u := card_le_card (d.layer_subsets k)
  rw [card_powersetCard,card_univ,Fintype.card_fin] at u
  rw [Nat.add_mul,one_mul]
  omega

lemma trace_singleton_points (d : Data r c) : (d.layer 1).card ≤ r := by
  have h := card_le_card (d.layer_subsets 1)
  rwa [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right] at h

end ARSmall.Data

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ARSmall.Data
open Finset
open scoped FinsetFamily
variable {r c k n u : ℕ} (d : Data r c)

def holes (k : ℕ) :=
  (powersetCard k (univ : Block r)).filter fun S =>
    S ∉ d.layer k ∧ ∀ T ∈ d.layer k, ¬Disjoint S T

lemma mem_holes {S : Block r} : S ∈ d.holes k ↔
    S.card = k ∧ S ∉ d.layer k ∧ ∀ T ∈ d.layer k, ¬Disjoint S T := by
  simp [holes,mem_powersetCard]

lemma layer_inj : Function.Injective d.R :=
  Function.LeftInverse.injective (g := d.f) (fun i => (d.rank i).2.2)

lemma sum_eq (hr : r = 2*k+1) : ∑ a ∈ Icc 1 k, (d.layer a).card = c := by
  have h (i) (_ : i ∈ (univ : Finset (Fin c))) : (d.R i).card ∈ Icc 1 k := by
    have l := card_pos.mpr (d.rank i).1
    have u := (d.rank i).2.1
    apply mem_Icc.mpr
    omega
  simp_rw [layer,card_image_of_injective _ d.layer_inj]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => (d.R i).card),filter_true_of_mem h,
    card_univ,Fintype.card_fin]

lemma holes_cap (hr : r = 2*k+1) (hn : n ≤ (d.layer k).card) :
    (d.holes k).card ≤ r.choose k - n - ARShadow.sh r n (k+1) := by
  have hr' := d.hr
  let H := d.layer k
  let G := ∂ Hᶜˢ
  have hu : (Hᶜˢ : Set (Block r)).Sized (k+1) := by
    intro S h
    have z := (d.at_layer (mem_compls.mp h)).1
    rw [card_compl,Fintype.card_fin] at z
    omega
  have cnt := ARShadow.sh_le hu (show n ≤ (Hᶜˢ).card by rw [card_compls]; exact hn)
  have sz : (G : Set (Block r)).Sized k := by simpa only [Nat.add_sub_cancel] using hu.shadow
  have hit (S : Block r) (hs : S ∈ G) : ∃ T ∈ H, Disjoint S T := by
    obtain ⟨P,hP,sub,_⟩ := mem_shadow_iff_exists_sdiff.mp hs
    exact ⟨Pᶜ,mem_compls.mp hP,disjoint_compl_right.mono_left sub⟩
  have d₁ : Disjoint H G := by
    refine disjoint_left.mpr fun S hs h => ?_
    obtain ⟨T,ht,dj⟩ := hit S h
    exact d.inter k (by omega) (by omega) (by omega) hs ht dj
  have d₂ : Disjoint (d.holes k) (H ∪ G) := by
    refine disjoint_left.mpr fun S hs h => ?_
    obtain ⟨_,nh,meet⟩ := d.mem_holes.mp hs
    obtain ⟨T,ht,dj⟩ := hit S ((mem_union.mp h).resolve_left nh)
    exact meet T ht dj
  have sub : d.holes k ∪ (H ∪ G) ⊆ powersetCard k (univ : Block r) := by
    intro S hs
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rcases mem_union.mp hs with h|h
    · exact (d.mem_holes.mp h).1
    exact (mem_union.mp h).elim (fun e => (d.at_layer e).1) (fun e => sz e)
  have a := card_le_card sub
  rw [card_union_of_disjoint d₂,card_union_of_disjoint d₁,card_powersetCard,
    card_univ,Fintype.card_fin] at a
  change n ≤ H.card at hn
  change ARShadow.sh r n (k+1) ≤ G.card at cnt
  omega

lemma high_hole (hr : r = 2*k+1) {A S : Block r} (ha : A.Nonempty) (hi : A.card < k)
    (rank : (k+1)/2 < (d.R (d.f A)).card) (inc : A ⊆ S) (cs : S.card = k) :
    S ∈ d.holes k := by
  have small := d.least A ha (lt_univ (by omega))
  have ne := card_pos.mpr ha
  refine d.mem_holes.mpr ⟨cs,fun hs => d.not_sub_of_rank (by omega) ha hs
    (fun e => by rw [e] at small; omega) (by omega) inc,?_⟩
  intro T ht dj
  have sub : A ⊆ Tᶜ := fun x h => mem_compl.mpr (disjoint_left.mp dj (inc h))
  have ct := (d.at_layer ht).1
  have top : (d.R (d.f Tᶜ)).card = k := by rw [d.flip,(d.at_layer ht).2,ct]
  have tc : Tᶜ.card = k+1 := by rw [card_compl,Fintype.card_fin,ct]; omega
  have cd := card_sdiff_of_subset sub
  have nd : (Tᶜ \ A).Nonempty := card_pos.mp (by omega)
  have low := d.least (Tᶜ \ A) nd (lt_univ (by omega))
  have e := union_sdiff_of_subset sub
  have t := d.tri A (Tᶜ \ A) ha nd disjoint_sdiff_self_right
    (by rw [e]; exact lt_univ (by omega))
  rw [e] at t
  rcases t with t|t|t
  · rw [← t] at low
    omega
  · rw [t] at top
    omega
  rw [← t] at low
  omega

def nextLayer (k : ℕ) (F : Finset (Block r)) :=
  (powersetCard k (univ : Block r)).filter fun S => ∃ A ∈ F, A ⊆ S

lemma extend_cap (hr : r = 2*k+1) (hk : 1 ≤ k) {F : Finset (Block r)}
    (fs : (F : Set (Block r)).Sized (k-1))
    (test : (nextLayer k F).card < ARShadow.sh r (u+1) (k+2)) : F.card ≤ u := by
  have size : (Fᶜˢ : Set (Block r)).Sized (k+2) := by
    intro S h
    have a := fs (mem_compls.mp h)
    rw [card_compl,Fintype.card_fin] at a
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  have sub : (∂ Fᶜˢ)ᶜˢ ⊆ nextLayer k F := by
    intro S h
    have sh : Sᶜ ∈ ∂ Fᶜˢ := mem_compls.mp h
    have e := size.shadow sh
    rw [card_compl,Fintype.card_fin] at e
    obtain ⟨P,hP,ss,_⟩ := mem_shadow_iff_exists_sdiff.mp sh
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,Pᶜ,mem_compls.mp hP,?_⟩
    intro x hx
    by_contra he
    exact mem_compl.mp hx (ss (mem_compl.mpr he))
  have a := card_le_card sub
  rw [card_compls] at a
  rw [← card_compls F]
  exact ARShadow.card_le_of_shadow size a test

lemma reach_all (_hk : 1 ≤ k) (lim : k ≤ r/2) (H : Finset (Block r))
    (anti : IsAntichain (· ⊆ ·) (H : Set (Block r))) (hs : ∀ s ∈ H, s.card ≤ k) :
    ∃ Y : Finset (Block r), H.card ≤ Y.card ∧ (Y : Set (Block r)).Sized k ∧
      ∀ t ∈ Y, ∃ s ∈ H, s ⊆ t := by
  classical
  let K := powersetCard k (univ : Block r)
  let Y := K.filter fun t => ∃ s ∈ H, s ⊆ t
  let J := K \ Y
  have ys : Y ⊆ K := filter_subset _ _
  have y {t : Block r} (ht : t ∈ K) : t.card = k := (mem_powersetCard.mp ht).2
  have into (t : Block r) (ht : t ∈ Y) : ∃ s ∈ H, s ⊆ t := (mem_filter.mp ht).2
  refine ⟨Y,?_,fun t ht => y (ys ht),into⟩
  · have j {t : Block r} (ht : t ∈ J) := y (mem_sdiff.mp ht).1
    have apart {s t : Block r} (h : s ∈ H) (ht : t ∈ J) (sub : s ⊆ t) : False :=
      (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,s,h,sub⟩)
    have disj : Disjoint H J := disjoint_left.mpr fun _ h ht => apart h ht (Subset.refl _)
    have all : IsAntichain (· ⊆ ·) ((H ∪ J : Finset _) : Set (Block r)) := by
      intro s a t b ne sub
      rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
      · exact anti a b ne sub
      · exact apart a b sub
      · exact ne (eq_of_subset_of_card_le sub ((hs t b).trans (j a).ge))
      exact ne (eq_of_subset_of_card_le sub ((j b).trans (j a).symm).le)
    have le := persuasion_lym_sum_le (univ : Block r) (H ∪ J)
      (fun _ _ => subset_univ _) all (fun _ => 1) (r.choose k) (by
        intro s h
        rw [card_univ,Fintype.card_fin,one_mul]
        have b : s.card ≤ k := (mem_union.mp h).elim (hs s) (fun h' => (j h').le)
        have mono : ∀ i ≤ k, r.choose i ≤ r.choose k := by
          intro i hi
          induction hi using Nat.decreasingInduction with
          | self => exact le_rfl
          | of_succ i hi ih =>
            exact (Nat.choose_le_succ_of_lt_half_left (show i < r/2 by omega)).trans ih
        exact mono _ b)
    have count : J.card + Y.card = r.choose k := by
      have eq : J.card + Y.card = K.card := card_sdiff_add_card_eq_card ys
      simpa [K,card_powersetCard] using eq
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_union_of_disjoint disj] at le
    omega

lemma high_cap (hr : r = 2*k+1)
    (test : (d.holes k).card < ARShadow.sh r (u+1) (k+2)) :
    ∑ a ∈ Icc ((k+1)/2+1) (k-1), (d.layer a).card ≤ u := by
  have hk := d.hr
  let J := Icc ((k+1)/2+1) (k-1)
  let I := (univ : Finset (Fin c)).filter (fun i => (d.R i).card ∈ J)
  let F := I.image d.R
  have eq : ∑ a ∈ J, (d.layer a).card = F.card := by
    simp_rw [layer,card_image_of_injective _ d.layer_inj]
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => (d.R i).card)]
    exact (card_image_of_injective _ d.layer_inj).symm
  have data {A : Block r} (ha : A ∈ F) :
      ((k+1)/2+1 ≤ A.card ∧ A.card ≤ k-1) ∧ d.R (d.f A) = A := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    exact ⟨mem_Icc.mp (mem_filter.mp h).2,by rw [(d.rank i).2.2]⟩
  have anti : IsAntichain (· ⊆ ·) (F : Set (Block r)) := by
    intro A ha B hb ne
    obtain ⟨⟨la,ua⟩,ea⟩ := data ha
    obtain ⟨⟨lb,ub⟩,eb⟩ := data hb
    have b : B ∈ d.layer B.card :=
      mem_image.mpr ⟨d.f B,mem_filter.mpr ⟨mem_univ _,by rw [eb]⟩,eb⟩
    exact d.not_sub_of_rank (by omega) (card_pos.mp (by omega)) b
      (by rw [ea]; exact ne) (by rw [ea]; omega)
  obtain ⟨Y,cap,ys,up⟩ := reach_all (k := k-1) (by omega) (by omega)
    F anti (fun _ h => (data h).1.2)
  refine eq.le.trans (cap.trans (extend_cap hr (by omega) ys
    (lt_of_le_of_lt (card_le_card ?_) test)))
  intro S hs
  obtain ⟨h,T,ht,sub⟩ := mem_filter.mp hs
  obtain ⟨A,ha,inc⟩ := up T ht
  obtain ⟨⟨la,ua⟩,ea⟩ := data ha
  exact d.high_hole hr (card_pos.mp (by omega)) (by omega) (by rw [ea]; omega)
    (inc.trans sub) (mem_powersetCard.mp h).2

lemma penult_cap (hr : r = 2*k+1) (hk : 4 ≤ k) {F : Finset (Block r)}
    (sub : F ⊆ d.layer (k-1)) (inter : (F : Set (Block r)).Intersecting)
    (test : (r-1).choose (k+1) - (d.layer k).card < ARShadow.sh r (u+1) (k+2)) :
    F.card ≤ u := by
  let Y := nextLayer k F
  have hs (S : Block r) (h : S ∈ Y) : S.card = k :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have hit (S : Block r) (h : S ∈ Y) : S ∈ d.holes k := by
    obtain ⟨_,A,ha,t⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := d.at_layer (sub ha)
    exact d.high_hole hr (card_pos.mp (by omega)) (by omega) (by rw [b]; omega) t (hs S h)
  have all : ((d.layer k ∪ Y : Finset _) : Set (Block r)).Intersecting := by
    intro S h T t dj
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp t with t|t
    · exact d.inter k (by omega) (by omega) (by omega) h t dj
    · exact (d.mem_holes.mp (hit T t)).2.2 S h dj.symm
    · exact (d.mem_holes.mp (hit S h)).2.2 T t dj
    obtain ⟨_,A,ha,i⟩ := mem_filter.mp h
    obtain ⟨_,B,hb,j⟩ := mem_filter.mp t
    exact inter ha hb (dj.mono i j)
  have size : ((d.layer k ∪ Y : Finset _) : Set (Block r)).Sized k :=
    fun S h => (mem_union.mp h).elim (fun t => (d.at_layer t).1) (hs S)
  have dj : Disjoint (d.layer k) Y := disjoint_left.mpr fun S h t =>
    (d.mem_holes.mp (hit S t)).2.1 h
  have cap := erdos_ko_rado all size (by omega)
  rw [card_union_of_disjoint dj,Nat.choose_symm_of_eq_add (show r-1=k-1+(k+1) by omega)] at cap
  exact extend_cap hr (by omega) (fun A ha => (d.at_layer (sub ha)).1)
    (lt_of_le_of_lt (show Y.card ≤ (r-1).choose (k+1) - (d.layer k).card by omega) test)

end ARSmall.Data

theorem anti_ramsey_partition_finite_penultimate {r c k u : ℕ} (d : ARSmall.Data r c)
    (hr : r = 2*k+1) (hk : 4 ≤ k) {F : Finset (Finset (Fin r))}
    (sub : F ⊆ d.layer (k-1)) (inter : (F : Set (Finset (Fin r))).Intersecting)
    (test : (r-1).choose (k+1) - (d.layer k).card < ARShadow.sh r (u+1) (k+2)) :
    F.card ≤ u := by
  exact d.penult_cap hr hk sub inter test
