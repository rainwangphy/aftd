import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrPooledReserve

/-!
# ejr_no_early_core_with_pooled_reserve

Topic: social_choice   Node: 61b317105d0d

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:2302.01989 Proposition 8, ejr_completion_from_pooled_reserve and ejr_pooled_reserve_trap. Experiments 83611 and 83617 tested choices for two deadlines. The ordered pairs construction is in experiment 83645.

There is a finite approval profile with 132 voters on which an EJR committee of size 7 is contained in an EJR committee of size 132000. Yet every set W of at most seven candidates that gives at least one approved winner to some member of each 1-cohesive group at size 7 fails the pooled reserve condition at 132000. That condition asks for nonnegative rational credits totaling at most 132000 minus the size of W such that, for every positive r and every r-cohesive group at size 132000 all of whose members approve fewer than r winners in W, the sum of each member’s credit divided by their remaining deficit to r is at least one.
-/

noncomputable section
open Finset
namespace EJRFresh
private abbrev Pt := Fin 12
private abbrev V := Fin 132
private abbrev C := (Pt × Fin 22000) ⊕ Finset Pt
private abbrev M := Fintype.card C
private abbrev Seat := Fin M
private def seat : C ≃ Seat := Fintype.equivFin C
private def edge : V ≃ ↥((univ : Finset Pt).offDiag) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,offDiag_card,card_univ,Fintype.card_fin])).symm
private def ends (v : V) : Finset Pt := {(edge v).val.1, (edge v).val.2}
private def star (i : Pt) := univ.filter fun v => i ∈ ends v
private def inside (S : Finset Pt) := univ.filter fun v => ends v ⊆ S
private def supp (c : Seat) : Finset V :=
  Sum.elim (fun z : Pt × Fin 22000 => star z.1) (fun S : Finset Pt => if S.card = 5 then inside S else ∅) (seat.symm c)
private def A (v : V) : Finset Seat := univ.filter fun c => v ∈ supp c
private def hits (W : Finset Seat) (v : V) := (A v ∩ W).card

private lemma ends_size (v : V) : (ends v).card = 2 := by
  have ne := (mem_offDiag.mp (edge v).property).2.2
  simp [ends, ne]

private lemma inside_size (S : Finset Pt) : (inside S).card = S.card*S.card - S.card := by
  rw [← offDiag_card]
  apply card_bij (fun v _ => (edge v).val)
  · intro v hv
    have inc := (mem_filter.mp hv).2
    exact mem_offDiag.mpr ⟨inc (by simp [ends]), inc (by simp [ends]),
      (mem_offDiag.mp (edge v).property).2.2⟩
  · exact fun a _ b _ eq => edge.injective (Subtype.ext eq)
  · intro z hz
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hz
    let w : ↥((univ : Finset Pt).offDiag) :=
      ⟨z,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩⟩
    refine ⟨edge.symm w,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [ends,Equiv.apply_symm_apply]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [Equiv.apply_symm_apply]

private lemma star_size (i : Pt) : (star i).card = 22 := by
  have eq : star i = univ \ inside (univ.erase i) := by
    ext v
    rw [star,mem_filter,mem_sdiff,inside,mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro hi h
      exact (mem_erase.mp (h hi)).1 rfl
    · intro h
      by_contra no
      apply h
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact no hj
  rw [eq,card_sdiff_of_subset (subset_univ _),inside_size,card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] <;> decide

private lemma memA (v : V) (c : Seat) : c ∈ A v ↔ v ∈ supp c := by simp [A]

private lemma base (v : V) (i : Pt) (j : Fin 22000) :
    seat (.inl (i,j)) ∈ A v ↔ i ∈ ends v := by simp [memA,supp,star]

private lemma extra (v : V) (S : Finset Pt) (hs : S.card = 5) :
    seat (.inr S) ∈ A v ↔ ends v ⊆ S := by simp [memA,supp,hs,inside]

private lemma tall (i : Pt) (G : Finset V) (h : G ⊆ star i) :
    22000 ≤ (univ.filter fun c => ∀ v ∈ G, c ∈ A v).card := by
  let f := fun j : Fin 22000 => seat (.inl (i,j))
  have inj : Function.Injective f := by
    intro j k eq
    exact congrArg Prod.snd (Sum.inl.inj (seat.injective eq))
  have sub : univ.image f ⊆ (univ.filter fun c => ∀ v ∈ G, c ∈ A v) := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _, fun v hv => (base v i j).mpr (mem_filter.mp (h hv)).2⟩
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using card_le_card sub
end EJRFresh

namespace EJRFresh
open Finset

private lemma loss_extra (S : Finset Pt) : (supp (seat (.inr S))).card ≤ 20 := by
  simp only [supp, Equiv.symm_apply_apply, Sum.elim_inr]
  by_cases hs : S.card = 5
  · rw [if_pos hs, inside_size, hs]
    <;> decide
  · rw [if_neg hs, card_empty]
    exact Nat.zero_le _

private lemma loss_degree (c : Seat) : (supp c).card ≤ 22 := by
  obtain ⟨x,rfl⟩ := seat.surjective c
  rcases x with ⟨i,j⟩ | S
  · simp only [supp, Equiv.symm_apply_apply, Sum.elim_inl, star_size, le_refl]
  · exact (loss_extra S).trans (by decide)

private lemma loss_count (W : Finset Seat) :
    (∑ v, hits W v) = ∑ c ∈ W, (supp c).card := by
  have row (v : V) : hits W v = ∑ c ∈ W, if v ∈ supp c then 1 else (0 : ℕ) := by
    have eq : A v ∩ W = W.filter (fun c => v ∈ supp c) := by
      ext c
      rw [mem_inter, mem_filter, memA, and_comm]
    rw [hits,eq,card_filter]
  have column (c : Seat) :
      (∑ v : V, if v ∈ supp c then 1 else (0 : ℕ)) = (supp c).card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => column c

private lemma loss (W : Finset Seat) (hw : W.card ≤ 7)
    (jr : ∀ G, is_ejr_cohesive_group A 7 1 G → ∃ i ∈ G, 1 ≤ hits W i) :
    (∑ v, hits W v) + 2 ≤ 22*W.card := by
  let point : Seat → Pt := fun c =>
    Sum.elim (fun z : Pt × Fin 22000 => z.1) (fun _ : Finset Pt => 0) (seat.symm c)
  have room : 5 ≤ ((univ : Finset Pt) \ W.image point).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have bound : (W.image point).card ≤ 7 := card_image_le.trans hw
    omega
  obtain ⟨S,avoid,sz⟩ := exists_subset_card_eq room
  have co : is_ejr_cohesive_group A 7 1 (inside S) := by
    constructor
    · rw [inside_size,sz]
      <;> decide
    · apply card_pos.mpr
      refine ⟨seat (.inr S),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro v hv
      exact (extra v S sz).mpr (mem_filter.mp hv).2
  obtain ⟨v,hv,hit⟩ := jr (inside S) co
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A v ∩ W).card from hit)
  obtain ⟨ca,cw⟩ := mem_inter.mp hc
  have small : (supp c).card ≤ 20 := by
    obtain ⟨x,rfl⟩ := seat.surjective c
    rcases x with ⟨i,j⟩ | T
    · have ins : i ∈ S := (mem_filter.mp hv).2 ((base v i j).mp ca)
      have also : i ∈ W.image point := mem_image.mpr
        ⟨seat (.inl (i,j)),cw,by simp only [point, Equiv.symm_apply_apply, Sum.elim_inl]⟩
      exact False.elim ((mem_sdiff.mp (avoid ins)).2 also)
    · exact loss_extra T
  have rest : (∑ u ∈ W.erase c, (supp u).card) ≤ ∑ _u ∈ W.erase c, (22 : ℕ) :=
    sum_le_sum fun u _ => loss_degree u
  calc
    _ = (∑ u ∈ W.erase c, (supp u).card) + ((supp c).card + 2) := by
      rw [loss_count,← sum_erase_add W (fun u => (supp u).card) cw,Nat.add_assoc]
    _ ≤ (∑ _u ∈ W.erase c, (22 : ℕ)) + 22 := Nat.add_le_add rest (by omega)
    _ = 22*W.card := by
      rw [sum_erase_add W (fun _ => (22 : ℕ)) cw,sum_const,smul_eq_mul,Nat.mul_comm]

end EJRFresh

namespace EJRFresh
open Finset

-- A singleton claim controls the error caused by the varying denominators.
private lemma linearCredit (q u : ℚ) (u0 : 0 ≤ u) (u7 : u ≤ 7)
    (hq : 1000 - u ≤ q) :
    q / (22000 - u) ≤ 1/22 + (q - 1000 + (5/109)*u) / 21993 := by
  have hd : 0 < 22000 - u := by linarith
  have hn := mul_nonneg (sub_nonneg.mpr u7) (sub_nonneg.mpr hq)
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith [sq_nonneg u]

private lemma eachTwice (f : V → ℚ) :
    (∑ i, ∑ v ∈ star i, f v) = 2 * ∑ v, f v := by
  simp only [star, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro v _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ends_size,
    nsmul_eq_mul, Nat.cast_ofNat]

private lemma lower (W : Finset Seat) (hw : W.card ≤ 7) (safe : ejr_pooled_reserve A W 132000) :
    109*W.card ≤ 5*(∑ v, hits W v) := by
  obtain ⟨q,_,budget,cover⟩ := safe
  have ub (v : V) : hits W v ≤ 7 :=
    (card_le_card (inter_subset_right (s₁ := A v) (s₂ := W))).trans hw
  have uq (v : V) : (hits W v : ℚ) ≤ 7 := by exact_mod_cast ub v
  have single (v : V) : (1000 : ℚ) - hits W v ≤ q v := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (ends v).card by rw [ends_size] <;> decide)
    have sub : ({v} : Finset V) ⊆ star i :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have gc : is_ejr_cohesive_group A 132000 1000 {v} := by
      refine ⟨?_, (show 1000 ≤ 22000 by decide).trans (tall i _ sub)⟩
      rw [card_singleton] <;> decide
    have hs := cover 1000 (by decide) {v} gc
      (fun w _ => (ub w).trans_lt (show 7 < 1000 by decide))
    change 1 ≤ ∑ w ∈ ({v} : Finset V), q w / ((1000 - hits W w : ℕ) : ℚ) at hs
    rw [sum_singleton, Nat.cast_sub ((ub v).trans (show 7 ≤ 1000 by decide)),
      Nat.cast_ofNat] at hs
    have hd : (0 : ℚ) < 1000 - hits W v := by linarith only [uq v]
    rw [le_div_iff₀ hd, one_mul] at hs
    exact hs
  let f : V → ℚ := fun v => q v - 1000 + (5/109)*(hits W v : ℚ)
  have per (v : V) :
      q v / ((22000 - hits W v : ℕ) : ℚ) ≤ 1/22 + f v / 21993 := by
    rw [Nat.cast_sub ((ub v).trans (show 7 ≤ 22000 by decide)), Nat.cast_ofNat]
    exact linearCredit (q v) (hits W v) (Nat.cast_nonneg _) (uq v) (single v)
  have perStar (i : Pt) : 0 ≤ ∑ v ∈ star i, f v := by
    have gc : is_ejr_cohesive_group A 132000 22000 (star i) := by
      refine ⟨?_, tall i _ (by exact Subset.rfl)⟩
      rw [star_size] <;> decide
    have hc := cover 22000 (by decide) (star i) gc
      (fun v _ => (ub v).trans_lt (show 7 < 22000 by decide))
    have hs : (1 : ℚ) ≤ ∑ v ∈ star i, (1/22 + f v / 21993) :=
      hc.trans (sum_le_sum fun v _ => per v)
    rw [sum_add_distrib, sum_const, star_size, nsmul_eq_mul, ← sum_div] at hs
    norm_num at hs
    linarith only [hs]
  have allStars : 0 ≤ ∑ i, ∑ v ∈ star i, f v := sum_nonneg fun i _ => perStar i
  rw [eachTwice] at allStars
  have total : 0 ≤ ∑ v, f v := by linarith only [allStars]
  dsimp only [f] at total
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at total
  simp only [Nat.cast_ofNat] at total budget
  have result : ((109 * W.card : ℕ) : ℚ) ≤ ((5 * (∑ v, hits W v) : ℕ) : ℚ) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
    linarith only [total,budget]
  exact_mod_cast result

end EJRFresh

namespace EJRFresh
open Finset
private def lefts : Finset Pt := univ.filter fun i => i.val < 6
private def right : Finset Pt := univ \ lefts
private def five : Finset Pt := right.erase 11
private def addSeat := seat (.inr five)
private def first (i : Pt) := seat (.inl (i,0))
private def U := insert addSeat (lefts.image first)
private def half : Finset (Fin 22000) := univ.filter fun j => j.val < 11000
private def tag (z : Pt × Fin 22000) := seat (.inl z)
private def lateBase := ((univ ×ˢ half).erase ((6 : Pt),0)).image tag
private def L := insert addSeat lateBase

private lemma fiveSize : five.card = 5 := by decide
private lemma rightSize : right.card = 6 := by decide
private lemma subfive : five ⊆ right := erase_subset _ _
private lemma smallG {k r : ℕ} {G : Finset V} (hr : 1 ≤ r) (co : is_ejr_cohesive_group A k r G) :
    G.card ≤ 22 := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ.filter fun c => ∀ v ∈ G, c ∈ A v).card from hr.trans co.2)
  exact (card_le_card (show G ⊆ supp c from
    fun v hv => (memA v c).mp ((mem_filter.mp hc).2 v hv))).trans (loss_degree c)
end EJRFresh

namespace EJRFresh
open Finset

private lemma initial : is_ejr_committee A 7 U := by
  constructor
  · have inj : Function.Injective first := by
      intro i j eq
      unfold first at eq
      exact congrArg Prod.fst (Sum.inl.inj (seat.injective eq))
    have out : addSeat ∉ lefts.image first := by
      intro h
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      unfold first addSeat at eq
      cases seat.injective eq
    rw [U,card_insert_of_notMem out,card_image_of_injective _ inj]
    <;> decide
  intro r hr G co
  have upper := smallG hr co
  have quota : r*132 ≤ G.card*7 := co.1
  have one : r = 1 := by omega
  subst r
  by_contra bad
  have miss (v : V) (hv : v ∈ G) (c : Seat) (ca : c ∈ A v) (cu : c ∈ U) : False :=
    bad ⟨v,hv,card_pos.mpr ⟨c,mem_inter.mpr ⟨ca,cu⟩⟩⟩
  have low : G ⊆ inside right \ inside five := by
    intro v hv
    apply mem_sdiff.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro left
      exact miss v hv (first i) ((base v i 0).mpr hi)
        (mem_insert_of_mem (mem_image.mpr ⟨i,left,rfl⟩))
    · intro inFive
      exact miss v hv addSeat ((extra v five fiveSize).mpr (mem_filter.mp inFive).2)
        (mem_insert_self _ _)
  have sub : inside five ⊆ inside right := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    exact subfive ((mem_filter.mp hv).2 hi)
  have few := card_le_card low
  rw [card_sdiff_of_subset sub,inside_size,inside_size,rightSize,fiveSize] at few
  omega

private lemma subset : U ⊆ L := by
  intro c hc
  unfold U at hc
  unfold L lateBase
  rcases mem_insert.mp hc with rfl | hc
  · exact mem_insert_self _ _
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨(i,0),?_,rfl⟩
  apply mem_erase.mpr
  constructor
  · intro eq
    have val : i.val < 6 := (mem_filter.mp hi).2
    have same : i = (6 : Pt) := congrArg Prod.fst eq
    rw [same] at val
    exact (by decide : ¬ (6 : Pt).val < 6) val
  · exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by change (0 : Fin 22000).val < 11000; decide⟩⟩

end EJRFresh

namespace EJRFresh
open Finset

private def lateTags (S : Finset Pt) : Finset Seat :=
  ((S ×ˢ half).erase ((6 : Pt),0)).image tag

private lemma lateTagInj : Function.Injective tag := by
  intro a b hab
  have he : (Sum.inl a : C) = Sum.inl b := seat.injective hab
  exact Sum.inl.inj he

private lemma lateNoExtra (S : Finset Pt) : addSeat ∉ lateTags S := by
  intro h
  obtain ⟨z,_,he⟩ := mem_image.mp h
  have bad : (Sum.inl z : C) = Sum.inr five := seat.injective he
  cases bad

private lemma lateTagsSize (S : Finset Pt) :
    (lateTags S).card = if 6 ∈ S then S.card * 11000 - 1 else S.card * 11000 := by
  have hs : half.card = 11000 := by
    rw [half, Fin.card_filter_val_lt] <;> decide
  have hz : (0 : Fin 22000) ∈ half :=
    mem_filter.mpr ⟨mem_univ _, show (0 : Fin 22000).val < 11000 by decide⟩
  rw [lateTags, card_image_of_injective _ lateTagInj, card_erase_eq_ite, card_product, hs]
  simp only [mem_product, hz, and_true]

private lemma lateCount : L.card = 132000 := by
  change (insert addSeat (lateTags univ)).card = 132000
  rw [card_insert_of_notMem (lateNoExtra _), lateTagsSize, if_pos (mem_univ _),
    card_univ, Fintype.card_fin] <;> decide

private lemma lateTagsSub (v : V) : lateTags (ends v) ⊆ A v ∩ L := by
  intro c hc
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
  obtain ⟨ne,hp⟩ := mem_erase.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  refine mem_inter.mpr ⟨(base v i j).mpr hi, mem_insert.mpr (Or.inr ?_)⟩
  exact mem_image.mpr ⟨(i,j),mem_erase.mpr ⟨ne,mem_product.mpr ⟨mem_univ _,hj⟩⟩,rfl⟩

private lemma lateMinimum (v : V) : 21999 ≤ (A v ∩ L).card := by
  have hb := card_le_card (lateTagsSub v)
  rw [lateTagsSize, ends_size] at hb
  split_ifs at hb <;> omega

private lemma lateDeficit (v : V) (hv : (A v ∩ L).card < 22000) :
    6 ∈ ends v ∧ ¬ ends v ⊆ five := by
  have h6 : 6 ∈ ends v := by
    by_contra h6
    have hb := card_le_card (lateTagsSub v)
    rw [lateTagsSize, ends_size, if_neg h6] at hb
    omega
  refine ⟨h6, ?_⟩
  intro hf
  have hAdd : addSeat ∈ A v ∩ L :=
    mem_inter.mpr ⟨(extra v five fiveSize).mpr hf, mem_insert_self ..⟩
  have hb := card_le_card (insert_subset hAdd (lateTagsSub v))
  rw [card_insert_of_notMem (lateNoExtra _), lateTagsSize, ends_size, if_pos h6] at hb
  omega

private lemma later : is_ejr_committee A 132000 L := by
  refine ⟨lateCount,?_⟩
  intro r hr G co
  by_contra none
  have short (v : V) (hv : v ∈ G) : (A v ∩ L).card < r :=
    lt_of_not_ge fun h => none ⟨v,hv,h⟩
  have mass : r * 132 ≤ G.card * 132000 := co.1
  have cap := smallG hr co
  have maxR : r ≤ 22000 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
  have low := lateMinimum v
  have high := short v hv
  have full : G.card = 22 := by omega
  have sub : G ⊆ star 6 := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (lateDeficit w ((short w hw).trans_le maxR)).1⟩
  have geq : G = star 6 :=
    eq_of_subset_of_card_le sub (by rw [full,star_size] <;> exact le_rfl)
  let p : ↥((univ : Finset Pt).offDiag) :=
    ⟨(6,7), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, by decide⟩⟩
  have ep : ends (edge.symm p) = {6,7} := by
    rw [ends, Equiv.apply_symm_apply] <;> rfl
  have hp : edge.symm p ∈ G := by
    rw [geq, star, mem_filter, ep]
    exact ⟨mem_univ _, by decide⟩
  apply (lateDeficit _ ((short _ hp).trans_le maxR)).2
  rw [ep] <;> decide

end EJRFresh

end

open Finset EJRFresh in

theorem ejr_no_early_core_with_pooled_reserve :
    ∃ (m : ℕ) (B : Fin 132 → Finset (Fin m)),
      (∃ U L, is_ejr_committee B 7 U ∧ is_ejr_committee B 132000 L ∧ U ⊆ L) ∧
      ∀ W : Finset (Fin m), W.card ≤ 7 →
        (∀ G, is_ejr_cohesive_group B 7 1 G → ∃ v ∈ G, 1 ≤ (B v ∩ W).card) →
        ¬ ejr_pooled_reserve B W 132000 := by
  refine ⟨M,A,⟨U,L,initial,later,EJRFresh.subset⟩,?_⟩
  intro W hw jr safe
  have low := lower W hw safe
  have high := loss W hw jr
  omega
