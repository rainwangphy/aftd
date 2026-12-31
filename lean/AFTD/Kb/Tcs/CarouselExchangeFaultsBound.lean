import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeErrorSum
import AFTD.Kb.Tcs.CarouselMajoritySecondMoment
import AFTD.Kb.Tcs.CarouselClosedPoolClean
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CarouselExchangeJumpError

/-!
# carousel_exchange_faults_bound

Topic: combinatorics   Node: 51fe17a7cdf9

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

Under the positive support shape hypothesis for m at least five, the number of (m+2)-sets witnessing a change of heavy contribution is at most twenty times the order times the sum of absolute majority errors of two-smaller regular subsets over the regular m-sets.
-/

namespace CrSample
open Finset
variable {V : Type}

def sub (S : V → V → ℤ) (W : Finset V) (i j : ↥W) : ℤ := S i.val j.val

variable {S : V → V → ℤ} {W : Finset V} {X : Finset ↥W} {a u : ↥W}

theorem skew_sub (hs : Cr.Skew S) (W : Finset V) : Cr.Skew (sub S W) :=
  ⟨fun i j => hs.skew i.val j.val,
   fun i j hij => hs.unit i.val j.val (fun h => hij (Subtype.ext h))⟩

variable [DecidableEq V]

theorem image_sub (X : Finset ↥W) : X.image Subtype.val ⊆ W := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.property

theorem d_sub (S : V → V → ℤ) (X : Finset ↥W) (i : ↥W) :
    Cr.d (sub S W) X i = Cr.d S (X.image Subtype.val) i.val := by
  rw [Cr.d,Cr.d,sum_image Subtype.val_injective.injOn] <;> rfl

theorem reg_sub : Cr.Reg (sub S W) X ↔ Cr.Reg S (X.image Subtype.val) := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [← d_sub]
    exact h j hj
  · intro h i hi
    rw [d_sub]
    exact h i.val (mem_image_of_mem _ hi)

theorem dup_sub (h : Cr.Dup (sub S W) X a u) :
    Cr.Dup S (X.image Subtype.val) a.val u.val := by
  refine ⟨mem_image_of_mem _ h.1,?_,?_⟩
  · intro hu
    obtain ⟨j,hj,e⟩ := mem_image.mp hu
    exact h.2.1 ((Subtype.ext e : j = u) ▸ hj)
  · intro i hi ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h.2.2 j hj (fun e => ha (congrArg Subtype.val e))

theorem change_sub (X : Finset ↥W) (a u : ↥W) :
    (Cr.changeAt X a u).image Subtype.val =
      Cr.changeAt (X.image Subtype.val) a.val u.val := by
  rw [Cr.changeAt,Cr.changeAt,image_insert,image_erase Subtype.val_injective]

theorem good_sub (h : AltGame.Good (Cr.realS (sub S W)) X) :
    AltGame.Good (Cr.realS S) (X.image Subtype.val) := by
  obtain ⟨w,⟨i,hi⟩,hp,hz⟩ := h
  let g (j : V) : ℝ := if hj : j ∈ W then w ⟨j,hj⟩ else 0
  have eq (j : ↥W) : g j.val = w j := by simp [g,j.property]
  refine ⟨g,⟨i.val,mem_image_of_mem _ hi⟩,?_,?_⟩
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [eq]
    exact hp k hk
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [sum_image Subtype.val_injective.injOn]
    simp_rw [eq]
    exact hz k hk

theorem std_sub : Cr.Std (sub S W) X ↔ Cr.Std S (X.image Subtype.val) := by
  constructor
  · rintro ⟨f,hf⟩
    let g (i : V) : ℕ := if hi : i ∈ W then f ⟨i,hi⟩ else 0
    have eq (i : ↥W) : g i.val = f i := by simp [g,i.property]
    have comp : g ∘ (Subtype.val : ↥W → V) = f := funext eq
    refine ⟨g,⟨⟨?_⟩,?_⟩⟩
    · rw [image_image,comp,card_image_of_injective _ Subtype.val_injective,hf.toRank.image]
    · intro i hi j hj lt
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      rw [eq,eq] at lt ⊢
      exact hf.edge x hx y hy lt
  · rintro ⟨f,hf⟩
    refine ⟨f ∘ Subtype.val,⟨⟨?_⟩,?_⟩⟩
    · rw [← image_image,hf.toRank.image,card_image_of_injective _ Subtype.val_injective]
    · intro i hi j hj lt
      exact hf.edge i.val (mem_image_of_mem _ hi) j.val (mem_image_of_mem _ hj) lt

theorem copies_sub (S : V → V → ℤ) (W : Finset V) (m : ℕ) :
    (Cr.copies (sub S W) m univ).card = (Cr.copies S m W).card := by
  have eq : (Cr.copies (sub S W) m univ).image (fun X => X.image Subtype.val) =
      Cr.copies S m W := by
    ext Y
    constructor
    · intro hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨_,hc,st⟩ := Cr.mem_copies.mp hx
      exact Cr.mem_copies.mpr ⟨image_sub X,
        (card_image_of_injective _ Subtype.val_injective).trans hc,std_sub.mp st⟩
    · intro hy
      obtain ⟨hw,hc,st⟩ := Cr.mem_copies.mp hy
      let X : Finset ↥W := univ.filter (fun i => i.val ∈ Y)
      have im : X.image Subtype.val = Y := by
        ext i
        constructor
        · intro hi
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact (mem_filter.mp hj).2
        · intro hi
          exact mem_image.mpr ⟨⟨i,hw hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
      refine mem_image.mpr ⟨X,Cr.mem_copies.mpr ⟨subset_univ _,?_,std_sub.mpr ?_⟩,im⟩
      · rw [← card_image_of_injective X Subtype.val_injective,im,hc]
      · rwa [im]
  rw [← eq,card_image_of_injective _ (image_injective Subtype.val_injective)]

end CrSample

namespace Cr
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U : Finset V} {a b u v z : V} {m : ℕ}

omit [Fintype V] in
theorem pair_bound (F : Finset (Finset V)) (U Y : Finset V)
    (hf : ∀ X ∈ F, X ⊆ U ∧ X.card = Y.card + 2) :
    (F.filter (Y ⊆ ·)).card ≤ U.card^2 := by
  have sub : F.filter (Y ⊆ ·) ⊆ (U ×ˢ U).image (fun p => insert p.1 (insert p.2 Y)) := by
    intro X hx
    obtain ⟨h,yx⟩ := mem_filter.mp hx
    obtain ⟨xu,c⟩ := hf X h
    obtain ⟨p,q,_,e⟩ := card_eq_two.mp (show (X \ Y).card = 2 by
      rw [card_sdiff_of_subset yx]; omega)
    have p' : p ∈ X \ Y := by rw [e];simp
    have q' : q ∈ X \ Y := by rw [e];simp
    have eq := sdiff_union_of_subset yx
    rw [e] at eq
    exact mem_image.mpr ⟨(p,q),mem_product.mpr
      ⟨xu (mem_sdiff.mp p').1,xu (mem_sdiff.mp q').1⟩,by simpa using eq⟩
  simpa only [card_product,sq] using (card_le_card sub).trans card_image_le

theorem deck_le (S : V → V → ℤ) (m : ℕ) :
    (deck S m).card ≤ (Fintype.card V)^m := by
  have sub : deck S m ⊆ (univ : Finset V).powersetCard m :=
    fun _ hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_deck.mp hx).1⟩
  apply (card_le_card sub).trans
  rw [card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

theorem err_sum (S : V → V → ℤ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ X ∈ deck S m, err S X) ≤ (Fintype.card V : ℤ)^2 *
      ∑ Y ∈ deck S (m-2), |H S Y| := by
  have eq (X) (hx : X ∈ deck S m) :
      err S X = ∑ Y ∈ deck S (m-2), if Y ⊆ X then |H S Y| else 0 := by
    rw [err,← sum_filter,(mem_deck.mp hx).1]
    congr 1
    ext Y
    simp only [mem_filter,mem_deck,mem_powersetCard]
    tauto
  rw [sum_congr rfl eq,sum_comm,mul_sum]
  refine sum_le_sum fun Y hy => ?_
  have h := pair_bound (deck S m) univ Y (fun X hx =>
    ⟨subset_univ _,by have := (mem_deck.mp hx).1; have := (mem_deck.mp hy).1; omega⟩)
  rw [card_univ] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)

noncomputable def faults (S : V → V → ℤ) (m : ℕ) : Finset (Finset V) :=
  (((edges S m) ×ˢ univ).filter (fun p => moved S p.1 p.2 ≠ 0)).image
    (fun p => insert p.2 (insert p.1.2.2 p.1.1))

theorem faults_le (S : V → V → ℤ) (m : ℕ) :
    ((faults S m).card : ℤ) ≤ ∑ t ∈ edges S m, ∑ z : V, moved S t z := by
  unfold faults
  refine (Int.ofNat_le.mpr card_image_le).trans ?_
  rw [← sum_product',← sum_boole]
  refine sum_le_sum fun p _ => ?_
  have nn : 0 ≤ moved S p.1 p.2 := abs_nonneg _
  split <;> omega

theorem moved_out (hs : Skew S) (hr : Reg S X) (hu : Dup S X a u)
    (hz : moved S (X,a,u) z ≠ 0) : z ∉ insert u X := by
  have p := hs.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1)
  have rz := hu.reg hs hr
  change |heav (d S X z) - heav (d S (changeAt X a u) z)| ≠ 0 at hz
  intro h
  apply hz
  rcases mem_insert.mp h with rfl|hx
  · rw [rz _ hu.rev.1,hu.delta hs hr]
    rcases p with t|t <;> rw [t] <;> decide
  by_cases za : z = a
  · subst z
    rw [hr _ hx,hu.rev.delta hs rz,hs.skew u a]
    rcases p with t|t <;> rw [t] <;> decide
  rw [hr _ hx,rz _ (mem_insert_of_mem (mem_erase.mpr ⟨za,hx⟩))]
  decide

theorem faults_card (hs : Skew S) (hx : X ∈ faults S m) : X.card = m+2 := by
  obtain ⟨⟨⟨Y,a,u⟩,z⟩,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨p,hz⟩ := mem_filter.mp hy
  obtain ⟨hc,hr,hu⟩ := mem_edges.mp (mem_product.mp p).1
  have h := moved_out hs hr hu hz
  simp only [card_insert_of_notMem h,card_insert_of_notMem hu.2.1,hc]


structure Pure (S : V → V → ℤ) (m : ℕ) : Prop where
  s : Skew S
  big : 5 ≤ m
  odd : Odd m
  std (X : Finset V) : X.card = m → AltGame.Good (realS S) X → Std S X

theorem Pure.almost (h : Pure S m) : Almost S m :=
  ⟨h.s,h.big, fun X c g =>
    carousel_odd_shape h.s (h.std X c g) (c.symm ▸ h.odd) (by have := h.big;omega)⟩

theorem Pure.deck_eq (h : Pure S m) : deck S m = copies S m univ := by
  ext X
  rw [mem_deck,mem_copies]
  have := h.big
  constructor
  · rintro ⟨c,r⟩
    exact ⟨subset_univ _,c,h.std X c ⟨_,r.ones h.s (card_pos.mp (by omega))⟩⟩
  rintro ⟨_,c,t⟩
  exact ⟨c,t.reg h.s (c.symm ▸ h.odd) (by omega)⟩

noncomputable def wrong (S : V → V → ℤ) (m : ℕ) : Finset (Finset V) :=
  univ.filter fun X => X.card = m ∧ AltGame.Good (realS S) X ∧ ¬ Std S X

theorem wrong_le (hs : Skew S) (hm : Odd m) (hb : 5 ≤ m) :
    (wrong S m).card + (copies S m univ).card ≤ B m (Fintype.card V) := by
  have dis : Disjoint (wrong S m) (copies S m univ) :=
    disjoint_left.mpr fun _ x y => (mem_filter.mp x).2.2.2 (mem_copies.mp y).2.2
  rw [← card_union_of_disjoint dis]
  apply CrMoment.positive_le hs hm (by omega)
  intro X hx
  rcases mem_union.mp hx with l|r
  · exact ⟨(mem_filter.mp l).2.1,(mem_filter.mp l).2.2.1⟩
  obtain ⟨_,c,t⟩ := mem_copies.mp r
  exact ⟨c,_,(t.reg hs (c.symm ▸ hm) (by omega)).ones hs (card_pos.mp (by omega))⟩

open CrSample

theorem pure_of_sub (hs : Skew S) (hm : Odd m) (hb : 5 ≤ m)
    (hw : ∀ X ∈ wrong S m, ¬ X ⊆ U) : Pure (sub S U) m := by
  refine ⟨skew_sub hs U,hb,hm,?_⟩
  intro X c g
  apply std_sub.mpr
  by_contra bad
  exact hw _ (mem_filter.mpr ⟨mem_univ _,(card_image_of_injective X
    Subtype.val_injective).trans c,good_sub g,bad⟩) (image_sub X)

theorem Pure.closed_sub (h : Pure S m) (hf : ∀ X ∈ faults S m, ¬ X ⊆ U) :
    Closed (sub S U) m := by
  have p : Pure (sub S U) m :=
    ⟨skew_sub h.s U,h.big,h.odd,fun X c g => std_sub.mpr (h.std _
      ((card_image_of_injective X Subtype.val_injective).trans c) (good_sub g))⟩
  refine ⟨p.s,p.big,p.odd,p.almost.all,?_,?_⟩
  · intro X c r
    exact (p.std X c ⟨_,r.ones p.s (card_pos.mp (by have := p.big;omega))⟩).clean p.s
  intro X a u c r d z
  rw [d_sub,d_sub,change_sub]
  by_contra bad
  let t := (X.image Subtype.val,a.val,u.val)
  have e : t ∈ edges S m := mem_edges.mpr
    ⟨(card_image_of_injective X Subtype.val_injective).trans c,reg_sub.mp r,dup_sub d⟩
  have t' : moved S t z.val ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm bad))
  exact hf _ (mem_image.mpr ⟨(t,z.val),mem_filter.mpr
    ⟨mem_product.mpr ⟨e,mem_univ _⟩,t'⟩,rfl⟩) (insert_subset z.property
      (insert_subset u.property (image_sub X)))

theorem Closed.pure (h : Closed S m) : Pure S m := by
  refine ⟨h.s,h.big,h.odd,fun X c g => ?_⟩
  have r := (h.all X c g).1
  exact r.std h.s (card_pos.mp (by have := h.big; omega)) (h.cls _ c r)

end Cr


namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ} {m : ℕ}

noncomputable def loss (S : V → V → ℤ) (m : ℕ) : ℤ :=
  ∑ X ∈ deck S m, err S X

noncomputable def weight (S : V → V → ℤ) (X : Finset V) : ℤ :=
  err S X + |H S X|

theorem weight_nn (S : V → V → ℤ) (X : Finset V) : 0 ≤ weight S X :=
  add_nonneg (err_nn _ _) (abs_nonneg _)

theorem loss_nn (S : V → V → ℤ) (m : ℕ) : 0 ≤ loss S m :=
  sum_nonneg fun _ _ => err_nn _ _

theorem loss_bound (hs : Skew S) (ho : Odd m) (hb : 5 ≤ m) :
    (loss S m)^2 ≤ (Fintype.card V : ℤ)^(m+2) *
      ((Fintype.card V : ℤ)^(m-2) +
      8 * ((B m (Fintype.card V) : ℤ) - (copies S m univ).card)) := by
  let r := m-2
  let n := (Fintype.card V : ℤ)
  have p : (∑ Y ∈ deck S r, |H S Y|)^2 ≤
      ((deck S r).card : ℤ) * ∑ Y ∈ deck S r, |H S Y|^2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at p
  have q := carousel_majority_second_moment hs ho hb (copies S m univ) (deck S r)
    (fun X hx => by
      obtain ⟨_,c,t⟩ := mem_copies.mp hx
      exact ⟨c,t.reg hs (c.symm ▸ ho) (by omega)⟩)
    (fun Y hy => by
      obtain ⟨c,t⟩ := mem_deck.mp hy
      exact ⟨by unfold r at c; omega,t⟩)
  have d : ((deck S r).card : ℤ) ≤ n^r := by
    unfold n
    exact_mod_cast deck_le S r
  have nh : 0 ≤ ∑ Y ∈ deck S r, H S Y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have g := p.trans (mul_le_mul d (q.trans (add_le_add_left d _)) nh (by unfold n;positivity))
  refine (pow_le_pow_left₀ (loss_nn S m) (err_sum S m (by omega)) 2).trans ?_
  rw [mul_pow,← pow_mul,show m+2 = 2*2 + (m-2) by omega,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)

theorem Almost.faults_bound (h : Almost S m) :
    ((faults S m).card : ℤ) ≤ 20 * ((Fintype.card V : ℤ) * loss S m) :=
  (faults_le S m).trans ((le_add_of_nonneg_right
    (sum_nonneg fun _ _ => sq_nonneg _)).trans (carousel_exchange_error_sum h))

theorem Almost.load_bound (h : Almost S m) :
    ((∑ X ∈ deck S m, weight S X) - loss S m)^2 ≤
      (Fintype.card V : ℤ)^m * (20 * ((Fintype.card V : ℤ) * loss S m)) := by
  have hsq : (∑ X ∈ deck S m, H S X ^ 2) ≤ 20 * ((Fintype.card V : ℤ) * loss S m) :=
    (le_add_of_nonneg_left ((Int.natCast_nonneg _).trans (faults_le S m))).trans
      (carousel_exchange_error_sum h)
  simp only [weight,sum_add_distrib,loss,add_sub_cancel_left]
  have p : (∑ X ∈ deck S m, |H S X|)^2 ≤
      ((deck S m).card : ℤ) * ∑ X ∈ deck S m, |H S X|^2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at p
  exact p.trans (mul_le_mul (by exact_mod_cast deck_le S m) hsq
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end Cr

theorem carousel_exchange_faults_bound {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Almost S m) :
    ((Cr.faults S m).card : ℤ) ≤ 20 * ((Fintype.card V : ℤ) * Cr.loss S m) := by
  exact h.faults_bound
