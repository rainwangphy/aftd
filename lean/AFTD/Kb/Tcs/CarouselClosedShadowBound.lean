import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeFaultsBound
import AFTD.Kb.Tcs.CarouselOddRigidity
import AFTD.Kb.Tcs.CarouselExchangeJumpError
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselExchangeErrorSum
import AFTD.Kb.Tcs.CarouselClosedPoolClean
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CarouselMajoritySecondMoment
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_closed_shadow_bound

Topic: combinatorics   Node: 0e66f4c157e1

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

When positive supports have the target shape, regular sets at that size are clean and exchanges preserve heavy status, the sum over pools of the counts of extendible regular sets of size m−2 obeys the sharp two-binomial bound.
-/

namespace Cr
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U : Finset V} {a b u v z : V} {m : ℕ}

theorem Closed.gap_score (h : Closed S m) (hx : On S m U X) (g : Gap S X a b) :
    |d S U a + d S U b| ≤ weight S X := by
  have hr := hx.2.1
  have hx' := hx.1
  have hu := hx.2.2
  subst U
  let P := pool S X \ X
  have point (z : V) :
      (if z ∈ P then S z a + S z b else 0) = -2 * fee S X a b z := by
    by_cases hz : z ∈ P
    · rw [if_pos hz,fee,h.s.skew z a,h.s.skew z b]
      obtain ⟨inU,out⟩ := mem_sdiff.mp hz
      obtain ⟨c,hc⟩ := h.root hx' hr inU out
      have q := h.s.unit a z (ne_of_mem_of_not_mem g.1 out)
      have t := h.s.unit b z (ne_of_mem_of_not_mem g.2.1 out)
      split
      · rename_i eq
        rw [g.equal h.s hr hc eq,light,if_pos q]
        omega
      omega
    have q : light (d S X z) = 0 := by
      unfold light
      split
      · rename_i l
        have out : z ∉ X := by intro t; rw [hr z t] at l; omega
        exact (hz (mem_sdiff.mpr ⟨mem_pool.mpr (by omega),out⟩)).elim
      rfl
    simp [hz,fee,q]
  have total := sum_congr (s₁ := (univ : Finset V)) rfl (fun z _ => point z)
  rw [Fintype.sum_ite_mem P (fun z => S z a + S z b),← mul_sum,sum_add_distrib] at total
  unfold P at total
  rw [eq_sub_of_add_eq (sum_sdiff hr.sub (f := fun z => S z a)),
    eq_sub_of_add_eq (sum_sdiff hr.sub (f := fun z => S z b))] at total
  change d S (pool S X) a - d S X a + (d S (pool S X) b - d S X b) = _ at total
  rw [hr a g.1,hr b g.2.1,sub_zero,sub_zero] at total
  rw [total,weight]
  have q := abs_le.mp (h.pure.almost.bound hx' hr g)
  rw [abs_le]
  have := le_abs_self (H S X)
  have := neg_le_abs (H S X)
  omega

theorem Closed.score (h : Closed S m) (hx : On S m U X) (ha : a ∈ X) :
    |d S U a| ≤ (m:ℤ) * weight S X := by
  obtain ⟨f,per,img,g⟩ := (h.all.shape h.s h.big hx.1 hx.2.1).2.1
  have ha' : a ∈ (range X.card).image f := img.symm ▸ ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha'
  have q (j : ℕ) :
      |d S U (f (i+j)) - (-1:ℤ)^j * d S U (f i)| ≤ (j:ℤ) * weight S X := by
    induction j with
    | zero => simp
    | succ j ih =>
      have p := abs_le.mp (h.gap_score hx (g (i+j)))
      rw [← add_assoc i j 1,pow_succ,Nat.cast_succ,abs_le]
      rw [abs_le] at ih
      constructor <;> linarith
  specialize q X.card
  rw [per i,hx.1,h.odd.neg_one_pow,neg_one_mul,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (show (0 : ℤ) < 2 by decide)] at q
  linarith [abs_nonneg (d S U (f i))]

noncomputable def pieces (S : V → V → ℤ) (m : ℕ) :=
  (deck S m).image (pool S)

noncomputable def part (S : V → V → ℤ) (m : ℕ) (U : Finset V) :=
  (deck S m).filter (fun X => pool S X = U)

theorem mem_part : X ∈ part S m U ↔ On S m U X := by
  simp only [part,mem_filter,mem_deck,On,and_assoc]

theorem piece_rep (hu : U ∈ pieces S m) : ∃ X, On S m U X := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  exact ⟨X,(mem_deck.mp hx).1,(mem_deck.mp hx).2,rfl⟩

theorem Closed.part_copies (h : Closed S m) (hu : U ∈ pieces S m) :
    part S m U = copies S m U := by
  obtain ⟨Z,hz⟩ := piece_rep hu
  ext X
  rw [mem_part,mem_copies]
  have := h.big
  constructor
  · intro hx
    exact ⟨hx.sub,hx.1,hx.2.1.std h.s (card_pos.mp (by have := hx.1;omega))
      (h.cls X hx.1 hx.2.1)⟩
  rintro ⟨xu,c,t⟩
  have r := t.reg h.s (c.symm ▸ h.odd) (by omega)
  exact ⟨c,r,(h.eq hz (show On S m (pool S X) X from ⟨c,r,rfl⟩) xu).symm⟩


theorem Closed.cover_size (h : Closed S m) (hv : v ∈ U) :
    (part S m U).card ≤ U.card * ((part S m U).filter (v ∈ ·)).card := by
  let F := (part S m U).filter (v ∈ ·)
  have sub : part S m U ⊆ (U ×ˢ F).image (fun p => changeAt p.2 v p.1) := by
    intro X hx
    have onX := mem_part.mp hx
    by_cases vx : v ∈ X
    · exact mem_image.mpr ⟨(v,X),mem_product.mpr ⟨hv,mem_filter.mpr ⟨hx,vx⟩⟩,
        insert_erase vx⟩
    obtain ⟨a,ha⟩ := h.root onX.1 onX.2.1 (onX.2.2.symm ▸ hv) vx
    exact mem_image.mpr ⟨(a,changeAt X a v),mem_product.mpr
      ⟨onX.sub ha.1,mem_filter.mpr ⟨mem_part.mpr (h.change onX ha),ha.rev.1⟩⟩,
      change_back ha.1 ha.2.1⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product _ _))

def imbalance (S : V → V → ℤ) (U : Finset V) : ℤ := ∑ v ∈ U, |d S U v|

theorem Closed.score_sum (h : Closed S m) (U : Finset V) :
    (part S m U).card * imbalance S U ≤
    (U.card : ℤ) * ((m : ℤ)^2 * ∑ X ∈ part S m U, weight S X) := by
  have each (v) (hv : v ∈ U) : ((part S m U).card : ℤ) * |d S U v| ≤
      (U.card : ℤ) * ∑ X ∈ part S m U, if v ∈ X then |d S U v| else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.cover_size hv) (abs_nonneg _)
  unfold imbalance
  rw [mul_sum]
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum,sum_comm]
  conv => rhs; rhs; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun X hx => ?_) (Int.natCast_nonneg _)
  have onX := mem_part.mp hx
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr onX.sub]
  have t := sum_le_sum (s := X) fun v hv => h.score onX hv
  rw [sum_const,nsmul_eq_mul,onX.1,← mul_assoc,← sq] at t
  exact t

noncomputable def shadow (S : V → V → ℤ) (m : ℕ) (U : Finset V) :=
  (deck S (m-2)).filter fun Y => ∃ X ∈ part S m U, Y ⊆ X

theorem Closed.disjoint (h : Closed S m) :
    Set.PairwiseDisjoint (↑(pieces S m)) (shadow S m) := by
  intro U _ W _ ne
  apply disjoint_left.mpr
  intro Y a b
  obtain ⟨hy,X,hx,yx⟩ := mem_filter.mp a
  obtain ⟨_,Z,hz,yz⟩ := mem_filter.mp b
  obtain ⟨c,r⟩ := mem_deck.mp hy
  exact ne (h.unique (mem_part.mp hx) (mem_part.mp hz) (by have := h.big;omega) r yx yz)

theorem Closed.shadow_sum (h : Closed S m) :
    (∑ U ∈ pieces S m, (shadow S m U).card) ≤ B (m-2) (Fintype.card V) := by
  have hb := h.big
  have ho := h.odd
  have r : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢;omega
  rw [← card_biUnion h.disjoint]
  refine (card_le_card (show (pieces S m).biUnion (shadow S m) ⊆ deck S (m-2) from
    biUnion_subset.mpr (fun _ _ => filter_subset _ _))).trans ?_
  apply CrMoment.positive_le h.s r (by omega)
  intro X hx
  obtain ⟨c,t⟩ := mem_deck.mp hx
  exact ⟨c,_,t.ones h.s (card_pos.mp (by omega))⟩

theorem Closed.coarse (h : Closed S m) (U : Finset V) :
    (part S m U).card ≤ U.card^2 * (shadow S m U).card := by
  let F := part S m U
  let G := shadow S m U
  have sub : F ⊆ G.biUnion (fun Y => F.filter (Y ⊆ ·)) := by
    intro X hx
    obtain ⟨c,r,_⟩ := mem_part.mp hx
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by have := h.big;omega)
    obtain ⟨b,g⟩ := h.pure.almost.next c r ha
    have t := g.card h.s
    have le : (X.erase a).erase b ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_deck.mpr ⟨by omega,g.erase h.s r⟩,X,hx,le⟩,
      mem_filter.mpr ⟨hx,le⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have bound (Y : Finset V) (hy : Y ∈ G) :
      (F.filter (Y ⊆ ·)).card ≤ U.card^2 := by
    have c := (mem_deck.mp (mem_filter.mp hy).1).1
    apply pair_bound
    intro X hx
    exact ⟨(mem_part.mp hx).sub,by have := (mem_part.mp hx).1;have := h.big;omega⟩
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

end Cr


namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ} {m : ℕ}

theorem Closed.pick (h : Closed S m) (k : ℕ) (pos : 0 < (deck S m).card) :
    ∃ U ∈ pieces S m,
      ((deck S m).card : ℤ) *
        ((Fintype.card V : ℤ)^3 * (shadow S m U).card +
          (k:ℤ) * ∑ X ∈ part S m U, weight S X) ≤
      ((part S m U).card : ℤ) *
        ((Fintype.card V : ℤ)^3 * B (m-2) (Fintype.card V) +
          (k:ℤ) * ∑ X ∈ deck S m, weight S X) := by
  have s (f : Finset V → ℤ) :
      (∑ U ∈ pieces S m, ∑ X ∈ part S m U, f X) = ∑ X ∈ deck S m, f X :=
    sum_fiberwise_of_maps_to (g := pool S) (fun _ hx => mem_image_of_mem _ hx) _
  have sc : (∑ U ∈ pieces S m, ((part S m U).card : ℤ)) = (deck S m).card := by
    simpa using s (fun _ => 1)
  have ne : (pieces S m).Nonempty := (card_pos.mp pos).image _
  apply exists_le_of_sum_le ne
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,s,← sum_mul,sc,← Nat.cast_sum]
  gcongr
  exact h.shadow_sum

theorem Closed.pick_score (h : Closed S m) (k : ℕ) (pos : 0 < (deck S m).card) :
    ∃ U ∈ pieces S m,
      ((deck S m).card : ℤ) * ((Fintype.card V : ℤ)^3 * (shadow S m U).card) ≤
      ((part S m U).card : ℤ) *
        ((Fintype.card V : ℤ)^3 * B (m-2) (Fintype.card V) +
          (k:ℤ) * ∑ X ∈ deck S m, weight S X) ∧
      ((deck S m).card : ℤ) * (k:ℤ) * imbalance S U ≤
        (Fintype.card V : ℤ) * (m:ℤ)^2 *
        ((Fintype.card V : ℤ)^3 * B (m-2) (Fintype.card V) +
          (k:ℤ) * ∑ X ∈ deck S m, weight S X) := by
  obtain ⟨U,hu,b⟩ := h.pick k pos
  have w : 0 ≤ ∑ X ∈ part S m U, weight S X := sum_nonneg fun _ _ => weight_nn _ _
  refine ⟨U,hu,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (Int.natCast_nonneg k) w)) (Int.natCast_nonneg _)).trans b,?_⟩
  obtain ⟨X,hx⟩ := piece_rep hu
  have hp : 0 < ((part S m U).card : ℤ) := Nat.cast_pos.mpr (card_pos.mpr ⟨X,mem_part.mpr hx⟩)
  have a := h.score_sum U
  have i : (U.card : ℤ) ≤ Fintype.card V := by exact_mod_cast card_le_univ U
  have d := a.trans (mul_le_mul_of_nonneg_right i (mul_nonneg (sq_nonneg _) w))
  apply le_of_mul_le_mul_left _ hp
  have q := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (show (0:ℤ) ≤ (Fintype.card V : ℤ)^3 * (shadow S m U).card by positivity))
    (Int.natCast_nonneg _)).trans b
  linarith only [mul_le_mul_of_nonneg_left d
    (show (0:ℤ) ≤ ((deck S m).card : ℤ)*k by positivity),
    mul_le_mul_of_nonneg_left q (show (0:ℤ) ≤ (Fintype.card V : ℤ)*(m:ℤ)^2 by positivity)]

end Cr

namespace Cr
open Finset

theorem trim {V : Type} [DecidableEq V] {S : V → V → ℤ} (hs : Skew S) (U : Finset V) :
    ∃ (W : Finset V) (D : ℕ), W ⊆ U ∧ U.card ≤ W.card + D ∧
      (D:ℤ)^2 ≤ imbalance S U ∧ ∀ v ∈ W, |d S W v| ≤ ((2*D : ℕ) : ℤ) := by
  let D := Nat.sqrt (imbalance S U).toNat
  let W := U.filter fun v => |d S U v| ≤ (D : ℤ)
  have sub : W ⊆ U := filter_subset _ _
  have nn : 0 ≤ imbalance S U := sum_nonneg fun _ _ => abs_nonneg _
  have low : (D:ℤ)^2 ≤ imbalance S U := by
    have h : (D:ℤ)^2 ≤ ((imbalance S U).toNat : ℤ) := by
      exact_mod_cast (show D^2 ≤ (imbalance S U).toNat from Nat.sqrt_le' _)
    rwa [Int.toNat_of_nonneg nn] at h
  have small : (U \ W).card ≤ D := by
    have point (v) (hv : v ∈ U \ W) : (D:ℤ) + 1 ≤ |d S U v| := by
      obtain ⟨vu,vw⟩ := mem_sdiff.mp hv
      have t : ¬ |d S U v| ≤ (D:ℤ) := fun h => vw (mem_filter.mpr ⟨vu,h⟩)
      omega
    have charge : ((U \ W).card : ℤ) * ((D:ℤ) + 1) ≤ imbalance S U := by
      have sum := sum_le_sum point
      rw [sum_const,nsmul_eq_mul] at sum
      exact sum.trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset : U \ W ⊆ U)
        (fun i _ _ => abs_nonneg _))
    have upper : imbalance S U < ((D:ℤ)+1)^2 := by
      have h : ((imbalance S U).toNat : ℤ) < ((D:ℤ)+1)^2 := by
        exact_mod_cast (show (imbalance S U).toNat < (D+1)^2 from Nat.lt_succ_sqrt' _)
      rwa [Int.toNat_of_nonneg nn] at h
    rw [sq] at upper
    have t := lt_of_mul_lt_mul_right (charge.trans_lt upper)
      (show (0:ℤ) ≤ (D:ℤ)+1 by omega)
    omega
  refine ⟨W,D,sub,?_,low,?_⟩
  · rw [card_sdiff_of_subset sub] at small
    omega
  intro v hv
  have cut : d S (U \ W) v + d S W v = d S U v := sum_sdiff sub (f := fun i => S i v)
  have bound : |d S (U \ W) v| ≤ ((U \ W).card : ℤ) := by
    calc
      _ ≤ ∑ i ∈ U \ W, |S i v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ U \ W, (1 : ℤ) := sum_le_sum fun i _ => abs_le.mpr (hs.lim i v)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
  have h : |d S U v| ≤ (D:ℤ) := (mem_filter.mp hv).2
  have b₁ := abs_le.mp h
  have b₂ := abs_le.mp bound
  apply abs_le.mpr
  constructor <;> omega

theorem Clean.four {V : Type} [DecidableEq V] {S : V → V → ℤ} {U : Finset V}
    (hs : Skew S) (cl : Clean S U) :
    2 * (copies S 4 U).card = (U.card-3) * (copies S 3 U).card := by
  have ho : Odd 3 := ⟨1,rfl⟩
  apply (carousel_even_transfer S 3 U (fun _ hy => (mem_copies.mp hy).2.2.two hs ho le_rfl
    (mem_copies.mp hy).2.1)).2
  intro X hx y hy yx
  obtain ⟨xu,hc,st⟩ := mem_copies.mp hx
  exact (st.reg hs (hc.symm ▸ ho) (by omega)).add_std hs
    (cl.sub (insert_subset hy xu)) yx

end Cr

theorem carousel_closed_shadow_bound {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Closed S m) :
    (∑ U ∈ Cr.pieces S m, (Cr.shadow S m U).card) ≤ Cr.B (m-2) (Fintype.card V) := by
  exact h.shadow_sum
