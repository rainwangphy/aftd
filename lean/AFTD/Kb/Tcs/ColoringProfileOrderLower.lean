import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileReverseStep
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.Order

/-!
# coloring_profile_order_lower

Topic: information   Node: c2632fbbef32

Provenance: original. Related work: OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. Keep the first two orders of vertex deletion on the letters of each row that are still present after its removal. Bound each induced term by one clique and singleton factors for the remaining letters. When rescaling from z to qz, the increase in every such product is controlled by the change on the anchor and the remaining union treated as singletons. This gives a numerical certificate with no polynomial roots or variable-activity tests in its hypotheses. Tests 85175, 85182, 85201 and 85212 led to the singleton correction. Experiments 85285 and 85288 test the new bound with exact rational arithmetic.

For any natural n let G be of type Finset (Finset (Fin n)). Let r be real and suppose IsGraphIndepRadius (coloring_profile_covered_graph G) r. Take 0<z<1 and a natural k with kz<1. For a real number E≥0 assume the inductive predicate ReverseColor.Order k z G E defined in the accompanying declarations. This relation starts with a single row of size k and score 1−kz. At each step insert a row R into the current family F with current score L. Put U equal to the union of F, B=U∖R, I=R∩U, p=z|R∖U|, and require p<1. Let N(x) be the union of all rows of F containing x. For A contained in U let d be the minimum of k and the largest |A∩S| over S in F. Use P(A)=(1−dz)(1−z)^(|A|−d). Write D for the sum over x in I of P(B∖N(x)) and M for half the sum over x in I and y in I∖N(x) of P(B∖(N(x)∪N(y))). The new score is (1−p)(L−z²M)−pzD. If this construction ends with family G and score E as above, then z≤r.
-/

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {F : Finset (Finset (Fin n))} {I B : Finset (Fin n)}
    {z : ℝ} {W : Finset (Fin n) → ℝ}

def pairSum (F : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ x ∈ I, ∑ y ∈ I \ N F x, f x y) / 2
end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1000000
variable {n k : ℕ} {F : Finset (Finset (Fin n))}
    {z q : ℝ} {W : Finset (Fin n) → ℝ}

def seen (k : ℕ) (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  min k (F.sup (fun R => (A ∩ R).card))

def priceAt (k : ℕ) (z : ℝ) (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℝ :=
  (1 - (seen k F A : ℝ)*z) * (1-z)^(A.card - seen k F A)
end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
variable {n : ℕ}

def restore (k : ℕ) (z : ℝ) (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) (L : ℝ) : ℝ :=
  let I := R ∩ useSet F
  let B := useSet F \ R
  let p := ((R \ useSet F).card:ℝ)*z
  let D := ∑ x ∈ I, priceAt k z F (B \ N F x)
  let M := pairSum F I (fun x y => priceAt k z F (B \ (N F x ∪ N F y)))
  (1-p)*(L-z^2*M)-p*z*D

inductive Order (k : ℕ) (z : ℝ) : Finset (Finset (Fin n)) → ℝ → Prop where
  | start {R : Finset (Fin n)} : R.card = k → Order k z {R} (1-(k:ℝ)*z)
  | add {F : Finset (Finset (Fin n))} {R : Finset (Fin n)} {L : ℝ} :
      Order k z F L → ((R \ useSet F).card:ℝ)*z < 1 →
      Order k z (insert R F) (restore k z F R L)
end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {F : Finset (Finset (Fin n))} {I B : Finset (Fin n)}
    {z : ℝ} {W : Finset (Fin n) → ℝ}

lemma pairSum_insert {x : Fin n} {f : Fin n → Fin n → ℝ}
    (hx : x ∉ I) (hxF : x ∈ useSet F) (sym : ∀ a b, f a b = f b a) :
    pairSum F (insert x I) f = pairSum F I f + ∑ y ∈ I \ N F x, f x y := by
  have xx : x ∈ N F x := by
    obtain ⟨T,ht,hxt⟩ := mem_biUnion.mp hxF
    exact includeN ht hxt hxt
  have cnt (y : Fin n) :
      (∑ a ∈ insert x I \ N F y, f y a) =
      (∑ a ∈ I \ N F y, f y a) + (if y ∈ N F x then 0 else f x y) := by
    by_cases hy : y ∈ N F x
    · have c : x ∈ N F y := covNeighbor hy
      rw [if_pos hy,add_zero,show insert x I \ N F y = I \ N F y by ext a; simp; grind]
    have c : x ∉ N F y := fun m => hy (covNeighbor m)
    have e : insert x I \ N F y = insert x (I \ N F y) := by ext a; simp; grind
    have nx : x ∉ I \ N F y := fun m => hx (mem_sdiff.mp m).1
    rw [if_neg hy,e,sum_insert nx,sym y x,add_comm]
  have extra : (∑ y ∈ I, (if y ∈ N F x then 0 else f x y)) =
      ∑ y ∈ I \ N F x, f x y := by
    rw [show I \ N F x = I.filter (fun y => y ∉ N F x) by ext; simp]
    simp only [sum_filter,ite_not]
  have ex : insert x I \ N F x = I \ N F x := by ext a; simp; grind
  have eq : (∑ y ∈ I, ∑ a ∈ insert x I \ N F y, f y a) =
      (∑ y ∈ I, ∑ a ∈ I \ N F y, f y a) + ∑ y ∈ I \ N F x, f x y := by
    simp only [cnt,sum_add_distrib,extra]
  unfold pairSum
  rw [sum_insert hx,ex,eq]
  ring

lemma oneCost (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    (dis : Disjoint I B) :
    W B - z * ∑ x ∈ I, W (B \ N F x) ≤ W (B ∪ I) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    obtain ⟨xb,ib⟩ := disjoint_insert_left.mp dis
    have xnot : x ∉ B ∪ I := by simp [xb,hx]
    have cmp : W ((B ∪ I) \ N F x) ≤ W (B \ N F x) :=
      anti (Finset.sdiff_subset_sdiff subset_union_left (Subset.refl _))
    rw [sum_insert hx,union_insert,r.2 _ _ xnot]
    linarith only [ih ib,mul_le_mul_of_nonneg_left cmp zp.le]

lemma twoCosts (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    (dis : Disjoint I B) (live : I ⊆ useSet F) :
    W (B ∪ I) ≤ W B - z * ∑ x ∈ I, W (B \ N F x) +
      z^2 * pairSum F I (fun x y => W (B \ (N F x ∪ N F y))) := by
  induction I using Finset.induction_on with
  | empty => simp [pairSum]
  | @insert x I hx ih =>
    obtain ⟨xb,ib⟩ := disjoint_insert_left.mp dis
    obtain ⟨xf,fi⟩ := insert_subset_iff.mp live
    have xnot : x ∉ B ∪ I := by simp [xb,hx]
    have cost := oneCost zp r anti (B := B \ N F x) (I := I \ N F x)
      ((ib.mono_left sdiff_subset).mono_right sdiff_subset)
    have both (y : Fin n) : (B \ N F x) \ N F y = B \ (N F x ∪ N F y) := by
      ext a
      simp only [mem_sdiff,mem_union]
      tauto
    simp only [both] at cost
    rw [show (B \ N F x) ∪ (I \ N F x) = (B ∪ I) \ N F x by ext; simp; tauto] at cost
    have sym (a b : Fin n) : W (B \ (N F a ∪ N F b)) = W (B \ (N F b ∪ N F a)) := by
      rw [union_comm (N F a) (N F b)]
    rw [union_insert,r.2 _ _ xnot,sum_insert hx,
      pairSum_insert (f := fun a b => W (B \ (N F a ∪ N F b))) hx xf sym]
    linarith only [ih ib fi,mul_le_mul_of_nonneg_left cost zp.le]

end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan

variable {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    {a z q : ℝ} {W : Finset (Fin n) → ℝ}

lemma cliqueValue (r : Rec F z W) (hr : R ∈ F)
    (B : Finset (Fin n)) (hb : B ⊆ R) : W B = 1 - (B.card : ℝ) * z := by
  have e := coloring_profile_row_recurrence (F := F) r.2 B R hr
  have v (x : Fin n) (hx : x ∈ B) :
      W (B \ (F.filter (fun J => x ∈ J)).biUnion id) = 1 := by
    have b : B ⊆ (F.filter (fun J => x ∈ J)).biUnion id :=
      hb.trans (includeN hr (hb hx))
    rw [sdiff_eq_empty_iff_subset.mpr b,r.1]
  rw [sdiff_eq_empty_iff_subset.mpr hb,r.1,inter_eq_left.mpr hb,sum_congr rfl v,
      sum_const,nsmul_eq_mul,mul_one,mul_comm z] at e
  exact e

lemma single (r : Rec {R} z W) : W (useSet {R}) = 1 - ((R.card : ℝ) * z) := by
  rw [show useSet {R} = R by simp [useSet]]
  exact cliqueValue r (mem_singleton_self R) R (Subset.refl _)

end ReverseColor

namespace ReverseColor
noncomputable section

variable {q z : ℝ} {d k n N p : ℕ}

def grow (q z : ℝ) (k N : ℕ) : ℝ :=
  ((1-q*((k:ℝ)*z))/(1-(k:ℝ)*z)) * (((1-q*z)/(1-z))^(N-k))

private lemma grow_ratio_one {x : ℝ} (qb : q ≤ 1) (xp : 0 ≤ x) (xl : x < 1) :
    1 ≤ (1-q*x)/(1-x) := by
  rw [le_div_iff₀ (sub_pos.mpr xl),one_mul]
  exact sub_le_sub_left (mul_le_of_le_one_left xp qb) _

lemma grow_pos (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (N : ℕ) : 0 < grow q z k N := by
  have t : q*((k:ℝ)*z) < 1 := (mul_lt_of_lt_one_right qp kl).trans_le qb
  exact mul_pos (div_pos (sub_pos.mpr t) (sub_pos.mpr kl))
    (pow_pos (zero_lt_one.trans_le (grow_ratio_one qb zp.le zl)) _)

private lemma grow_product {x y : ℝ} (qp : 0 < q) (qb : q ≤ 1)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (h : x+y < 1) :
    ((1-q*x)/(1-x)) * ((1-q*y)/(1-y)) ≤ (1-q*(x+y))/(1-(x+y)) := by
  have xl : x < 1 := (le_add_of_nonneg_right yp).trans_lt h
  have yl : y < 1 := (le_add_of_nonneg_left xp).trans_lt h
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (sub_pos.mpr xl) (sub_pos.mpr yl))
    (sub_pos.mpr h)]
  have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr qb) (mul_nonneg xp yp))
    (add_nonneg zero_le_one (mul_nonneg qp.le (sub_nonneg.mpr h.le)))
  linarith only [e]

private lemma grow_power (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (dk : d ≤ k) :
    ((1-q*((d:ℝ)*z))/(1-(d:ℝ)*z)) * (((1-q*z)/(1-z))^(k-d)) ≤
      (1-q*((k:ℝ)*z))/(1-(k:ℝ)*z) := by
  revert kl
  induction k,dk using Nat.le_induction with
  | base => intro h; simp
  | succ k dk ih =>
    intro h
    rw [Nat.cast_succ,add_mul,one_mul] at h
    have hl : (k:ℝ)*z < 1 := (le_add_of_nonneg_right zp.le).trans_lt h
    have w := zero_le_one.trans (grow_ratio_one qb zp.le zl)
    rw [Nat.succ_sub dk,pow_succ,← mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_right (ih hl) w).trans
      (grow_product qp qb (by positivity) zp.le h)

lemma grow_mono (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (dk : d ≤ k) (dn : d ≤ n) (kn : k ≤ N) (nn : n ≤ N) :
    grow q z d n ≤ grow q z k N := by
  have dl := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dk) zp.le).trans_lt kl
  have w := grow_ratio_one qb zp.le zl
  have base := zero_le_one.trans (grow_ratio_one qb (by positivity) dl)
  calc
    grow q z d n ≤ grow q z d N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w (show n-d ≤ N-d by omega)) base
    _ ≤ grow q z k N := by
      unfold grow
      rw [show N-d = (k-d)+(N-k) by omega,pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (grow_power zp zl qp qb kl dk)
        (pow_nonneg (zero_le_one.trans w) _)

lemma grow_step (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (kn : k ≤ N) (pl : (p:ℝ)*z < 1) :
    grow q z k (N+p) * (1-(p:ℝ)*z) ≤ (1-q*((p:ℝ)*z)) * grow q z k N := by
  have hp : ((1-q*z)/(1-z))^p ≤ (1-q*((p:ℝ)*z))/(1-(p:ℝ)*z) := by
    simpa using grow_power zp zl qp qb pl (Nat.zero_le p)
  have e := (le_div_iff₀ (sub_pos.mpr pl)).mp hp
  calc
    grow q z k (N+p) * (1-(p:ℝ)*z) =
        (((1-q*z)/(1-z))^p * (1-(p:ℝ)*z)) * grow q z k N := by
      unfold grow
      rw [show N+p-k = (N-k)+p by omega,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e (grow_pos zp zl qp qb kl N).le

end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1000000
variable {n k : ℕ} {F : Finset (Finset (Fin n))}
    {z q : ℝ} {W : Finset (Fin n) → ℝ}

lemma priceAt_nonneg (zp : 0 < z) (zl : z < 1) (kl : (k:ℝ)*z < 1)
    (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    0 ≤ priceAt k z F A := by
  have dk : seen k F A ≤ k := min_le_left _ _
  have dl : (seen k F A:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dk) zp.le).trans_lt kl
  exact mul_nonneg (sub_nonneg.mpr dl.le) (pow_nonneg (sub_nonneg.mpr zl.le) _)

lemma seen_value (r : Rec F z W) (k : ℕ) (A : Finset (Fin n)) :
    ∃ C ⊆ A, C.card = seen k F A ∧ W C = 1 - (C.card:ℝ)*z := by
  rcases F.eq_empty_or_nonempty with h | h
  · refine ⟨∅,empty_subset _,?_,by simp [r.1]⟩
    simp [h,seen,Finset.sup_empty]
  obtain ⟨R,hr,eq⟩ := F.exists_mem_eq_sup h (fun R => (A ∩ R).card)
  have d : seen k F A ≤ (A ∩ R).card := by
    unfold seen
    rw [eq]
    exact min_le_right _ _
  obtain ⟨C,hc,dc⟩ := exists_subset_card_eq d
  exact ⟨C,hc.trans inter_subset_left,dc,cliqueValue r hr C (hc.trans inter_subset_right)⟩

lemma discount_extend (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (anti : Antitone W) {C A : Finset (Fin n)} (sub : C ⊆ A) :
    W A ≤ W C * (1-z)^(A.card-C.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases sub.eq_or_ssubset with eq | ss
    · rw [eq]
      simp
    obtain ⟨x,hx,hc⟩ := exists_of_ssubset ss
    have ce : C ⊆ A.erase x := subset_erase.mpr ⟨ss.1,hc⟩
    have exp : A.card - C.card = ((A.erase x).card - C.card) + 1 := by
      have h₁ := card_le_card ce
      have h₂ := card_erase_add_one hx
      omega
    have cmp : W (A.erase x) ≤ W (A.erase x \ N F x) := anti sdiff_subset
    have step := r.2 (A.erase x) x (notMem_erase x A)
    rw [insert_erase hx] at step
    calc
      W A ≤ W (A.erase x) * (1-z) := by
        linarith only [step,mul_le_mul_of_nonneg_left cmp zp.le]
      _ ≤ (W C * (1-z)^((A.erase x).card-C.card)) * (1-z) :=
        mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hx) ce) (sub_nonneg.mpr zl.le)
      _ = _ := by rw [exp,pow_succ,mul_assoc]

lemma priceAt_bound (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (kn : k ≤ (useSet F).card)
    (r : Rec F (q*z) W) (anti : Antitone W) {A : Finset (Fin n)} (sub : A ⊆ useSet F) :
    W A ≤ grow q z k (useSet F).card * priceAt k z F A := by
  obtain ⟨C,ca,dc,val⟩ := seen_value r k A
  have dk : seen k F A ≤ k := min_le_left _ _
  have dn : seen k F A ≤ A.card := dc.ge.trans (card_le_card ca)
  have dl : (seen k F A:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dk) zp.le).trans_lt kl
  have up := discount_extend (mul_pos qp zp)
    ((mul_le_of_le_one_left zp.le qb).trans_lt zl) r anti ca
  rw [val,dc] at up
  refine up.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (grow_mono zp zl qp qb kl dk dn kn (card_le_card sub)) (priceAt_nonneg zp zl kl F A)))
  unfold grow priceAt
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ (sub_pos.mpr dl).ne',div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr zl).ne')]
  ring

end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
variable {n : ℕ}

variable {k : ℕ} {z q : ℝ} {F : Finset (Finset (Fin n))} {I B : Finset (Fin n)}
    {W : Finset (Fin n) → ℝ}

lemma discountPairs (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (kn : k ≤ (useSet F).card) (sub : B ⊆ useSet F)
    (r : Rec F (q*z) W) (anti : Antitone W) :
    pairSum F I (fun x y => W (B \ (N F x ∪ N F y))) ≤
      (grow q z k (useSet F).card) *
        pairSum F I (fun x y => priceAt k z F (B \ (N F x ∪ N F y))) := by
  unfold pairSum
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  exact priceAt_bound zp zl qp qb kl kn r anti (sdiff_subset.trans sub)
lemma discountHits (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qb : q ≤ 1)
    (kl : (k:ℝ)*z < 1) (kn : k ≤ (useSet F).card) (sub : B ⊆ useSet F)
    (r : Rec F (q*z) W) (anti : Antitone W) :
    (∑ x ∈ I, W (B \ N F x)) ≤ (grow q z k (useSet F).card) *
      ∑ x ∈ I, priceAt k z F (B \ N F x) := by
  rw [mul_sum]
  exact sum_le_sum fun _ _ => priceAt_bound zp zl qp qb kl kn r anti (sdiff_subset.trans sub)

lemma orderScale {p D M L : ℝ}
    (zp : 0 < z) (pn : 0 ≤ p) (pl : p < 1) (dn : 0 ≤ D) (mn : 0 ≤ M)
    (new : 0 ≤ (1-p)*(L-z^2*M)-p*z*D) :
    0 ≤ L ∧ 0 ≤ L-z^2*M := by
  have c := (sub_nonneg.mp new)
  have s : 0 ≤ L-z^2*M := nonneg_of_mul_nonneg_right
    ((show 0 ≤ p*z*D by positivity).trans c) (sub_pos.mpr pl)
  exact ⟨(show 0 ≤ z^2*M by positivity).trans (sub_nonneg.mp s),s⟩
set_option maxHeartbeats 850000 in
lemma scaleStep {q z k k₁ p L D M B U X Y : ℝ}
    (qp : 0 < q) (qb : q ≤ 1) (zp : 0 < z) (_kp : 0 < k)
    (pn : 0 ≤ p) (pl : p < 1) (le₁ : k ≤ k₁) (grow₁ : k₁*(1-p) ≤ (1-q*p)*k) (lm : 0 ≤ L-z^2*M)
    (dn : 0 ≤ D) (old : q^2*k*L < U) (cost : U ≤ B-q*z*X+(q*z)^2*Y)
    (miss : Y ≤ k*M) (hit : X ≤ k*D) :
    q^2*k₁*((1-p)*(L-z^2*M)-p*z*D) < (1-q*p)*B-q*z*X := by
  have proj : q^2*k*(L-z^2*M) < B-q*z*X := by
    linarith only [old,cost,mul_le_mul_of_nonneg_left miss (sq_nonneg (q*z))]
  have pp : 1-p ≤ 1-q*p := sub_le_sub_left (mul_le_of_le_one_left pn qb) _
  have prod := mul_lt_mul_of_pos_left proj ((sub_pos.mpr pl).trans_le pp)
  have pay := mul_le_mul_of_nonneg_left grow₁ (show 0 ≤ q^2*(L-z^2*M) by positivity)
  have more := mul_le_mul_of_nonneg_left le₁
    (show 0 ≤ q^2*p*z*D from mul_nonneg (by positivity) dn)
  have take := mul_le_mul_of_nonneg_left hit (show 0 ≤ q^2*p*z by positivity)
  linarith only [prod,pay,take,more]

lemma preRestore {R : Finset (Fin n)} {L : ℝ}
    (kl : (k:ℝ)*z < 1) (zp : 0 < z) (zl : z < 1)
    (pl : ((R \ useSet F).card:ℝ)*z < 1)
    (ok : 0 ≤ restore k z F R L) :
    0 ≤ L ∧ 0 ≤ L-z^2*pairSum F (R ∩ useSet F)
      (fun x y => priceAt k z F ((useSet F \ R) \ (N F x ∪ N F y))) := by
  refine orderScale zp (by positivity) pl ?_ ?_ ok
  · exact sum_nonneg fun _ _ => priceAt_nonneg zp zl kl _ _
  · unfold pairSum
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => priceAt_nonneg zp zl kl _ _

lemma countInsert (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) :
    (useSet (insert R F)).card = (useSet F).card + (R \ useSet F).card := by
  have eq : useSet (insert R F) = useSet F ∪ (R \ useSet F) := by
    rw [show useSet (insert R F) = R ∪ useSet F by simp [useSet]]
    ext a
    simp
    tauto
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u

lemma Order.size {L : ℝ} (cert : Order k z F L) : k ≤ (useSet F).card := by
  induction cert with
  | start eq => simp [useSet,eq]
  | add _ _ ih => rw [countInsert]; exact ih.trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1300000 in
lemma viaOrder {L : ℝ} (kl : (k:ℝ)*z < 1) (zp : 0 < z) (zl : z < 1)
    (qp : 0 < q) (qb : q < 1) (cert : Order k z F L)
    (ok : 0 ≤ L) (r : Rec F (q*z) W) (nn : ∀ A, 0 ≤ W A) :
    q^2*(grow q z k (useSet F).card)*L < W (useSet F) := by
  induction cert generalizing W with
  | @start R eq =>
    have qa := (mul_lt_of_lt_one_right qp kl).trans qb
    rw [single r,show (useSet {R}).card = k by simp [useSet,eq],
        show (R.card:ℝ)*(q*z) = q*((k:ℝ)*z) by rw [eq]; ring]
    unfold grow
    rw [Nat.sub_self,pow_zero,mul_one,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr kl).ne']
    exact mul_lt_of_lt_one_left (sub_pos.mpr qa) (pow_lt_one₀ qp.le qb (by decide))
  | @add F R L cert pl ih =>
    obtain ⟨W₀,_,h₀⟩ := coloring_profile_indep_recurrence F (q*z)
    have old : Rec F (q*z) W₀ := h₀
    have up := mul_pos qp zp
    have anti : Antitone W₀ := fun {_ _} le => (eraseBound up old r nn _).2 _ le
    obtain ⟨ln,lm⟩ := preRestore kl zp zl pl ok
    have val := ih ln old (erasePos up old r nn)
    have dis : Disjoint (R ∩ useSet F) (useSet F \ R) := disjoint_left.mpr fun _ u v =>
      (mem_sdiff.mp v).2 (mem_inter.mp u).1
    have cost := twoCosts up old anti dis inter_subset_right
    rw [show (useSet F \ R) ∪ (R ∩ useSet F) = useSet F by ext a; simp; tauto] at cost
    rw [liveRow old r,
       show ((R \ useSet F).card:ℝ)*(q*z) = q*(((R \ useSet F).card:ℝ)*z) by ring]
    have kn := cert.size
    have kp := grow_pos zp zl qp qb.le kl (useSet F).card
    have gr := grow_step zp zl qp qb.le kl kn pl
    have inc := grow_mono zp zl qp qb.le kl (le_refl k) kn
      (kn.trans (Nat.le_add_right _ (R \ useSet F).card)) (Nat.le_add_right _ _)
    rw [countInsert]
    refine scaleStep qp qb.le zp kp (by positivity) pl inc gr lm ?_ val cost
      (discountPairs zp zl qp qb.le kl kn sdiff_subset old anti)
      (discountHits zp zl qp qb.le kl kn sdiff_subset old anti)
    exact sum_nonneg fun _ _ => priceAt_nonneg zp zl kl _ _

end
end ReverseColor

open Finset ColoringProjection ReverseColor in
theorem coloring_profile_order_lower {n : ℕ} {G : Finset (Finset (Fin n))}
    {k : ℕ} {z E r : ℝ} (hr : IsGraphIndepRadius (coloring_profile_covered_graph G) r)
    (zp : 0 < z) (zl : z < 1) (kl : (k:ℝ)*z < 1)
    (cert : ReverseColor.Order k z G E) (ok : 0 ≤ E) : z ≤ r := by
  by_contra! lt
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr lt
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  obtain ⟨W,em,zero,nn,recW,_⟩ := coloring_profile_radius_values G hr
  have rw₀ : Rec G r W := ⟨em,recW⟩
  have gone := usedZero rw₀ (lt.trans zl) zero
  rw [← eq] at rw₀
  have kp := grow_pos zp zl qp qb.le kl (useSet G).card
  have pos := viaOrder kl zp zl qp qb cert ok rw₀ nn
  rw [gone] at pos
  exact pos.not_ge (by positivity)
