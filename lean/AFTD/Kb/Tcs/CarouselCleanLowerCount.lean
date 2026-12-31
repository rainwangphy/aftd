import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselOddRigidity
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_clean_lower_count

Topic: combinatorics   Node: 1188238cb5eb

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

In a tournament with every four-point Pfaffian of absolute value one, if the signed scores in a set U are bounded by D, then for any positive r the number of standard r-sets in U is at least twice the binomial coefficient with top floor of half the size minus (r+1)(2D+3) and bottom r.
-/

namespace CrSpaced
open Finset Cr

variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {U : Finset V}
  {f : V → ℕ} {s : V → ℤ} {D : ℕ}

omit [DecidableEq V] in
lemma before_card (hf : Rank U f) {x : V} (hx : x ∈ U) :
    (U.filter fun y => f y < f x).card = f x := by
  have img : (U.filter fun y => f y < f x).image f = range (f x) := by
    ext k
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_filter.mp hy).2
    intro hk
    obtain ⟨y,hy,e⟩ := hf.atIdx _ (hk.trans (hf.lt hx))
    exact ⟨y,mem_filter.mpr ⟨hy,by rwa [e]⟩,e⟩
  have inj : Set.InjOn f (↑(U.filter fun y => f y < f x) : Set V) := by
    intro y hy z hz
    exact hf.inj (mem_filter.mp hy).1 (mem_filter.mp hz).1
  rw [← card_image_iff.mpr inj,img,card_range]

omit [DecidableEq V] in
lemma occurrence (hf : Rank U f) (A : Finset V) (ha : A ⊆ U) (k : ℕ) (hk : k < A.card) :
    ∃ x ∈ A, (A.filter fun y => f y < f x).card = k := by
  let g := fun x => (A.filter fun y => f y < f x).card
  have mono {x y : V} (hx : x ∈ A) (lt : f x < f y) : g x < g y := by
    apply card_lt_card
    refine ⟨?_,fun back => ?_⟩
    · intro z hz
      obtain ⟨h,l⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,l.trans lt⟩
    have z := (mem_filter.mp (back (mem_filter.mpr ⟨hx,lt⟩))).2
    exact (lt_irrefl _) z
  have inj : Set.InjOn g (↑A : Set V) := by
    intro x hx y hy eq
    rcases lt_trichotomy (f x) (f y) with lt|e|gt
    · exact ((mono hx lt).ne eq).elim
    · exact hf.inj (ha hx) (ha hy) e
    · exact ((mono hy gt).ne eq.symm).elim
  have eq : A.image g = range A.card := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_iff.mpr inj,card_range])
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply mem_range.mpr
    apply card_lt_card
    exact ⟨filter_subset _ _,fun back => lt_irrefl _ (mem_filter.mp (back hx)).2⟩
  exact mem_image.mp (show k ∈ A.image g by rw [eq]; exact mem_range.mpr hk)

omit [DecidableEq V] in
lemma signed_count (A : Finset V) (unit : ∀ x ∈ A, s x = 1 ∨ s x = -1)
    {b : ℤ} (hb : b = 1 ∨ b = -1) (bound : |∑ x ∈ A, s x| ≤ (D : ℤ) + 1) :
    |2 * ((A.filter fun x => s x = b).card : ℤ) - (A.card : ℤ)| ≤ (D : ℤ) + 1 := by
  have term (x) (hx : x ∈ A) : 2 * (if s x = b then (1 : ℤ) else 0) - 1 = b * s x := by
    rcases hb with p|p <;> rcases unit x hx with q|q <;> norm_num [p,q]
  have eq := sum_congr rfl term
  rw [sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_one,← mul_sum] at eq
  have ab : |b| = 1 := by rcases hb with rfl|rfl <;> norm_num
  rwa [eq,abs_mul,ab,one_mul]

lemma signed_prefix (hs : Skew S) (hf : Rank U f) (unit : ∀ x ∈ U, s x = 1 ∨ s x = -1)
    (edge : ∀ i ∈ U, ∀ j ∈ U, f i < f j → S i j = s i * s j)
    (hd : ∀ i ∈ U, |d S U i| ≤ (D:ℤ)) :
    |∑ x ∈ U, s x| ≤ (D:ℤ)+1 ∧
      ∀ i ∈ U, |∑ x ∈ U.filter (fun y => f y < f i), s x| ≤ (D:ℤ)+1 := by
  have row (i) (hi : i ∈ U) :
      s i * d S U i + (∑ x ∈ U, s x) =
        2 * (∑ x ∈ U.filter (fun y => f y < f i), s x) + s i := by
    have t (x) (hx : x ∈ U) :
        s i * S x i + s x =
          2 * (if f x < f i then s x else 0) + (if i = x then s i else 0) := by
      rcases lt_trichotomy (f x) (f i) with lt|e|gt
      · have ne : i ≠ x := fun e => lt.ne (congrArg f e.symm)
        rw [edge x hx i hi lt,if_pos lt,if_neg ne]
        rcases unit i hi with a|a <;> rw [a] <;> ring
      · have := hf.inj hx hi e
        subst x
        simp [hs.diag]
      have ne : i ≠ x := fun e => gt.ne (congrArg f e)
      rw [hs.skew x i,edge i hi x hx gt,if_neg gt.not_gt,if_neg ne]
      rcases unit i hi with a|a <;> rw [a] <;> ring
    have eq := sum_congr rfl t
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,← sum_filter,
      sum_ite_eq,if_pos hi] at eq
    exact eq
  have score (i) (hi : i ∈ U) : |s i * d S U i| ≤ (D:ℤ) := by
    have a : |s i| = 1 := by rcases unit i hi with e|e <;> simp [e]
    rw [abs_mul,a,one_mul]
    exact hd i hi
  have total : |∑ x ∈ U, s x| ≤ (D:ℤ)+1 := by
    rcases U.eq_empty_or_nonempty with emp|ne
    · simp [emp]; omega
    obtain ⟨i,hi,e⟩ := hf.atIdx 0 (card_pos.mpr ne)
    have t := row i hi
    simp only [e,Nat.not_lt_zero,filter_false,sum_empty,mul_zero,zero_add] at t
    have dd := abs_le.mp (score i hi)
    apply abs_le.mpr
    rcases unit i hi with q|q <;> omega
  refine ⟨total,fun i hi => ?_⟩
  have dd := abs_le.mp (score i hi)
  have a := abs_le.mp total
  have z := row i hi
  apply abs_le.mpr
  rcases unit i hi with q|q <;> omega

omit [DecidableEq V] in
lemma choose_rank (hf : Rank U f) (unit : ∀ x ∈ U, s x = 1 ∨ s x = -1)
    (total : |∑ x ∈ U, s x| ≤ (D:ℤ)+1)
    (initial : ∀ i ∈ U, |∑ x ∈ U.filter (fun y => f y < f i), s x| ≤ (D:ℤ)+1)
    (b : ℤ) (hb : b = 1 ∨ b = -1) (k : ℕ) (hk : k + (D+1) < U.card / 2) :
    ∃ x ∈ U, s x = b ∧ ((U.filter fun y => s y = b).filter fun y => f y < f x).card = k ∧
      2*k ≤ f x + (D+1) ∧ f x ≤ 2*k + (D+1) := by
  let A := U.filter fun y => s y = b
  have lg := abs_le.mp (signed_count U unit hb total)
  have ak : k < A.card := by unfold A; omega
  obtain ⟨x,hx,eq⟩ := occurrence hf A (filter_subset _ _) k ak
  obtain ⟨xu,sx⟩ := mem_filter.mp hx
  refine ⟨x,xu,sx,eq,?_⟩
  have z := signed_count (U.filter fun y => f y < f x)
    (fun i hi => unit i (mem_filter.mp hi).1) hb (initial x xu)
  have comm : ((U.filter fun y => f y < f x).filter fun y => s y = b) =
      A.filter fun y => f y < f x := by ext; simp only [A,mem_filter]; tauto
  rw [comm,eq,before_card hf xu] at z
  have := abs_le.mp z
  omega

set_option maxHeartbeats 1200000 in
theorem count (hs : Skew S) (cl : Clean S U) (D : ℕ) (hd : ∀ i ∈ U, |d S U i| ≤ (D:ℤ))
    {r : ℕ} (hr : 1 ≤ r) :
    2 * ((U.card / 2 - (r+1)*(2*D+3)).choose r) ≤ (copies S r U).card := by
  classical
  obtain ⟨f,s,img,unit,edge⟩ := carousel_clean_line hs cl
  have hf : Rank U f := ⟨img⟩
  obtain ⟨total,initial⟩ := signed_prefix hs hf unit edge hd
  let gap := 2*D+3
  let n := U.card / 2 - (r+1)*gap
  let P : Finset (Σ _ : Bool, Finset ℕ) :=
    univ.sigma fun _ => (range n).powersetCard r
  have size : P.card = 2 * n.choose r := by
    simp only [P,card_sigma,Fintype.sum_bool,card_powersetCard,card_range,two_mul]
  have mem (p : Σ _ : Bool, Finset ℕ) (hp : p ∈ P) :
      p.2 ⊆ range n ∧ p.2.card = r := by
    simpa [P,mem_powersetCard] using hp
  let w (p) (hp : p ∈ P) := p.2.orderEmbOfFin (mem p hp).2
  let k (p) (hp : p ∈ P) (j : Fin r) := w p hp j + j.val*gap
  have small (p) (hp : p ∈ P) (j : Fin r) : k p hp j + (D+1) < U.card / 2 := by
    have l : w p hp j < n := mem_range.mp ((mem p hp).1 (orderEmbOfFin_mem _ _ _))
    have g := Nat.mul_le_mul_right gap (show j.val ≤ r from j.isLt.le)
    unfold n at l
    rw [Nat.add_mul,one_mul] at l
    have h : D+1 ≤ gap := by unfold gap; omega
    unfold k
    omega
  choose q hq using fun p (hp : p ∈ P) (j : Fin r) =>
    choose_rank hf unit total initial (alt p.1.toNat j.val)
      (by unfold alt; split <;> simp) (k p hp j) (small p hp j)
  have inc (p) (hp : p ∈ P) : StrictMono (f ∘ q p hp) := by
    intro i j lt
    obtain ⟨_,_,_,_,a⟩ := hq p hp i
    obtain ⟨_,_,_,b,_⟩ := hq p hp j
    have l : w p hp i < w p hp j := (w p hp).strictMono lt
    have v : i.val*gap + gap ≤ j.val*gap := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right gap (Fin.lt_def.mp lt)
    have g : D+1 ≤ gap := by unfold gap; omega
    unfold k at a b
    simp only [Function.comp_apply]
    omega
  change 2 * n.choose r ≤ _
  rw [← size]
  refine card_le_card_of_injOn
    (fun p => if hp : p ∈ P then univ.image (q p hp) else ∅) ?_ ?_
  · intro p hp
    have hp' : p ∈ P := hp
    have inj : Function.Injective (q p hp') := fun i j e =>
      (inc p hp').injective (congrArg f e)
    simp only [hp',dif_pos]
    refine mem_copies.mpr ⟨?_,?_,Std.of_enum _ inj ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (hq p hp' i).1
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    intro i j lt
    rw [edge _ (hq p hp' i).1 _ (hq p hp' j).1 (inc p hp' lt),
      (hq p hp' i).2.1,(hq p hp' j).2.1,alt_rev p.1.toNat i.val,alt_trans]
  intro p hp t ht eq
  have hp' : p ∈ P := hp
  have ht' : t ∈ P := ht
  simp only [hp',ht',dif_pos] at eq
  have beq : f ∘ q p hp' = f ∘ q t ht' := by
    refine (StrictMono.range_inj (inc p hp') (inc t ht')).mp ?_
    have a := congrArg (fun A : Finset V => A.image f) eq
    simp only [image_image] at a
    simpa [Function.comp_def] using congrArg (fun A : Finset ℕ => (A : Set ℕ)) a
  have qe (i : Fin r) : q p hp' i = q t ht' i :=
    hf.inj (hq p hp' i).1 (hq t ht' i).1 (congrFun beq i)
  have bits : p.1 = t.1 := by
    let i : Fin r := ⟨0,hr⟩
    have a := (hq p hp' i).2.1
    rw [qe,(hq t ht' i).2.1] at a
    cases l : p.1 <;> cases h : t.1 <;> (first | rfl | norm_num [l,h,i,alt] at a)
  have ranks (i : Fin r) : w p hp' i = w t ht' i := by
    have a := (hq p hp' i).2.2.1
    rw [qe,bits,(hq t ht' i).2.2.1] at a
    exact Nat.add_right_cancel a.symm
  have sets : p.2 = t.2 := by
    apply coe_injective
    rw [← range_orderEmbOfFin p.2 (mem p hp').2,← range_orderEmbOfFin t.2 (mem t ht').2]
    exact congrArg Set.range (funext ranks)
  exact Sigma.ext bits (heq_of_eq sets)

end CrSpaced

namespace Cr
open Finset

variable {V : Type} [DecidableEq V] {U Y P : Finset V} {S : V → V → ℤ} {a z w : V}

/- If a weaker duplicate and its original lie on a triangle in the pool,
the fourth-point test makes the third vertex's column complementary. -/
private theorem duplicate_triangle (hs : Skew S) (cl : Clean S U)
    (sub : Y ⊆ U) (hr : Reg S Y) (hz : z ∈ U) (hw : w ∈ U) (dup : Dup S Y a z)
    (az : S a z = 1) (zw : S z w = 1) (wa : S w a = 1) :
    ∃ X ⊆ U, Y ⊆ X ∧ X.card = Y.card + 2 ∧ Reg S X := by
  have wy : w ∉ Y := by
    intro t
    have q := dup.2.2 w t (hs.ne wa)
    rw [hs.skew w z,zw,wa] at q
    omega
  have e (i : V) (hi : i ∈ Y) : S i w = - S i z := by
    by_cases ia : i = a
    · subst i
      rw [hs.skew a w,wa,az]
    have q := cl a (sub dup.1) z hz w hw i (sub hi)
      (hs.ne az) (hs.ne wa).symm (Ne.symm ia) (hs.ne zw)
      (ne_of_mem_of_not_mem hi dup.2.1).symm (ne_of_mem_of_not_mem hi wy).symm
    rw [pf,az,zw,hs.skew a w,wa,hs.skew z i,hs.skew w i,hs.skew a i,dup.2.2 i hi ia,
      one_mul,neg_one_mul,mul_one] at q
    rw [dup.2.2 i hi ia]
    have u := hs.unit i a ia
    have v := hs.unit i w (ne_of_mem_of_not_mem hi wy)
    rcases u with u|u <;> rcases v with v|v <;> norm_num [u,v] at q
    all_goals norm_num [u,v]
  have dw : d S Y w = - d S Y z := by
    unfold d
    rw [← sum_neg_distrib]
    exact sum_congr rfl e
  have out : z ∉ insert w Y := by simp [hs.ne zw,dup.2.1]
  refine ⟨insert z (insert w Y),insert_subset hz (insert_subset hw sub),
    fun _ h => mem_insert_of_mem (mem_insert_of_mem h),?_,?_⟩
  · rw [card_insert_of_notMem out,card_insert_of_notMem wy]
  intro i hi
  rw [d_plus S out,d_plus S wy]
  rcases mem_insert.mp hi with ei | h
  · subst i
    rw [hs.diag,hs.skew w z,zw,dup.delta hs hr,az]
    decide
  rcases mem_insert.mp h with ei | h
  · subst i
    rw [hs.diag,zw,dw,dup.delta hs hr,az]
    decide
  rw [hr i h,hs.skew z i,hs.skew w i,e i h]
  omega

/- Without such an extension the column of each weaker duplicate is
pointwise at least the original column. Sum the differences over the
class, where internal contributions cancel by skew symmetry. -/
private theorem duplicate_count (hs : Skew S) (cl : Clean S U)
    (sub : Y ⊆ U) (hr : Reg S Y) (D : ℕ) (hd : ∀ i ∈ U, |d S U i| ≤ (D:ℤ))
    (no : ∀ X ⊆ U, Y ⊆ X → X.card = Y.card + 2 → ¬ Reg S X)
    (ha : a ∈ Y) (hp : P ⊆ U) (spec : ∀ z ∈ P, Dup S Y a z ∧ S a z = 1) :
    P.card ≤ 2 * D := by
  have step (z) (hz : z ∈ P) : d S P z + (P.card : ℤ) ≤ 2 * D := by
    obtain ⟨dup,az⟩ := spec z hz
    have nonneg (i) (hi : i ∈ U) : 0 ≤ S i z - S i a := by
      by_cases ia : i = a
      · subst i
        rw [hs.diag,az]; decide
      by_cases iz : i = z
      · subst i
        rw [hs.diag,hs.skew z a,az]; decide
      by_contra bad
      have l := hs.unit i a ia
      have r := hs.unit i z iz
      obtain ⟨X,xu,yx,sz,rx⟩ := duplicate_triangle hs cl sub hr (hp hz) hi dup az
        (by rw [hs.skew z i]; omega) (by omega)
      exact no X xu yx sz rx
    have base : d S P a = -(P.card : ℤ) := by
      calc
        d S P a = ∑ _ ∈ P, (-1 : ℤ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [hs.skew i a,(spec i hi).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_neg_one]
    calc
      _ = ∑ i ∈ P, (S i z - S i a) := by
        rw [sum_sub_distrib]
        change _ = d S P z - d S P a
        rw [base,sub_neg_eq_add]
      _ ≤ ∑ i ∈ U, (S i z - S i a) :=
        sum_le_sum_of_subset_of_nonneg hp (fun i hi _ => nonneg i hi)
      _ = d S U z - d S U a := sum_sub_distrib _ _
      _ ≤ _ := by
        have zz := abs_le.mp (hd z (hp hz))
        have aa := abs_le.mp (hd a (sub ha))
        omega
  have zero : ∑ z ∈ P, d S P z = 0 := by
    have t : ∑ z ∈ P, d S P z = -∑ z ∈ P, d S P z := by
      unfold d
      conv => lhs; rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z _ => hs.skew i z
    omega
  by_cases pos : 0 < (P.card : ℤ)
  · have bound := sum_le_sum step
    rw [sum_add_distrib,zero,zero_add,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at bound
    have := le_of_mul_le_mul_left bound pos
    omega
  omega

theorem Clean.extend_large (hs : Skew S) (cl : Clean S U)
    (D : ℕ) (hd : ∀ i ∈ U, |d S U i| ≤ (D:ℤ))
    {r : ℕ} (ho : Odd r) (hb : 3 ≤ r) (hu : r*(1+4*D) < U.card)
    {Y : Finset V} (hy : Y ∈ copies S r U) : ∃ X ∈ copies S (r+2) U, Y ⊆ X := by
  classical
  obtain ⟨sub,sz,st⟩ := mem_copies.mp hy
  have oy : Odd Y.card := sz.symm ▸ ho
  have hr := st.reg hs oy (by omega)
  by_contra bad
  have no (X) (xu : X ⊆ U) (yx : Y ⊆ X) (cx : X.card = Y.card + 2) (rx : Reg S X) : False :=
    bad ⟨X,mem_copies.mpr ⟨xu,by omega,rx.std hs (card_pos.mp (by omega)) (cl.sub xu)⟩,yx⟩
  have rev : Clean (-S) U := by
    intro i hi j hj k hk l hl ij ik il jk jl kl
    simpa only [pf,Pi.neg_apply,neg_mul_neg] using cl i hi j hj k hk l hl ij ik il jk jl kl
  let A := fun a => U.filter fun z => Dup S Y a z ∧ S a z = 1
  let B := fun a => U.filter fun z => Dup S Y a z ∧ S a z = -1
  let F := fun a => insert a (A a ∪ B a)
  have size (a) (ha : a ∈ Y) : (F a).card ≤ 1 + 4 * D := by
    have pa : (A a).card ≤ 2 * D :=
      duplicate_count hs cl sub hr D hd no ha (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    have pb : (B a).card ≤ 2 * D := by
      refine duplicate_count hs.opp rev sub hr.opp D ?_ ?_ ha (filter_subset _ _) ?_
      · intro i hi
        rw [d_neg,abs_neg]
        exact hd i hi
      · intro X xu yx cx rx
        exact no X xu yx cx (by simpa only [neg_neg] using rx.opp)
      intro z hz
      obtain ⟨dup,az⟩ := (mem_filter.mp hz).2
      exact ⟨dup.opp,by change -S a z = 1; omega⟩
    unfold F
    have union_le := card_union_le (A a) (B a)
    have ins_le := card_insert_le a (A a ∪ B a)
    omega
  have cover : U ⊆ Y.biUnion F := by
    intro z hz
    by_cases zy : z ∈ Y
    · exact mem_biUnion.mpr ⟨z,zy,mem_insert_self _ _⟩
    obtain ⟨a,dup⟩ := hr.plus_dup hs oy (by omega) (cl.sub (insert_subset hz sub)) zy
    refine mem_biUnion.mpr ⟨a,dup.1,mem_insert_of_mem (mem_union.mpr ?_)⟩
    rcases hs.unit a z (ne_of_mem_of_not_mem dup.1 zy) with e|e
    · exact .inl (mem_filter.mpr ⟨hz,dup,e⟩)
    exact .inr (mem_filter.mpr ⟨hz,dup,e⟩)
  have bound := ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum size)
  rw [sum_const,smul_eq_mul,sz] at bound
  exact hu.not_ge bound

end Cr

theorem carousel_clean_lower_count {V : Type} [DecidableEq V] {S : V → V → ℤ}
    {U : Finset V} (hs : Cr.Skew S) (cl : Cr.Clean S U) (D : ℕ)
    (hd : ∀ i ∈ U, |Cr.d S U i| ≤ (D:ℤ)) {r : ℕ} (hr : 1 ≤ r) :
    2 * ((U.card / 2 - (r+1)*(2*D+3)).choose r) ≤ (Cr.copies S r U).card := by
  exact CrSpaced.count hs cl D hd hr
