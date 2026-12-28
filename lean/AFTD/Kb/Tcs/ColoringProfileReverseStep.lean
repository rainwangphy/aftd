import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph

/-!
# coloring_profile_reverse_step

Topic: information   Node: f2d96726afa0

Provenance: helper lemma. OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. After removing a row, bound the second-order error by the number of its hit pairs with no remaining row in common. Discount each first-order deletion term by the number of nonneighbors outside the row. Reinsert the rows inductively.

Use ReverseColor.Peels at z. From (F,L) one may pass to (insert V F,B) as follows. Put U equal to the union of F, I=V∩U, p=z|V∖U| and m=z|I|. For x in I let N(x) be the union of the rows of F containing x. Set dₓ=|(U∖V)∖N(x)|, D=Σ over x in I of dₓ/(1+zdₓ), and M=½Σ over x in I of |I∖N(x)|. Require p<1 and B≤(1−qp)L−qpm+q z²(qpD−(1−qp)M) for all real 0<q≤1. Peels z G B H A means (G,B) is obtained from (H,A) by zero or more such steps. For z>0 and 0<q≤1, suppose Peels z G E H A. Suppose any function satisfying Rec for H at qz has value strictly above qA on the union of H. If W satisfies Rec for G at qz and is nonnegative on every set, its value on the union of G is strictly above qE.
-/

namespace ReverseColor
open Finset ColoringProjection ColoringScan

variable {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    {z : ℝ} {W W' : Finset (Fin n) → ℝ}

lemma away (r : Rec F z W) (r' : Rec (insert R F) z W')
    {A : Finset (Fin n)} (dis : Disjoint A R) : W A = W' A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h,r.1,r'.1]
    have miss : x ∉ R := disjoint_left.mp dis hx
    have same : N (insert R F) x = N F x := by simp [N,filter_insert,miss]
    have smaller := erase_ssubset hx
    have tail : A.erase x \ N F x ⊂ A :=
      Finset.ssubset_of_subset_of_ssubset sdiff_subset smaller
    have old := r.2 (A.erase x) x (notMem_erase x A)
    have new := r'.2 (A.erase x) x (notMem_erase x A)
    rw [insert_erase hx] at old new
    rw [old,new,same,ih _ smaller (dis.mono_left smaller.1),ih _ tail (dis.mono_left tail.1)]

-- Peel a letter of the added row first. Its new deletion term is
-- evaluated entirely away from that row and hence uses the old value.
lemma eraseBound (zp : 0 < z) (r : Rec F z W) (r' : Rec (insert R F) z W')
    (nn : ∀ A, 0 ≤ W' A) :
    ∀ A, W' A ≤ W A ∧ ∀ B ⊆ A, W A ≤ W B := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have smaller (x : Fin n) (hx : x ∈ A) : A.erase x \ N F x ⊂ A :=
      Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hx)
    constructor
    · by_cases dis : Disjoint A R
      · exact (away r r' dis).ge
      obtain ⟨x,hx,hr⟩ := Finset.not_disjoint_iff.mp dis
      have more : N F x ⊆ N (insert R F) x := by
        intro y hy
        obtain ⟨S,hS,hsy⟩ := mem_biUnion.mp hy
        obtain ⟨hs,hxs⟩ := mem_filter.mp hS
        exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_insert_of_mem hs,hxs⟩,hsy⟩
      have outside : Disjoint (A.erase x \ N (insert R F) x) R := by
        refine disjoint_left.mpr ?_
        intro y hy hyr
        exact (mem_sdiff.mp hy).2 (includeN (mem_insert_self R F) hr hyr)
      have cmp : W (A.erase x \ N F x) ≤ W' (A.erase x \ N (insert R F) x) := by
        rw [← away r r' outside]
        exact (ih _ (smaller x hx)).2 _ (Finset.sdiff_subset_sdiff (Subset.refl _) more)
      have old := r.2 (A.erase x) x (notMem_erase x A)
      have new := r'.2 (A.erase x) x (notMem_erase x A)
      rw [insert_erase hx] at old new
      rw [new,old]
      exact sub_le_sub (ih _ (erase_ssubset hx)).1 (mul_le_mul_of_nonneg_left cmp zp.le)
    · intro B sub
      rcases sub.eq_or_ssubset with eq | lt
      · exact le_of_eq (congrArg W eq.symm)
      obtain ⟨x,hx,hb⟩ := exists_of_ssubset lt
      have lo := (nn _).trans (ih _ (smaller x hx)).1
      have step := r.2 (A.erase x) x (notMem_erase x A)
      rw [insert_erase hx] at step
      rw [step]
      exact (sub_le_self _ (mul_nonneg zp.le lo)).trans
        ((ih _ (erase_ssubset hx)).2 B (subset_erase.mpr ⟨sub,hb⟩))

lemma erasePos (zp : 0 < z) (r : Rec F z W) (r' : Rec (insert R F) z W')
    (nn : ∀ A, 0 ≤ W' A) : ∀ A, 0 ≤ W A :=
  fun A => (nn A).trans (eraseBound zp r r' nn A).1

end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {F : Finset (Finset (Fin n))} {R I B : Finset (Fin n)}
    {z : ℝ} {W W' : Finset (Fin n) → ℝ}

def useSet (F : Finset (Finset (Fin n))) := F.biUnion id

def misses (F : Finset (Finset (Fin n))) (I : Finset (Fin n)) : ℝ :=
  (∑ x ∈ I, ((I \ N F x).card : ℝ)) / 2

def unused (z : ℝ) (F : Finset (Finset (Fin n))) (B I : Finset (Fin n)) : ℝ :=
  ∑ x ∈ I, ((B \ N F x).card:ℝ) / (1 + z * ((B \ N F x).card:ℝ))

lemma absent {x : Fin n} (hx : x ∉ I) (hxF : x ∈ useSet F) :
    misses F (insert x I) = misses F I + ((I \ N F x).card:ℝ) := by
  have xx : x ∈ N F x := by
    obtain ⟨T,ht,hxt⟩ := mem_biUnion.mp hxF
    exact includeN ht hxt hxt
  have cnt (y : Fin n) :
      ((insert x I \ N F y).card:ℝ) =
      ((I \ N F y).card:ℝ) + (if y ∈ N F x then 0 else 1) := by
    by_cases hy : y ∈ N F x
    · have c : x ∈ N F y := covNeighbor hy
      rw [if_pos hy,add_zero,show insert x I \ N F y = I \ N F y by ext a; simp; grind]
    have c : x ∉ N F y := fun m => hy (covNeighbor m)
    have e : insert x I \ N F y = insert x (I \ N F y) := by ext a; simp; grind
    have nx : x ∉ I \ N F y := fun m => hx (mem_sdiff.mp m).1
    rw [if_neg hy,e,card_insert_of_notMem nx,Nat.cast_add,Nat.cast_one]
  have extra : (∑ y ∈ I, (if y ∈ N F x then (0 : ℝ) else 1)) =
      ((I \ N F x).card:ℝ) := by
    have f := sum_filter (fun y => y ∉ N F x) (fun _ : Fin n => (1:ℝ)) (s := I)
    rw [show I \ N F x = I.filter (fun y => y ∉ N F x) by ext; simp]
    simpa only [sum_const,nsmul_eq_mul,mul_one,ite_not] using f.symm
  have ex : insert x I \ N F x = I \ N F x := by ext a; simp; grind
  unfold misses
  rw [sum_insert hx,ex]
  have eq : (∑ y ∈ I, ((insert x I \ N F y).card:ℝ)) =
      (∑ y ∈ I, ((I \ N F y).card:ℝ)) + ((I \ N F x).card:ℝ) := by
    simp only [cnt,sum_add_distrib,extra]
  rw [eq]
  ring

lemma basic (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    (B I : Finset (Fin n)) :
    W B - z * (I.card:ℝ) ≤ W (B ∪ I) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,union_insert]
    by_cases c : x ∈ B ∪ I
    · rw [insert_eq_of_mem c]
      linarith only [zp,ih]
    have u : W ((B ∪ I) \ N F x) ≤ 1 :=
      (anti (empty_subset _)).trans_eq r.1
    rw [r.2 _ _ c]
    linarith only [ih,mul_le_mul_of_nonneg_left u zp.le]

lemma twoTerms (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    (dis : Disjoint I B) (live : I ⊆ useSet F) :
    W (B ∪ I) ≤ W B - z * ∑ x ∈ I, W (B \ N F x) + z^2 * misses F I := by
  induction I using Finset.induction_on with
  | empty => simp [misses]
  | @insert x I hx ih =>
    obtain ⟨xb,ib⟩ := disjoint_insert_left.mp dis
    obtain ⟨xf,fi⟩ := insert_subset_iff.mp live
    have n : x ∉ B ∪ I := by simp [xb,hx]
    have cost := basic zp r anti (B \ N F x) (I \ N F x)
    rw [show (B \ N F x) ∪ (I \ N F x) = (B ∪ I) \ N F x by ext; simp; tauto] at cost
    rw [union_insert,r.2 _ _ n,sum_insert hx,absent hx xf]
    linarith only [ih ib fi,mul_le_mul_of_nonneg_left cost zp.le]

lemma price (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    (B : Finset (Fin n)) :
    W B + z * (B.card:ℝ) * W B ≤ 1 := by
  induction B using Finset.induction_on with
  | empty => simp [r.1]
  | @insert x B hx ih =>
    have u : W (insert x B) ≤ W B := anti (subset_insert _ _)
    have v : W (insert x B) ≤ W (B \ N F x) := anti (sdiff_subset.trans (subset_insert _ _))
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [r.2 B x hx,ih,mul_le_mul_of_nonneg_left u
      (show 0 ≤ z*(B.card:ℝ) by positivity),mul_le_mul_of_nonneg_left v zp.le]

lemma priced (zp : 0 < z) (r : Rec F z W) (anti : Antitone W)
    {t : ℝ} (tz : z ≤ t) (B I : Finset (Fin n)) :
    (∑ x ∈ I, W (B \ N F x)) ≤ (I.card:ℝ) - z * unused t F B I := by
  have u (A : Finset (Fin n)) : W A ≤ 1 - z * ((A.card:ℝ) / (1+t*(A.card:ℝ))) := by
    have p : 0 < 1+z*(A.card:ℝ) := by positivity
    have d : W A ≤ 1/(1+z*(A.card:ℝ)) := (le_div_iff₀ p).mpr (by linarith only [price zp r anti A])
    have q := div_le_div_of_nonneg_left (show 0 ≤ (A.card:ℝ) by positivity) p
      (show 1+z*(A.card:ℝ) ≤ 1+t*(A.card:ℝ) from
        add_le_add_right (mul_le_mul_of_nonneg_right tz (by positivity)) 1)
    refine d.trans (le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left q zp.le) 1))
    field_simp
    linarith
  unfold unused
  rw [mul_sum]
  have h := sum_le_sum (s := I) (fun x _ => u (B \ N F x))
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] using h
end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    {z q : ℝ} {W W' : Finset (Fin n) → ℝ}

lemma offN {x : Fin n} (hx : x ∉ useSet F) : N F x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨T,hT,_⟩ := mem_biUnion.mp hy
  obtain ⟨ht,hxt⟩ := mem_filter.mp hT
  exact hx (mem_biUnion.mpr ⟨T,ht,hxt⟩)

lemma usedZero (r : Rec F z W) (zl : z < 1) (zero : W univ = 0) :
    W (useSet F) = 0 := by
  suffices h : ∀ A, useSet F ⊆ A → W A = 0 → W (useSet F) = 0 from
    h univ (subset_univ _) zero
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ha aa
    rcases ha.eq_or_ssubset with eq|ss
    · rw [eq,aa]
    obtain ⟨x,hx,miss⟩ := exists_of_ssubset ss
    have e := r.2 (A.erase x) x (notMem_erase x A)
    rw [insert_erase hx,offN miss,sdiff_empty,aa,← one_sub_mul] at e
    exact ih _ (erase_ssubset hx) (subset_erase.mpr ⟨ha,miss⟩)
      ((mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr zl).ne')

lemma liveRow (r : Rec F z W) (r' : Rec (insert R F) z W') :
    W' (useSet (insert R F)) =
      (1 - ((R \ useSet F).card:ℝ)*z)*W (useSet F \ R) -
      z * ∑ x ∈ R ∩ useSet F, W ((useSet F \ R) \ N F x) := by
  let U := useSet F
  have e : useSet (insert R F) = R ∪ U := by simp [useSet,U]
  have dr : Disjoint (U \ R) R :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hit (x : Fin n) (hx : x ∈ R) :
      (R ∪ U) \ N (insert R F) x = (U \ R) \ N F x := by
    have u : N (insert R F) x = R ∪ N F x := by
      simp [N,filter_insert,hx]
    rw [u]
    ext a
    simp
    tauto
  have term (x : Fin n) (hx : x ∈ R) :
      W' ((R ∪ U) \ N (insert R F) x) = W ((U \ R) \ N F x) := by
    rw [hit x hx,away r r' (dr.mono_left sdiff_subset)]
  have privateSum : (∑ x ∈ R \ U, W ((U \ R) \ N F x)) =
      ((R \ U).card:ℝ)*W (U \ R) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    rw [offN (mem_sdiff.mp hx).2,sdiff_empty]
  have er : W' (R ∪ U) = W' ((R ∪ U) \ R) -
      z * ∑ x ∈ (R ∪ U) ∩ R, W' ((R ∪ U) \ N (insert R F) x) :=
    coloring_profile_row_recurrence (F := insert R F) r'.2 (R ∪ U) R (mem_insert_self _ _)
  rw [e,er,show (R ∪ U) \ R = U \ R by ext a; simp; tauto,
      show (R ∪ U) ∩ R = R by ext a; simp,← away r r' dr,sum_congr rfl term,
      ← sum_inter_add_sum_sdiff R U,privateSum]
  unfold U
  ring
lemma backward (qp : 0 < q) (qb : q ≤ 1) (zp : 0 < z)
    (r : Rec F (q*z) W) (r' : Rec (insert R F) (q*z) W')
    (nn : ∀ A, 0 ≤ W' A) (pl : ((R \ useSet F).card:ℝ)*z < 1) :
    let I := R ∩ useSet F
    let p := ((R \ useSet F).card:ℝ)*z
    let m := (I.card:ℝ)*z
    let D := unused z F (useSet F \ R) I
    let M := misses F I
    (1-q*p)*W (useSet F) - q^2*p*m + q^2*z^2*(q*p*D-(1-q*p)*M)
      ≤ W' (useSet (insert R F)) := by
  let I := R ∩ useSet F
  let B := useSet F \ R
  have up := mul_pos qp zp
  have anti : Antitone W := fun {_ _} le => (eraseBound up r r' nn _).2 _ le
  have dis : Disjoint I B := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp b).2 (mem_inter.mp a).1
  have est := twoTerms up r anti dis inter_subset_right
  rw [show B ∪ I = useSet F by ext a; simp [B,I]; tauto] at est
  have val := priced up r anti (mul_le_of_le_one_left zp.le qb) B I
  have dp := (mul_le_of_le_one_left (by positivity : 0 ≤ ((R \ useSet F).card:ℝ)*z) qb).trans_lt pl
  dsimp only
  rw [liveRow r r']
  have e := mul_le_mul_of_nonneg_left est (sub_pos.mpr dp).le
  have f := mul_le_mul_of_nonneg_left val
    (show 0 ≤ q^2 * ((R \ useSet F).card:ℝ)*z^2 by positivity)
  dsimp [I,B] at e f
  linarith only [e,f]
end
end ReverseColor

namespace ReverseColor
open Finset ColoringProjection ColoringScan
noncomputable section
variable {n : ℕ}

def Step (z : ℝ) (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) (E L : ℝ) : Prop :=
  let I := R ∩ useSet F
  let p := ((R \ useSet F).card:ℝ)*z
  let m := (I.card:ℝ)*z
  let D := unused z F (useSet F \ R) I
  let M := misses F I
  p < 1 ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
    E ≤ (1-q*p)*L-q*p*m+q*z^2*(q*p*D-(1-q*p)*M)

inductive Peels (z : ℝ) :
    Finset (Finset (Fin n)) → ℝ → Finset (Finset (Fin n)) → ℝ → Prop where
  | done {F L} : Peels z F L F L
  | add {F H R E L A} : Peels z F L H A → Step z F R E L → Peels z (insert R F) E H A

variable {G H F : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    {z q E A L : ℝ} {W : Finset (Fin n) → ℝ}

set_option maxHeartbeats 800000 in
lemma stepScalar {p m M D : ℝ} (mn : 0 ≤ M)
    (test : E ≤ (1-p)*L-p*m) (pairs : (1-p)*M ≤ p*D)
    (cost : z^2*M ≤ p*(L+m)) (qp : 0 < q) (qb : q ≤ 1) :
    E ≤ (1-q*p)*L-q*p*m+q*z^2*(q*p*D-(1-q*p)*M) := by
  have c := (mul_le_of_le_one_left (mul_nonneg (sq_nonneg z) mn) qb).trans cost
  linarith only [test,mul_le_mul_of_nonneg_left pairs (show 0 ≤ q^2*z^2 by positivity),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr qb)]
lemma gridStep (al : Allows z E L R.card)
    (pairs : (1-((R \ useSet F).card:ℝ)*z)*misses F (R ∩ useSet F) ≤
      ((R \ useSet F).card:ℝ)*z*unused z F (useSet F \ R) (R ∩ useSet F))
    (cost : z^2*misses F (R ∩ useSet F) ≤
      ((R \ useSet F).card:ℝ)*z*(L+((R ∩ useSet F).card:ℝ)*z)) (zp : 0 < z) :
    Step z F R E L := by
  have sub := card_le_card (show R \ useSet F ⊆ R from sdiff_subset)
  have ht := al.2.2.2 _ (card_le_card (show R ∩ useSet F ⊆ R from inter_subset_left))
  have split : ((R \ useSet F).card:ℝ) + ((R ∩ useSet F).card:ℝ) = R.card := by
    exact_mod_cast card_sdiff_add_card_inter R (useSet F)
  refine ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) zp.le).trans_lt al.1, ?_⟩
  intro q qp qb
  apply stepScalar (by unfold misses; positivity) _ pairs cost qp qb
  rw [← split] at ht
  linarith only [ht]

set_option maxHeartbeats 1500000 in
lemma fromPeels (hp : Peels z G E H A) (qp : 0 < q) (qb : q ≤ 1) (zp : 0 < z)
    (recW : Rec G (q*z) W) (nn : ∀ U, 0 ≤ W U)
    (last : ∀ W₀, Rec H (q*z) W₀ → q*A < W₀ (useSet H)) : q*E < W (useSet G) := by
  induction hp generalizing W with
  | done => exact last W recW
  | @add F H R E L A hp step ih =>
    obtain ⟨W₀,_,r₀⟩ := coloring_profile_indep_recurrence F (q*z)
    have r : Rec F (q*z) W₀ := r₀
    obtain ⟨pl,grid⟩ := step
    have val := ih r (erasePos (mul_pos qp zp) r recW nn) last
    have pc := (mul_le_of_le_one_left (by positivity : 0 ≤ ((R \ useSet F).card:ℝ)*z) qb).trans_lt pl
    have strictVal := mul_lt_mul_of_pos_left val (sub_pos.mpr pc)
    have aux := backward qp qb zp r recW nn pl
    have test := mul_le_mul_of_nonneg_left (grid q qp qb) qp.le
    dsimp only at aux
    linarith only [strictVal,aux,test]
end
end ReverseColor

open Finset ColoringProjection ReverseColor in
theorem coloring_profile_reverse_step {n : ℕ} {G H : Finset (Finset (Fin n))}
    {z q E A : ℝ} {W : Finset (Fin n) → ℝ}
    (hp : Peels z G E H A) (qp : 0 < q) (qb : q ≤ 1) (zp : 0 < z)
    (recW : Rec G (q*z) W) (nn : ∀ U, 0 ≤ W U)
    (last : ∀ W₀, Rec H (q*z) W₀ → q*A < W₀ (useSet H)) : q*E < W (useSet G) := by
  exact fromPeels hp qp qb zp recW nn last
