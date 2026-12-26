import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.PlanarNearSignedGapImpliesRetainedTriangleCoarsening
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# near_square_signed_gap_iff_large_pair_preserves_minimality

Topic: elementary_number_theory   Node: dc8b2e60a4de

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Auxiliary result on the six-site signed length question. The conversion between indexed multiplicities and multisets generalizes the proof of planar_five_near_extremal_atom_has_weighted_pair.

Let n≥4 and m≥2 be natural numbers. Let P index n pairwise distinct nonzero integer sites in the closed square of radius m. Suppose x assigns strictly positive integer counts to these sites, their weighted sum is zero and L, the sum of the counts, is at least 4m²−2m. The following are equivalent. There is an ordered pair of indices a,b of positive determinant such that every integer zero relation y satisfying 0≤yᵢ≤xᵢ off a,b has signed length at most zero or at least L. There is an ordered pair a,b of determinant strictly greater than m² such that every integer zero relation y satisfying 0≤yᵢ≤xᵢ off a,b is either zero or x. The pairs may differ.
-/

open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace SquareGapTransfer

private theorem align (m x y u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (big : m < |x| + |y|) (fits : |u*x+v*y| ≤ m) :
    (x ≤ 0 ∧ 0 ≤ y) ∨ (y ≤ 0 ∧ 0 ≤ x) := by
  rw [abs_le] at fits
  by_cases hx : 0 ≤ x
  · by_cases hy : y ≤ 0
    · exact Or.inr ⟨hy,hx⟩
    have hy' : 0 ≤ y := by omega
    rw [abs_of_nonneg hx, abs_of_nonneg hy'] at big
    nlinarith [mul_nonneg (show 0 ≤ u-1 by omega) hx,
      mul_nonneg (show 0 ≤ v-1 by omega) hy']
  · by_cases hy : 0 ≤ y
    · exact Or.inl ⟨by omega,hy⟩
    have hx' : x ≤ 0 := by omega
    have hy' : y ≤ 0 := by omega
    rw [abs_of_nonpos hx', abs_of_nonpos hy'] at big
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u-1 by omega) hx',
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v-1 by omega) hy']

private theorem noMixed (m : ℕ) (a b z : ℤ×ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hz : z ∈ int_box_two m)
    (large : (m:ℤ)^2 < davenport_det a b) (u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (xx : z.1 = u*a.1+v*b.1) (yy : z.2 = u*a.2+v*b.2) : False := by
  have bd (p : ℤ×ℤ) (h : p ∈ int_box_two m) : |p.1| ≤ (m:ℤ) ∧ |p.2| ≤ (m:ℤ) := by
    simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using h
  obtain ⟨ax,ay⟩ := bd a ha
  obtain ⟨bx,by'⟩ := bd b hb
  obtain ⟨zx,zy⟩ := bd z hz
  rw [xx] at zx
  rw [yy] at zy
  unfold davenport_det at large
  have lx : |a.1*b.2| ≤ (m:ℤ)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ax by' (abs_nonneg _) (by positivity)
  have ly : |a.2*b.1| ≤ (m:ℤ)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ay bx (abs_nonneg _) (by positivity)
  rw [abs_le] at lx ly
  have pos : 0 < a.1*b.2 := by omega
  have neg : a.2*b.1 < 0 := by omega
  have big : (m:ℤ)^2 < |a.1| * |b.2| + |a.2| * |b.1| := by
    rw [←abs_mul,←abs_mul,abs_of_pos pos,abs_of_neg neg]
    omega
  have h1 : (m:ℤ) < |a.1|+|b.1| := by
    by_contra! h
    nlinarith only [big,mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m),
      mul_le_mul_of_nonneg_left by' (abs_nonneg a.1),mul_le_mul_of_nonneg_right ay (abs_nonneg b.1)]
  have h2 : (m:ℤ) < |a.2|+|b.2| := by
    by_contra! h
    nlinarith only [big,mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m),
      mul_le_mul_of_nonneg_left bx (abs_nonneg a.2),mul_le_mul_of_nonneg_right ax (abs_nonneg b.2)]
  have first := align _ _ _ _ _ hu hv h1 zx
  have second := align _ _ _ _ _ hu hv h2 zy
  rcases first with ⟨f,g⟩|⟨g,f⟩ <;> rcases second with ⟨h,i⟩|⟨i,h⟩
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg f i)) pos
  · exact (not_lt_of_ge (mul_nonneg h g)) neg
  · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h g)) neg
  · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos f i)) pos

private theorem sum_fin_remove_two {n : ℕ} (a b : Fin n) (ne : a ≠ b) (g : Fin n → ℤ) :
    (∑ i,g i) = g a+g b+∑ i ∈ (Finset.univ.erase a).erase b,g i := by
  have e := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  have f := Finset.sum_erase_add (Finset.univ.erase a) g (show b ∈ Finset.univ.erase a by simp [ne.symm])
  omega


private def kernel {n : ℕ} (P : Fin n → ℤ×ℤ) (y : Fin n → ℤ) : Prop :=
  (∑ i, y i*(P i).1) = 0 ∧ (∑ i,y i*(P i).2) = 0

private theorem bigPair {n : ℕ} (m : ℕ) (P : Fin n → ℤ×ℤ)
    (box : ∀ i,P i ∈ int_box_two m) (x : Fin n → ℤ) (zx : kernel P x)
    (a b p : Fin n) (u v k : Fin n → ℤ) (ab : a ≠ b)
    (large : (m:ℤ)^2 < davenport_det (P a) (P b))
    (pr : davenport_triangle_weight (P a) (P b) (P p)=1)
    (ka : k a=0) (kb : k b=0) (kp : k p=1) (nn : ∀ i,0 ≤ k i)
    (rep : ∀ i,square_swap_rep (P a) (P b) (P p) (P i) (u i) (v i) (k i))
    (ck : ∑ i, x i*k i=davenport_det (P a) (P b))
    (mix : ∀ i,i≠a → i≠b → i≠p → k i=0 → 0 < u i ∧ 0 < v i) :
    ∀ y : Fin n → ℤ, (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ x i) →
      kernel P y → y=0 ∨ y=x := by
  let D := davenport_det (P a) (P b)
  have dp : 0 < D := lt_of_le_of_lt (sq_nonneg _) large
  have kp' (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) : 0 < k i := by
    by_contra! h
    have ki := le_antisymm h (nn i)
    have ip : i ≠ p := fun e => by rw [e,kp] at ki; omega
    obtain ⟨hu,hv⟩ := mix i ia ib ip ki
    obtain ⟨xx,yy⟩ := rep i
    rw [ki,zero_mul,add_zero] at xx yy
    exact noMixed m _ _ _ (box a) (box b) (box i) large _ _ hu hv xx yy
  let score (w : Fin n → ℤ) := ∑ i,w i*k i
  have check (w : Fin n → ℤ) (nw : ∀ i,i≠a → i≠b → 0 ≤ w i)
      (zw : kernel P w) : w=0 ∨ D ≤ score w := by
    have term (i : Fin n) : 0 ≤ w i*k i := by
      by_cases ia : i=a
      · simp [ia,ka]
      by_cases ib : i=b
      · simp [ib,kb]
      exact mul_nonneg (nw i ia ib) (nn i)
    have sw : 0 ≤ score w := Finset.sum_nonneg (fun i _ => term i)
    by_cases h : score w=0
    · left
      have other (i : Fin n) (ia : i≠a) (ib : i≠b) : w i=0 := by
        have t : w i*k i ≤ score w :=
          Finset.single_le_sum (f:=fun j => w j*k j) (fun j _ => term j) (Finset.mem_univ i)
        by_contra ne
        have := mul_pos (lt_of_le_of_ne (nw i ia ib) (Ne.symm ne)) (kp' i ia ib)
        omega
      have vanish (f : Fin n → ℤ) (z : (∑ i,w i*f i)=0) :
          w a*f a + w b*f b = 0 := by
        rw [sum_fin_remove_two a b ab] at z
        have hsum : (∑ i ∈ (Finset.univ.erase a).erase b,w i*f i)=0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hi
          rw [other i hi.2 hi.1,zero_mul]
        rw [hsum,add_zero] at z
        exact z
      have xx := vanish (fun i => (P i).1) zw.1
      have yy := vanish (fun i => (P i).2) zw.2
      have wa : w a*D=0 := by
        dsimp [D,davenport_det]
        linear_combination (P b).2*xx - (P b).1*yy
      have wb : w b*D=0 := by
        dsimp [D,davenport_det]
        linear_combination (P a).1*yy - (P a).2*xx
      funext i
      change w i=0
      by_cases ia : i=a
      · rw [ia];exact (mul_eq_zero.mp wa).resolve_right dp.ne'
      by_cases ib : i=b
      · rw [ib];exact (mul_eq_zero.mp wb).resolve_right dp.ne'
      exact other i ia ib
    right
    have coord (f : (ℤ×ℤ) → ℤ)
        (r : ∀ i,f (P i)=u i*f (P a)+v i*f (P b)+k i*f (P p))
        (z : (∑ i,w i*f (P i))=0) :
        0=(∑ i,w i*u i)*f (P a)+(∑ i,w i*v i)*f (P b)+score w*f (P p) := by
      dsimp [score]
      rw [←z,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,
        ←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [r i]
      ring
    have dvd := davenport_triangle_weight_dvd_third_coefficient (P a) (P b) (P p) 0
      _ _ (score w) (coord Prod.fst (fun i => (rep i).1) zw.1)
        (coord Prod.snd (fun i => (rep i).2) zw.2)
    rw [pr,mul_one] at dvd
    have d0 : davenport_triangle_weight (P a) (P b) 0 = D.natAbs := by
      simp [davenport_triangle_weight,davenport_det,D]
    rw [d0] at dvd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr h) dvd
    omega
  intro y ly zy
  rcases check y (fun i ia ib => (ly i ia ib).1) zy with eq|hy
  · exact Or.inl eq
  have z : kernel P (x-y) := by
    constructor <;> simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,zx.1,zx.2,zy.1,zy.2,sub_zero]
  rcases check (x-y) (fun i ia ib => sub_nonneg.mpr (ly i ia ib).2) z with eq|hc
  · exact Or.inr (sub_eq_zero.mp eq).symm
  have sub : score (x-y)=D-score y := by
    simp only [score,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,ck,D]
  omega

private theorem rotate {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (P : Fin n → ℤ×ℤ)
    (box : ∀ i,P i∈int_box_two m) (x u v k : Fin n → ℤ) (a b p : Fin n)
    (zx : kernel P x) (near : 4*(m:ℤ)^2-2*m ≤ ∑ i,x i)
    (ab : a ≠ b) (pa : p ≠ a) (pb : p ≠ b)
    (xp : ∀ i,0 < x i) (pos : ∀ i,0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ k i)
    (ca : u a=1 ∧ v a=0 ∧ k a=0) (cb : u b=0 ∧ v b=1 ∧ k b=0) (cp : u p=0 ∧ v p=0 ∧ k p=1)
    (rep : ∀ i,square_swap_rep (P a) (P b) (P p) (P i) (u i) (v i) (k i))
    (cu : ∑ i,x i*u i=davenport_det (P b) (P p)) (cv : ∑ i,x i*v i=davenport_det (P p) (P a))
    (ck : ∑ i,x i*k i=davenport_det (P a) (P b))
    (pr : davenport_triangle_weight (P a) (P b) (P p)=1)
    (mixed : ∀ i,i ≠ a → i ≠ b → i ≠ p →
      (0 < u i ∧ 0 < v i) ∨ (0 < v i ∧ 0 < k i) ∨ (0 < k i ∧ 0 < u i)) :
    ∃ i j,(m:ℤ)^2 < davenport_det (P i) (P j) ∧
      ∀ y : Fin n → ℤ, (∀ t,t ≠ i → t ≠ j → 0 ≤ y t ∧ y t ≤ x t) →
        kernel P y → y=0 ∨ y=x := by
  have large : (m:ℤ)^2 < davenport_det (P a) (P b) ∨
      (m:ℤ)^2 < davenport_det (P b) (P p) ∨ (m:ℤ)^2 < davenport_det (P p) (P a) := by
    have l : (∑ i,x i) ≤ (∑ i,x i*u i)+(∑ i,x i*v i)+(∑ i,x i*k i) := by
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hi : 1 ≤ u i+v i+k i := by
        by_cases ia : i=a
        · rw [ia,ca.1,ca.2.1,ca.2.2];decide
        by_cases ib : i=b
        · rw [ib,cb.1,cb.2.1,cb.2.2];decide
        by_cases ip : i=p
        · rw [ip,cp.1,cp.2.1,cp.2.2];decide
        have mix := mixed i ia ib ip
        have hp := pos i
        omega
      rw [←mul_add,←mul_add]
      exact le_mul_of_one_le_right (xp i).le hi
    rw [cu,cv,ck] at l
    have ml : (2:ℤ)≤ m := by exact_mod_cast hm
    have bound : 3*(m:ℤ)^2 ≤ 4*(m:ℤ)^2-2*m := by nlinarith
    by_contra! small
    have r1 : davenport_det (P a) (P b)=(m:ℤ)^2 := by omega
    have r2 : davenport_det (P b) (P p)=(m:ℤ)^2 := by omega
    have r3 : davenport_det (P p) (P a)=(m:ℤ)^2 := by omega
    simp only [davenport_triangle_weight,r1,r2,r3,Nat.gcd_self] at pr
    have gt : 1 < (m:ℤ)^2 := by nlinarith
    omega
  rcases large with q|q|q
  · refine ⟨a,b,q,bigPair m P box x zx a b p u v k ab q pr ca.2.2 cb.2.2 cp.2.2
        (fun i => (pos i).2.2) rep ck ?_⟩
    intro i ia ib ip h
    have mix := mixed i ia ib ip
    omega
  · have wt : davenport_triangle_weight (P b) (P p) (P a)=1 := by
      simpa only [davenport_triangle_weight,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using pr
    refine ⟨b,p,q,bigPair m P box x zx b p a v k u pb.symm q wt cb.1 cp.1 ca.1
        (fun i => (pos i).1) ?_ cu ?_⟩
    · intro i
      obtain ⟨e,f⟩ := rep i
      exact ⟨by linarith only [e],by linarith only [f]⟩
    intro i ib ip ia h
    have mix := mixed i ia ib ip
    omega
  · have wt : davenport_triangle_weight (P p) (P a) (P b)=1 := by
      simpa only [davenport_triangle_weight,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using pr
    refine ⟨p,a,q,bigPair m P box x zx p a b k u v pa q wt cp.2.1 ca.2.1 cb.2.1
        (fun i => (pos i).2.1) ?_ cv ?_⟩
    · intro i
      obtain ⟨e,f⟩ := rep i
      exact ⟨by linarith only [e],by linarith only [f]⟩
    intro i ip ia ib h
    have mix := mixed i ia ib ip
    omega

private theorem fin_multiset_count_dot {n : ℕ} (V : Multiset (Fin n)) (f : Fin n → ℤ) :
    (∑ i,(V.count i:ℤ)*f i)=(V.map f).sum := by
  classical
  induction V using Multiset.induction_on with
  | empty => simp
  | cons k V ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [←ih]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [eq_comm,add_comm]

private theorem fin_multiset_expansion_count {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (k : Fin n) :
    (∑ i ∈ s,Multiset.replicate (c i) i).count k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s nv ih =>
    rw [Finset.sum_insert nv,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases e : v=k
    · subst v;simp [nv]
    · simp [e,Ne.symm e]

private theorem transfer {n : ℕ} (hn : 4 ≤ n)
    (m : ℕ) (hm : 2 ≤ m) (P : Fin n → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i∈int_box_two m) (c : Fin n → ℕ) (pos : ∀ i,0 < c i)
    (nz : ∀ i,P i ≠ 0) (zero : kernel P (fun i => (c i:ℤ)))
    (a b : Fin n) (ab : a ≠ b) (dp : 0 < davenport_det (P a) (P b)) (L : ℤ)
    (len : ∑ i,(c i:ℤ)=L) (near : 4*(m:ℤ)^2-2*m ≤ L)
    (gap : ∀ y : Fin n → ℤ, kernel P y →(∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i) :
    ∃ i j,(m:ℤ)^2 < davenport_det (P i) (P j) ∧
      ∀ y : Fin n → ℤ, (∀ t,t ≠ i → t ≠ j → 0 ≤ y t ∧ y t ≤ c t) →
        kernel P y → y=0 ∨ y=(fun t => (c t:ℤ)) := by
  classical
  let S := (Finset.univ.erase a).erase b
  let I := ∑ i ∈ S,Multiset.replicate (c i) i
  let O := I.map P
  have memS (i : Fin n) : i ∈ S ↔ i ≠ a ∧ i ≠ b := by simp [S,and_comm]
  have ci (k : Fin n) : I.count k=if k∈S then c k else 0 := fin_multiset_expansion_count S c k
  let lift (u v : ℤ) (V : Multiset (Fin n)) (i : Fin n) : ℤ :=
    if i=a then u else if i=b then v else V.count i
  have dot (u v : ℤ) (V : Multiset (Fin n)) (le : V ≤ I) (f : Fin n → ℤ) :
      (∑ i,lift u v V i*f i)=u*f a+v*f b+(V.map f).sum := by
    have za : V.count a=0 := Nat.le_zero.mp ((Multiset.count_le_of_le a le).trans (by rw [ci,if_neg (by simp [memS])]))
    have zb : V.count b=0 := Nat.le_zero.mp ((Multiset.count_le_of_le b le).trans (by rw [ci,if_neg (by simp [memS])]))
    rw [←fin_multiset_count_dot, sum_fin_remove_two a b ab (fun i => lift u v V i*f i),
      sum_fin_remove_two a b ab (fun i => (V.count i:ℤ)*f i),za,zb]
    simp only [lift,if_pos rfl,if_neg ab.symm,Nat.cast_zero,zero_mul,add_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ia,ib⟩ := (memS i).mp hi
    simp [ia,ib]
  have forms (u v : ℤ) (V : Multiset (Fin n)) (le : V ≤ I) :
      (∑ i,lift u v V i*(P i).1)=u*(P a).1+v*(P b).1+(V.map P).sum.1 ∧
      (∑ i,lift u v V i*(P i).2)=u*(P a).2+v*(P b).2+(V.map P).sum.2 ∧
      (∑ i,lift u v V i)=u+v+(V.map P).card := by
    have sx : ((V.map P).map (AddMonoidHom.fst ℤ ℤ)).sum=(V.map P).sum.1 := (map_multiset_sum ..).symm
    have sy : ((V.map P).map (AddMonoidHom.snd ℤ ℤ)).sum=(V.map P).sum.2 := (map_multiset_sum ..).symm
    rw [Multiset.map_map] at sx sy
    refine ⟨(dot u v V le (fun i => (P i).1)).trans (congrArg (_+·) sx),
      (dot u v V le (fun i => (P i).2)).trans (congrArg (_+·) sy),?_⟩
    simpa using dot u v V le (fun _ => (1:ℤ))
  have orig : lift (c a) (c b) I=(fun i => (c i:ℤ)) := by
    funext i
    by_cases ia : i=a
    · subst i;simp [lift]
    by_cases ib : i=b
    · subst i;simp [lift,ia]
    simp [lift,ia,ib,ci,(memS i).mpr ⟨ia,ib⟩]
  obtain ⟨fx,fy,fl⟩ := forms (c a) (c b) I le_rfl
  rw [orig] at fx fy fl
  obtain ⟨zx,zy⟩ := zero
  have memb (i : Fin n) : i ∈ I ↔ i ∈ S := by
    rw [←Multiset.count_pos,ci];by_cases yes : i ∈ S <;> simp [yes,pos]
  have mp (i : Fin n) (si : i∈S) : P i ∈ O := mem_map_of_mem _ ((memb i).mpr si)
  have cardS : 2 ≤ S.card := by dsimp [S];rw [Finset.card_erase_of_mem (by simp [Ne.symm ab]),Finset.card_erase_of_mem (Finset.mem_univ a)];simp;omega
  have mo (q) (qo : q∈O) : ∃ i∈S,P i=q := by
    obtain ⟨i,hi,e⟩ := mem_map.mp qo;exact ⟨i,(memb i).mp hi,e⟩
  have existsOther (q) (qo : q∈O) : ∃ z∈O,z ≠ q := by
    obtain ⟨i,si,rfl⟩ := mo q qo
    have card := Finset.card_erase_of_mem si
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
    obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
    exact ⟨P j,mp j js,inj.ne ji⟩
  have ogap : ∀ U ≤ O,∀ u v : ℤ,u*(P a).1+v*(P b).1+U.sum.1=0 →
      u*(P a).2+v*(P b).2+U.sum.2=0 → 0 < u+v+U.card → L ≤ u+v+U.card := by
    intro U hu u v xx yy pp
    obtain ⟨V,le,rfl⟩ := submultiset_lifts_through_map P I U hu
    obtain ⟨dx,dy,dl⟩ := forms u v V le
    have ker : kernel P (lift u v V) := ⟨dx.trans xx,dy.trans yy⟩
    have sel := gap (lift u v V) ker (by
      intro i ia ib
      have hi := Multiset.count_le_of_le i le
      rw [ci,if_pos ((memS i).mpr ⟨ia,ib⟩)] at hi
      simp [lift,ia,ib,hi])
    rw [dl] at sel
    omega
  obtain ⟨p,po,pr,d2,d3,u,v,k,rep,cu,cv,ck,pc,mixed⟩ :=
    planar_near_signed_gap_implies_retained_triangle_coarsening m hm (P a) (P b) (box a) (box b) O
      (fun q h => by obtain ⟨i,_,rfl⟩ := mo _ h;exact box i)
      (fun q h => by obtain ⟨i,hi,rfl⟩ := mo _ h;obtain ⟨ia,ib⟩ := (memS _).mp hi;exact ⟨inj.ne ia,inj.ne ib,nz i⟩)
      existsOther _ rfl dp (c a) (c b) L (fx.symm.trans zx) (fy.symm.trans zy) (fl.symm.trans len) ogap near
  obtain ⟨i,si,rfl⟩ := mo p po
  obtain ⟨ia,ib⟩ := (memS i).mp si
  let ext (r s : ℤ) (f : ℤ×ℤ→ℕ) (j : Fin n) : ℤ := if j=a then r else if j=b then s else f (P j)
  have unchanged (r s : ℤ) (f : ℤ×ℤ→ℕ) (j : Fin n) (a' : j ≠ a) (b' : j ≠ b) :
      ext r s f j=(f (P j):ℤ) := by simp [ext,a',b']
  have mass (r s : ℤ) (f : ℤ×ℤ→ℕ) :
      (∑ j,(c j:ℤ)*ext r s f j)=(c a:ℤ)*r+(c b:ℤ)*s+((O.map f).sum:ℤ) := by
    have val (V : Multiset (Fin n)) : ((V.map P).map f).sum = (V.map (fun i => f (P i))).sum := by rw [map_map];rfl
    have cast (V : Multiset (Fin n)) : (((V.map (fun i => f (P i))).sum:ℕ):ℤ)=(V.map (fun i => (f (P i):ℤ))).sum := by
      induction V using Multiset.induction_on with
      | empty => simp
      | cons j V ih => simp [ih]
    have e := fin_multiset_count_dot I (fun j => (f (P j):ℤ))
    change _ = _+_+((((I.map P).map f).sum:ℕ):ℤ)
    rw [val,cast,←e,sum_fin_remove_two a b ab (fun j => (c j:ℤ)*ext r s f j),
      sum_fin_remove_two a b ab (fun j => (I.count j:ℤ)*(f (P j):ℤ))]
    simp only [ext,if_pos rfl,if_neg ab.symm,ci,if_neg (by simp [S] : a∉S),
      if_neg (by simp [S] : b∉S),Nat.cast_zero,zero_mul,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj;obtain ⟨ja,jb⟩ := (memS j).mp hj
    simp [ja,jb,show j∈S from hj]
  refine rotate m hm P box (fun j => (c j:ℤ)) (ext 1 0 u) (ext 0 1 v) (ext 0 0 k) a b i ⟨zx,zy⟩ (len.symm ▸ near)
    ab ia ib (fun j => by exact_mod_cast pos j) ?_ (by simp [ext]) (by simp [ext,ab.symm]) (by simp [ext,ia,ib,pc.1,pc.2.1,pc.2.2]) ?_
    (by rw [mass];simpa using cu) (by rw [mass];simpa using cv) (by rw [mass];simpa using ck) pr ?_
  · intro j;by_cases ja : j=a <;> by_cases jb : j=b <;> simp [ext,ja,jb,Ne.symm ab]
  · intro j;by_cases ja : j=a
    · subst j;simp [square_swap_rep,ext]
    by_cases jb : j=b
    · subst j;simp [square_swap_rep,ext,ab.symm]
    simpa only [ext,if_neg ja,if_neg jb] using rep (P j) (mp j ((memS j).mpr ⟨ja,jb⟩))
  · intro j ja jb ji
    have m := (mixed (P j) (mp j ((memS j).mpr ⟨ja,jb⟩)) (inj.ne ji)).2
    simp only [ext,if_neg ja,if_neg jb,Nat.cast_pos];exact m

end SquareGapTransfer

open SquareGapTransfer

theorem near_square_signed_gap_iff_large_pair_preserves_minimality
    {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (hm : 2 ≤ m) (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (inj : Function.Injective P) (pos : ∀ i,0 < x i)
    (box : ∀ i,P i ∈ int_box_two m) (nz : ∀ i,P i ≠ 0)
    (sx : (∑ i,x i*(P i).1)=0) (sy : (∑ i,x i*(P i).2)=0)
    (near : 4*(m:ℤ)^2-2*m ≤ ∑ i,x i) :
    (∃ a b,0 < davenport_det (P a) (P b) ∧
      ∀ y : Fin n → ℤ, (∀ i,i≠a → i≠b → 0 ≤ y i ∧ y i ≤ x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 →
        (∑ i,y i) ≤ 0 ∨ (∑ i,x i) ≤ ∑ i,y i) ↔
    ∃ a b,(m:ℤ)^2 < davenport_det (P a) (P b) ∧
      ∀ y : Fin n → ℤ, (∀ i,i≠a → i≠b → 0 ≤ y i ∧ y i ≤ x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x := by
  constructor
  · rintro ⟨a,b,dp,gap⟩
    have ab : a ≠ b := by
      rintro rfl
      simp [davenport_det,mul_comm] at dp
    let c (i : Fin n) := (x i).toNat
    have eq : (fun i => (c i:ℤ))=x := by
      funext i
      exact Int.toNat_of_nonneg (pos i).le
    have cp : ∀ i,0 < c i := by intro i; have h := pos i; dsimp [c]; omega
    have zero : kernel P (fun i => (c i:ℤ)) := by rw [eq]; exact ⟨sx,sy⟩
    have len : (∑ i,(c i:ℤ))=∑ i,x i := by exact Finset.sum_congr rfl (fun i _ => congrFun eq i)
    obtain ⟨i,j,large,free⟩ := transfer hn m hm P inj box c cp nz zero a b ab dp _ len near
      (fun y h r => gap y (fun i ia ib => by
        simpa only [c,Int.toNat_of_nonneg (pos i).le] using r i ia ib) h.1 h.2)
    refine ⟨i,j,large,?_⟩
    intro y r hx hy
    rw [eq] at free
    exact free y (fun t ti tj => by
      simpa only [c,Int.toNat_of_nonneg (pos t).le] using r t ti tj) ⟨hx,hy⟩
  · rintro ⟨a,b,dp,free⟩
    refine ⟨a,b,lt_of_le_of_lt (sq_nonneg _) dp,?_⟩
    intro y r hx hy
    rcases free y r hx hy with rfl|rfl
    · left; simp
    · exact Or.inr le_rfl
