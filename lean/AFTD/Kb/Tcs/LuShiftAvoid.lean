import AFTD.Prelude
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_shift_avoid

Topic: graphs   Node: f3b26f2b4e55

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F have odd order q, n ≥ 4 with n nonzero in F and q > 60(n+1). There exist K,x,y in F with K and x nonzero and y² − xⁿy + K = 0, and a state v of LUShift.State n K such that for each of the shifts numbered 0 through n the first polynomial has degree n−1 and does not vanish at x.
-/

namespace LUThick
open Polynomial Finset LUCount
variable {F : Type} [Field F] [Finite F] {K : F} {n m : ℕ}
noncomputable section
open Classical

def remove (n : ℕ) (p : F[X]) (v : F[X] × F[X]) :=
  let A := v.1 / p
  (A,v.2 % (X^(c n)*A))

omit [Finite F] in
lemma drop_data {v : F[X] × F[X]} (h : Entry n K (m+1) v) {p : F[X]}
    (hp : p.Monic) (hd : p.natDegree=1) (hv : p ∣ v.1) :
    let w := remove n p v
    v.1=w.1*p ∧ X^(c n)*w.1 ∣ v.2-w.2 ∧ Entry n K m w := by
  let A := v.1 / p
  have he : v.1 = A*p := by rw [mul_comm];exact (EuclideanDomain.mul_div_cancel' hp.ne_zero hv).symm
  have hm := hp.of_mul_monic_right (show (A*p).Monic by rw [← he];exact h.mon)
  have hl := h.size
  rw [he,natDegree_mul hm.ne_zero hp.ne_zero,hd] at hl
  have hg : A.natDegree+c n=m := by omega
  have ha : X^(c n)*A ∣ v.2 - v.2%(X^(c n)*A) :=
    ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod _ _)).symm⟩
  refine ⟨he,ha,hm,hg,?_,H_dvd ?_ (dvd_sub_comm.mp ha)⟩
  · have hh := degree_mod_lt v.2 (mul_ne_zero (pow_ne_zero _ X_ne_zero : (X:F[X])^(c n) ≠ 0) hm.ne_zero)
    rw [sizeX hm,hg] at hh
    exact hh
  · have hh := h.div
    rw [he,← mul_assoc] at hh
    exact (dvd_mul_right _ _).trans hh

omit [Finite F] in
lemma fibre {v u z w : F[X] × F[X]} {p : F[X]} (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : Atom p) (hw : Entry n K m w)
    (h : ∀ a ∈ ({v,u,z} : Finset (F[X] × F[X])),
      Entry n K (m+1) a ∧ a.1=w.1*p ∧ X^(c n)*w.1 ∣ a.2-w.2)
    (huv : u ≠ v) (hzv : z ≠ v) : u=z := by
  let A := X^(c n)*w.1
  have ha : A ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hw.mon.ne_zero
  obtain ⟨hv,hve,hd⟩ := h v (by simp)
  have hv' := hv.div
  rw [hve,← mul_assoc] at hv'
  have he : (A*p).degree = ↑(m+1) := by
    rw [show A=X^(c n)*w.1 from rfl,mul_assoc,← hve,sizeX hv.mon,hv.size]
  have hh (a) (hm : a ∈ ({v,u,z} : Finset (F[X] × F[X]))) (hne : a ≠ v) :
      IsCoprime p A ∧ p ∣ X^(n/2)-v.2-a.2 := by
    obtain ⟨hs,hes,hd'⟩ := h a hm
    have hs' := hs.div
    rw [hes,← mul_assoc] at hs'
    exact two_residues h2 hn hk hp ha hv' hs' (by rw [he];exact hv.low)
      (by rw [he];exact hs.low) (by simpa using dvd_sub hd hd')
      (fun e => hne (Prod.ext (hes.trans hve.symm) e.symm))
  obtain ⟨hu,hue,hu'⟩ := h u (by simp)
  obtain ⟨hz,hze,hz'⟩ := h z (by simp)
  obtain ⟨hc,h1⟩ := hh u (by simp) huv
  have h2' := (hh z (by simp) hzv).2
  exact Prod.ext (hue.trans hze.symm) (short_eq (mul_ne_zero ha hp.mon.ne_zero)
    (by rw [he];exact hu.low) (by rw [he];exact hz.low)
    (hc.symm.mul_dvd (by simpa using dvd_sub hu' hz') (by simpa using dvd_sub h2' h1)))

lemma vanishing (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (m : ℕ) (t : F) :
    ((layer n K (m+1)).filter fun v => X-C t ∣ v.1).card ≤ 2*(layer n K m).card := by
  let p := X-C t
  have hp : Atom p := .inr ⟨monic_X_sub_C _,irreducible_X_sub_C _⟩
  let S := (layer n K (m+1)).filter fun v => p ∣ v.1
  have aux (v) (h : v ∈ S) := drop_data (mem_layer.mp (mem_filter.mp h).1)
    hp.mon (natDegree_X_sub_C _) (mem_filter.mp h).2
  apply card_le_mul_card_image_of_maps_to (s:=S) (f:=remove n p)
    (fun v h => mem_layer.mpr (aux v h).2.2)
  intro w hw
  apply at_most_two
  intro v hv u hu z hz
  apply fibre h2 hn hk hp (mem_layer.mp hw)
  intro a ha
  have hh : a ∈ S.filter (fun x => remove n p x=w) := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  obtain ⟨h,e⟩ := mem_filter.mp hh
  rw [← e]
  exact ⟨mem_layer.mp (mem_filter.mp h).1,(aux a h).1,(aux a h).2.1⟩
end
end LUThick

open Polynomial Finset LUCount Classical in
theorem LUThick.choose_point (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) (hq : 20*n < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ (∃ x y : F, x ≠ 0 ∧ y^2-x^n*y+(-(a^2))=0) ∧ ∀ j : ℕ, 0 < j → j ≤ n/2 →
      Nat.card F ^ j ≤ 5*j*(good n (-(a^2)) j).card := by
  obtain ⟨a,ha,hh⟩ := LUCurve.reservoir F n ((Nat.card F-4)/2) (by omega)
  obtain ⟨x,y,hx,hy⟩ := hh {0} (by rw [card_singleton];omega)
  refine ⟨a,ha,⟨x,y,by simpa using hx,by simpa [LUCurve.Curve] using hy⟩,?_⟩
  intro j hj hjn
  by_cases he : j = 1
  · subst j
    let := Fintype.ofFinite F
    let S := univ.filter fun x : F => x ≠ 0 ∧ ∃ y, LUCurve.Curve n (-(a^2)) x y
    have hs : (Nat.card F-4)/2 < S.card+1 := by
      by_contra! h
      obtain ⟨x,y,hx,hy⟩ := hh (insert 0 S) ((card_insert_le ..).trans h)
      simp only [mem_insert,not_or] at hx
      exact hx.2 (mem_filter.mpr ⟨mem_univ _,hx.1,y,hy⟩)
    have ht : S.card ≤ 2*1*(good n (-(a^2)) 1).card := by
      apply LUCount.abscissae _ _ _ (Module.finrank_self F)
      intro x hx
      obtain ⟨h0,y,hy⟩ := (mem_filter.mp hx).2
      have h1 := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=F) (x^2))
      have h2 := minpoly.natDegree_le (A:=F) (x^2)
      rw [Module.finrank_self] at h2
      exact ⟨h0,by omega,y,by simpa [LUCurve.Curve] using hy⟩
    rw [pow_one]
    omega
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨hj.ne'⟩
  exact LUCount.enough _ (neg_ne_zero.mpr (pow_ne_zero _ ha)) n j hn (by omega) hjn hq h2
    (FiniteField.Extension F p j) (FiniteField.finrank_extension F p j)

namespace LUThick
open Polynomial Finset LUCount
variable {F : Type} [Field F] [Finite F] {K a : F} {n : ℕ}
noncomputable section
open Classical

lemma larger (l : ℕ) (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (h3 : 3 ≤ n)
    (hq : 20*l < Nat.card F) (ha : a ≠ 0)
    (hg : ∀ j : ℕ, 0 < j → j ≤ n/2 → Nat.card F ^ j ≤ 5*j*(good n (-(a^2)) j).card) :
    l * (total n (-(a^2)) (n/2-1)).card < (total n (-(a^2)) (n/2)).card := by
  have hp := total_pos h3 (hg 1 (by omega) (by omega))
  let m := n/2-1
  let K := -(a^2)
  have hk := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  have hu : Nat.card F * (total n K m).card ≤ 20 * (total n K (n/2)).card := by
    rw [total_sum,total_sum,show n/2=m+1 by unfold m;omega,sum_range_succ' (fun i => (layer n K (i+1)).card)]
    refine le_trans ?_ (Nat.mul_le_mul_left 20 (Nat.le_add_right _ _))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have ht := mem_range.mp hi
    exact lu_layer_growth h2 n hn K hk hg (i+1) (by unfold m at ht;omega)
  by_cases hz : (total n K m).card = 0
  · change l*(total n K m).card < _
    rw [hz,mul_zero]
    exact hp
  have hh := (Nat.mul_lt_mul_of_pos_right hq (Nat.pos_of_ne_zero hz)).trans_le hu
  rw [mul_assoc] at hh
  exact lt_of_mul_lt_mul_left' hh

def Fine (n : ℕ) (x : F) (v : F[X] × F[X]) :=
  v.1.natDegree = n-1 ∧ v.1.eval x ≠ 0

lemma bad_size (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (h4 : 4 ≤ n) (x : F) (hx : x ≠ 0) :
    ((total n K (n/2)).filter fun v => ¬Fine n x (pack n v)).card ≤
      3*(total n K (n/2-1)).card := by
  let m := n/2-1
  have hm : n/2 = m+1 := by unfold m;omega
  let T := total n K m
  let S := (layer n K (m+1)).filter (fun v => X-C (x^2) ∣ v.1)
  have hl : layer n K m ⊆ T :=
    fun v hv => mem_total.mpr ⟨m,by omega,le_rfl,mem_layer.mp hv⟩
  have hs : S.card ≤ 2*T.card :=
    (vanishing h2 hn hk m (x^2)).trans (Nat.mul_le_mul_left 2 (card_le_card hl))
  apply le_trans (b:= (T ∪ S).card) _ ((card_union_le _ _).trans (by change T.card + S.card ≤ 3*T.card;omega))
  apply card_le_card
  intro v hv
  obtain ⟨ht,hb⟩ := mem_filter.mp hv
  rw [mem_union]
  by_cases he : (pack n v).1.natDegree=n-1
  · right
    have hh : (pack n v).1.eval x = 0 := by by_contra h; exact hb ⟨he,h⟩
    have hd : X-C (x^2) ∣ v.1 := by
      apply dvd_iff_isRoot.mpr
      change (subst2 (c n) v.1).eval x = 0 at hh
      rw [subst2,eval_mul,eval_pow,eval_X,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hx)
    refine mem_filter.mpr ⟨mem_layer.mpr ?_,hd⟩
    obtain ⟨r,hl',hu,hh'⟩ := mem_total.mp ht
    change (subst2 (c n) v.1).natDegree = n-1 at he
    rw [subst2_deg _ hh'.mon.ne_zero] at he
    have := hh'.size
    unfold LUCount.c at this he
    rwa [show m+1=r by omega]
  · exact .inl ((below_iff v).mp (mem_filter.mpr ⟨ht,he⟩))
end
end LUThick

open Polynomial Finset LUThick LUShift LUCount in
theorem lu_shift_avoid (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (h4 : 4 ≤ n) (hn : (n:F) ≠ 0) (hq : 60*(n+1) < Nat.card F) :
    ∃ (K x y : F) (v : F[X] × F[X]), K ≠ 0 ∧ x ≠ 0 ∧ y^2-x^n*y+K=0 ∧
      State n K v.1 v.2 ∧ ∀ i ≤ n, Fine n x ((shift n K)^[i] v) := by
  classical
  obtain ⟨a,ha,⟨x,y,hx,hy⟩,hg⟩ := choose_point F h2 n (by omega) (by omega)
  let K := -(a^2)
  have hk : K ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ha)
  let S := (total n K (n/2)).image (pack n)
  have he : (S : Set (F[X] × F[X])) = {s | State n K s.1 s.2} := by
    ext t
    change t ∈ (total n K (n/2)).image (pack n) ↔ State n K t.1 t.2
    rw [mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (pack_state _ _ _).mpr (mem_total.mp hv)
    · intro h
      obtain ⟨v,hv⟩ := state_pack h2 h
      refine ⟨v,mem_total.mpr ((pack_state _ _ _).mp ?_),hv⟩
      rw [hv]
      exact h
  obtain ⟨hi,hm⟩ := lu_shift_injective n K hk
  rw [← he] at hi hm
  have hc : (n+1)*(S.filter (fun v => ¬ Fine n x v)).card < S.card := by
    unfold S
    rw [filter_image,card_image_of_injective _ (pack_inj n),card_image_of_injective _ (pack_inj n)]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (bad_size h2 hn hk h4 x hx)) ?_
    rw [← mul_assoc]
    exact larger _ h2 hn (by omega) (by omega) ha hg
  obtain ⟨v,hv,hf⟩ := LUShift.count S _ (Fine n x) hi hm _ hc
  exact ⟨K,x,y,v,hk,hx,hy,show v ∈ {s | State n K s.1 s.2} by rw [← he];exact hv,
    fun i h => hf i (by omega)⟩
