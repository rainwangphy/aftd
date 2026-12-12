import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.SymB

/-!
# lu_girth_linear_coprime

Topic: graphs   Node: ddc4161bc608

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a finite field of odd characteristic and order q with q > 20n and n nonzero in F. For k ≥ 2 with k+4 = 2n or k+5 = 2n the girth of lazebnik_ustimenko_lambda_graph F k is 2n.
-/

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] [Finite F] {n m : ℕ} {a K : F}
noncomputable section
open Classical

def total (n : ℕ) (K : F) (m : ℕ) :=
  (range m).biUnion fun i => layer n K (i+1)

lemma mem_total {w : F[X] × F[X]} :
    w ∈ total n K m ↔ ∃ r, 1 ≤ r ∧ r ≤ m ∧ Entry n K r w := by
  rw [total,mem_biUnion]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,by omega,mem_range.mp hi,mem_layer.mp h⟩
  · rintro ⟨(_|i),hl,hu,h⟩
    · omega
    exact ⟨i,mem_range.mpr hu,mem_layer.mpr h⟩

lemma total_sum (n : ℕ) (K : F) (m : ℕ) :
    (total n K m).card = ∑ i ∈ range m, (layer n K (i+1)).card := by
  apply card_biUnion
  intro i _ j _ hij
  refine disjoint_left.mpr fun _ hv hw => ?_
  exact hij (Nat.succ.inj ((mem_layer.mp hv).size.symm.trans (mem_layer.mp hw).size))

lemma total_pos (hn : 3 ≤ n) (h : Nat.card F^1 ≤ 5*1*(good n (-(a^2)) 1).card) :
    0 < (total n (-(a^2)) (n/2)).card := by
  apply card_pos.mpr
  rcases (show n%2=0 ∨ n%2=1 by omega) with he|he
  · refine ⟨(1,C a),mem_total.mpr ⟨1,le_rfl,by omega,monic_one,by simp [c,he],?_,?_⟩⟩
    · exact degree_C_le.trans_lt (by simp)
    · have hm : 0 < n/2 := by omega
      simp [c,he,H,X_dvd_iff,coeff_X_pow,hm.ne,pow_two]
  · rw [pow_one] at h
    have hp := Nat.card_pos (α:=F)
    obtain ⟨D,hD⟩ := card_pos.mp (show 0 < (good n (-(a^2)) 1).card by omega)
    obtain ⟨hm,_,hd,_,Y,hy⟩ := mem_good.mp hD
    refine ⟨(D,Y%D),mem_total.mpr ⟨1,le_rfl,by omega,hm,by simp [c,he,hd],?_,?_⟩⟩
    · simpa [degree_eq_natDegree hm.ne_zero,hd] using degree_mod_lt Y hm.ne_zero
    · simp only [c,he,tsub_self,pow_zero,one_mul]
      exact H_dvd hy (dvd_sub_comm.mp ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod Y D)).symm⟩)

lemma total_bound (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (h3 : 3 ≤ n)
    (hq : 20*n < Nat.card F) (ha : a ≠ 0)
    (hg : ∀ j : ℕ, 0 < j → j ≤ n/2 → Nat.card F ^ j ≤ 5*j*(good n (-(a^2)) j).card) :
    n * (total n (-(a^2)) (n/2-1)).card < (total n (-(a^2)) (n/2)).card := by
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
  · change n*(total n K m).card < _
    rw [hz,mul_zero]
    exact hp
  have hh := (Nat.mul_lt_mul_of_pos_right hq (Nat.pos_of_ne_zero hz)).trans_le hu
  rw [mul_assoc] at hh
  exact lt_of_mul_lt_mul_left' hh
end
end LUCount

namespace LUCount
open Polynomial LUShift
variable {F : Type} [Field F] {n j r : ℕ} {K : F} {D P Q Y B : F[X]}
noncomputable section
def subst2 (j : ℕ) (P : F[X]) := X^j * expand F 2 P

lemma subst2_inj (j : ℕ) : Function.Injective (subst2 (F:=F) j) := by
  intro P Q h
  exact expand_injective (by decide : 0 < 2) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h)

lemma subst2_deg (j : ℕ) (hp : P ≠ 0) :
    (subst2 j P).natDegree = j + P.natDegree*2 := by
  rw [subst2,natDegree_mul (pow_ne_zero _ X_ne_zero)
    ((expand_ne_zero (by decide : 0 < 2)).mpr hp),natDegree_X_pow,natDegree_expand]

lemma subst2_ne (j : ℕ) (hp : P ≠ 0) : subst2 j P ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero (by decide)).mpr hp)

lemma subst2_mon (j : ℕ) : (subst2 j P).Monic ↔ P.Monic := by
  refine ⟨fun h => ?_,fun h => (monic_X_pow _).mul (Monic.expand (by decide) h)⟩
  have hh := (monic_X_pow j).of_mul_monic_left h
  rwa [Monic,leadingCoeff_expand (by decide : 0 < 2)] at hh

lemma subst2_sign (n : ℕ) (P : F[X]) : Sign n (subst2 (n%2) P) := by
  unfold Sign subst2
  rw [expand_eq_comp_X_pow,mul_comp,pow_comp,X_comp,comp_assoc,pow_comp,X_comp,
    neg_sq,neg_one_pow_eq_pow_mod_two n,← mul_assoc,← mul_pow,neg_one_mul]

lemma even_polynomial (h2 : (2:F) ≠ 0) (h : P.comp (-X) = P) :
    expand F 2 (contract 2 P) = P := by
  ext i
  rw [coeff_expand (by decide : 0 < 2)]
  split
  · rename_i hd
    rw [coeff_contract (by decide : 2 ≠ 0),Nat.div_mul_cancel hd]
  · rename_i hd
    have he := LUCurve.neg_coeff P i
    rw [h,(Nat.odd_iff.mpr (by omega : i%2=1)).neg_one_pow,neg_one_mul] at he
    exact ((mul_eq_zero.mp (show 2 * P.coeff i = 0 by linear_combination he)).resolve_left h2).symm

lemma sign_exists (h2 : (2:F) ≠ 0) (h : Sign n P) :
    ∃ Q, P = subst2 (n%2) Q := by
  rw [Sign,neg_one_pow_eq_pow_mod_two n] at h
  rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
  · rw [e,pow_zero,one_mul] at h
    exact ⟨contract 2 P,by rw [subst2,e,pow_zero,one_mul,even_polynomial h2 h]⟩
  rw [e,pow_one,neg_one_mul] at h
  have ht := LUCurve.neg_coeff P 0
  rw [h,coeff_neg,pow_zero,one_mul] at ht
  have hd := X_dvd_iff.mpr ((mul_eq_zero.mp
    (show 2 * P.coeff 0 = 0 by linear_combination -ht)).resolve_left h2)
  obtain ⟨Y,rfl⟩ := hd
  rw [mul_comp,X_comp,neg_mul,neg_inj] at h
  exact ⟨contract 2 Y,by rw [subst2,e,pow_one,even_polynomial h2 (mul_left_cancel₀ X_ne_zero h)]⟩

lemma subst2_H (n : ℕ) (K : F) (Y : F[X]) :
    N n K (subst2 (n%2) Y) = expand F 2 (H n K Y) := by
  unfold N subst2 H
  rw [map_sub,map_mul,map_mul,map_sub,map_pow,map_pow,expand_X,expand_C,
    ← pow_mul,← pow_mul,show (X:F[X])^n=X^(n%2)*X^(2*(n/2)) by rw [← pow_add,Nat.mod_add_div],
      show 2*(n%2) = n%2+n%2 by omega,pow_add]
  ring

lemma subst2_div {R : F[X]} (h : R ∣ P) : expand F 2 R ∣ expand F 2 P := by
  obtain ⟨U,rfl⟩ := h
  exact ⟨expand F 2 U, map_mul _ _ _⟩

lemma dvd_down {R A : F[X]} (hr : R ≠ 0) (hg : R.natDegree*2 ≤ A.natDegree+1)
    (hd : A ∣ expand F 2 R) (h : A ∣ expand F 2 P) : R ∣ P := by
  have ht : R ∣ P - P%R := ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod P R)).symm⟩
  have hh : A ∣ expand F 2 P - expand F 2 (P%R) := by
    rw [← map_sub]
    exact hd.trans (subst2_div ht)
  have hh' := (dvd_sub_right h).mp hh
  have ht' : P%R=0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd hh' ((expand_ne_zero (by decide : 0 < 2)).mpr hn)
    rw [natDegree_expand] at hl
    have ha := degree_mod_lt P hr
    rw [degree_eq_natDegree hn,degree_eq_natDegree hr] at ha
    have : (P%R).natDegree < R.natDegree := by exact_mod_cast ha
    omega
  rwa [ht',sub_zero] at ht

lemma subst2_dvd (n : ℕ) (hm : D.Monic) :
    subst2 (c n) D ∣ expand F 2 P ↔ X^(c n)*D ∣ P := by
  let R : F[X] := X^(c n)*D
  have hr : R ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hm.ne_zero
  have he : expand F 2 R = X^(c n) * subst2 (c n) D := by
    unfold R subst2
    rw [map_mul,map_pow,expand_X,← pow_mul,two_mul,pow_add,mul_assoc]
  have hd : subst2 (c n) D ∣ expand F 2 R := by rw [he]; exact dvd_mul_left _ _
  have hg : R.natDegree*2 ≤ (subst2 (c n) D).natDegree+1 := by
    rw [subst2_deg _ hm.ne_zero,show R.natDegree=c n+D.natDegree by
      rw [show R=X^(c n)*D from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow]]
    unfold c
    omega
  change subst2 (c n) D ∣ expand F 2 P ↔ R ∣ P
  exact ⟨dvd_down (P:=P) hr hg hd,fun h => hd.trans (subst2_div h)⟩
end
end LUCount

namespace LUCount
open Polynomial LUShift
variable {F : Type} [Field F] {n r : ℕ} {K : F} {D Y B P : F[X]}
noncomputable section
def pack (n : ℕ) (w : F[X] × F[X]) := (subst2 (c n) w.1,subst2 (n%2) w.2)

lemma pack_inj (n : ℕ) : Function.Injective (pack (F:=F) n) := by
  intro v w h
  exact Prod.ext (subst2_inj _ (congrArg Prod.fst h)) (subst2_inj _ (congrArg Prod.snd h))

lemma low_equiv (n : ℕ) (hm : D.Monic) : (subst2 (n%2) Y).degree <
    (subst2 (c n) D).degree ↔ Y.degree < ↑(D.natDegree+c n) := by
  rw [degree_eq_natDegree (subst2_ne _ hm.ne_zero),subst2_deg _ hm.ne_zero]
  by_cases h : Y=0
  · rw [h,subst2,map_zero,mul_zero,degree_zero]; exact iff_of_true (WithBot.bot_lt_coe _) (WithBot.bot_lt_coe _)
  rw [degree_eq_natDegree h,degree_eq_natDegree (subst2_ne _ h),subst2_deg _ h]
  norm_cast
  unfold c
  omega

lemma pack_state (n : ℕ) (K : F) (v : F[X] × F[X]) :
    State n K (pack n v).1 (pack n v).2 ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ n/2 ∧ Entry n K r v := by
  have hc : c n = (n+1)%2 := by unfold c;omega
  change State n K (subst2 (c n) v.1) (subst2 (n%2) v.2) ↔ _
  constructor
  · intro h
    have hm := (subst2_mon _).mp h.monic
    have hp := h.pos
    have hu := h.small
    rw [subst2_deg _ hm.ne_zero] at hp hu
    refine ⟨v.1.natDegree+c n,by omega,by omega,hm,rfl,(low_equiv n hm).mp h.low,?_⟩
    rw [← subst2_dvd n hm,← subst2_H]
    exact h.divides
  · rintro ⟨r,h1,h2,h⟩
    have hh := h.size
    refine ⟨(subst2_mon _).mpr h.mon,?_,?_,?_,?_,subst2_sign _ _,?_⟩
    · rw [subst2_deg _ h.mon.ne_zero];omega
    · rw [subst2_deg _ h.mon.ne_zero];omega
    · rw [low_equiv n h.mon,hh];exact h.low
    · rw [hc];exact subst2_sign _ _
    · rw [subst2_H,subst2_dvd _ h.mon];exact h.div

lemma state_pack (h2 : (2:F) ≠ 0) (h : State n K B P) :
    ∃ v : F[X] × F[X], pack n v = (B,P) := by
  obtain ⟨D,hD⟩ := sign_exists h2 h.symB
  obtain ⟨Y,hY⟩ := sign_exists h2 h.symP
  exact ⟨(D,Y),Prod.ext (by rw [pack,show c n = (n+1)%2 by unfold c;omega];exact hD.symm) hY.symm⟩
end
end LUCount

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] [Finite F] {n : ℕ} {K : F}

lemma below_iff (w : F[X] × F[X]) :
    w ∈ (total n K (n/2)).filter (fun v => (pack n v).1.natDegree ≠ n-1) ↔
    w ∈ total n K (n/2-1) := by
  rw [mem_filter,mem_total,mem_total]
  change (_ ∧ (subst2 (c n) w.1).natDegree ≠ n-1) ↔ _
  constructor
  · rintro ⟨⟨r,hl,hu,h⟩,he⟩
    rw [subst2_deg _ h.mon.ne_zero] at he
    have := h.size
    unfold c at he this
    exact ⟨r,hl,by omega,h⟩
  · rintro ⟨r,hl,hu,h⟩
    refine ⟨⟨r,hl,by omega,h⟩,?_⟩
    rw [subst2_deg _ h.mon.ne_zero]
    have := h.size
    unfold c at this ⊢
    omega
end LUCount

open Polynomial Finset LUCount in
theorem lu_girth_linear_coprime {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (k n : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*n ∨ k+5 = 2*n)
    (hq : 20*n < Nat.card F) (hn : (n:F) ≠ 0) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*n := by
  classical
  have h3 : 3 ≤ n := by omega
  obtain ⟨a,ha,hg⟩ := lu_many_irreducibles F h2 n h3 hq
  let K := -(a^2)
  let S := (total n K (n/2)).image (pack n)
  apply lu_girth_shift_count h2 k n hk hkn K (neg_ne_zero.mpr (pow_ne_zero _ ha)) S
  · intro t
    rw [show S=_ from rfl,mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (pack_state _ _ _).mpr (mem_total.mp hv)
    · intro h
      obtain ⟨v,hv⟩ := state_pack h2 h
      refine ⟨v,mem_total.mpr ((pack_state _ _ _).mp ?_),hv⟩
      rw [hv]
      exact h
  · have he : (total n K (n/2)).filter (fun v => (pack n v).1.natDegree ≠ n-1) =
        total n K (n/2-1) := by ext w; exact below_iff w
    unfold S
    rw [filter_image,he,card_image_of_injective _ (pack_inj n),card_image_of_injective _ (pack_inj n)]
    exact total_bound h2 hn h3 hq ha hg
