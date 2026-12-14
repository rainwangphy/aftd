import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.SymB

/-!
# lu_shift_next_drop_iff

Topic: graphs   Node: c8c663098dcb

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Let F be a field with 2 nonzero, n at least 3 and K a nonzero element. Suppose (B,P) is a state for n,K whose first polynomial has degree n−1 at shifts 0 through j inclusive, with j ≤ n−2. Its next first polynomial has degree different from n−1 if and only if there exist nonzero f,g with B dividing f−Pg, deg g=j and deg f+j+4 ≤ n.
-/

namespace LUGap
open Polynomial LUShift LUCurve
variable {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}

lemma complement_degree (h : State n K B P) (hk : K ≠ 0) :
    B.natDegree + (shift n K (B,P)).1.natDegree = n + P.natDegree := by
  obtain ⟨hd,_,_,c,hc,eq⟩ := h.complement hk
  have ht := (h.sizes hk).2.1
  rw [eq,natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) h.monic.ne_zero) hd.ne_zero,
      natDegree_C_mul hc] at ht
  exact ht

lemma back (h : State n K B P) (hk : K ≠ 0)
    (hb : B.natDegree = n-1) (hd : (shift n K (B,P)).1.natDegree = n-1)
    {s t : F[X]} (hs : s ≠ 0) (ht : t ≠ 0) (lt : t.natDegree+1 ≤ n-2)
    (ls : s.natDegree < n)
    (rel : (shift n K (B,P)).1 ∣ s-(shift n K (B,P)).2*t) :
    ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ B ∣ f-P*g ∧
      f.natDegree+1 = s.natDegree ∧ g.natDegree = t.natDegree+1 := by
  let D := factor n K B P
  let A := X^n-P
  change D.natDegree = n-1 at hd
  change D ∣ s-A%D*t at rel
  obtain ⟨hm,_,_,c,hc,eq⟩ := h.complement hk
  change P*A-C K = C c * B * D at eq
  have he : D ∣ s-A*t := by
    obtain ⟨w,hw⟩ := rel
    refine ⟨w-A/D*t,?_⟩
    linear_combination hw + t*(EuclideanDomain.div_add_mod A D)
  obtain ⟨v,hv⟩ := he
  let g := C c⁻¹*v
  have gg : s-A*t = C c*D*g := by
    rw [hv,show C c*D*g=C c*C c⁻¹*(D*v) by unfold g;ring,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have an : A.natDegree = n := by
    rw [show A=X^n-P by rfl,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (h.sizes hk).2.2.trans h.small
  have az : A ≠ 0 := fun e => by rw [e,natDegree_zero] at an;omega
  have dt : (s-A*t).natDegree = n+t.natDegree := by
    have p : (A*t).natDegree = n+t.natDegree := by rw [natDegree_mul az ht,an]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega : s.natDegree < (A*t).natDegree),p]
  rw [gg] at dt
  have gz : g ≠ 0 := fun e => by rw [e,mul_zero,natDegree_zero] at dt;omega
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero) gz,natDegree_C_mul hc] at dt
  change D.natDegree+g.natDegree = n+t.natDegree at dt
  have dg : g.natDegree = t.natDegree+1 := by omega
  let f := B*t+P*g
  have ef : A*f = B*s+C K*g := by
    unfold f
    linear_combination -B*gg + g*eq
  have d : (A*f).natDegree = n-1+s.natDegree := by
    have u : (B*s).natDegree = n-1+s.natDegree := by rw [natDegree_mul h.monic.ne_zero hs,hb]
    have l : (C K*g).natDegree < (B*s).natDegree := by rw [natDegree_C_mul hk];omega
    rw [ef,natDegree_add_eq_left_of_natDegree_lt l,u]
  have fz : f ≠ 0 := fun e => by rw [e,mul_zero,natDegree_zero] at d;omega
  rw [natDegree_mul az fz,an] at d
  exact ⟨f,g,fz,gz,⟨t,by unfold f;ring⟩,by omega,dg⟩

lemma pull (h : State n K B P) (hk : K ≠ 0) (hj : j ≤ n-2)
    (run : ∀ i ≤ j, ((shift n K)^[i] (B,P)).1.natDegree=n-1) :
    ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ B ∣ f-P*g ∧
      f.natDegree+j+1 = ((shift n K)^[j+1] (B,P)).1.natDegree ∧ g.natDegree=j := by
  induction j generalizing B P with
  | zero =>
    have hh := complement_degree h hk
    rw [show B.natDegree=n-1 from run 0 le_rfl] at hh
    have := h.small
    exact ⟨P,1,h.ne hk,one_ne_zero,by simp,by rw [Function.iterate_one];omega,natDegree_one⟩
  | succ j ih =>
    have next : ∀ i ≤ j, ((shift n K)^[i] (shift n K (B,P))).1.natDegree=n-1 := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact run _ (by omega)
    obtain ⟨s,t,hs,ht,rel,ds,dt⟩ := ih (h.shifted hk) (by omega) next
    rw [← Function.iterate_succ_apply] at ds
    change s.natDegree+j+1 = ((shift n K)^[j+1+1] (B,P)).1.natDegree at ds
    have small : ((shift n K)^[j+1+1] (B,P)).1.natDegree<n :=
      ((lu_shift_injective n K hk).2.iterate (j+1+1) (show State n K (B,P).1 (B,P).2 from h)).small
    obtain ⟨f,g,hf,hg,d,df,dg⟩ := back h hk (run 0 (by omega)) (next 0 (by omega))
      hs ht (by omega) (by omega) rel
    exact ⟨f,g,hf,hg,d,by omega,by omega⟩

end LUGap

namespace LUGap
open Polynomial LUShift LUCurve
variable {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}

lemma iter (h : State n K B P) (hk : K ≠ 0) (i : ℕ) :
    State n K ((shift n K)^[i] (B,P)).1 ((shift n K)^[i] (B,P)).2 :=
  (lu_shift_injective n K hk).2.iterate i (show State n K (B,P).1 (B,P).2 from h)

lemma gap (h2 : (2:F) ≠ 0) (h : State n K B P) (hn : 3 ≤ n)
    (bad : B.natDegree ≠ n-1) : B.natDegree ≤ n-3 := by
  have hs := h.small
  by_contra! l
  have e : B.natDegree=n-2 := by omega
  have he := congrArg (fun f : F[X] => f.coeff (n-2)) h.symB
  have eq : (-1:F[X])^(n+1) = C ((-1:F)^(n+1)) := by simp
  rw [LUCurve.neg_coeff,eq,coeff_C_mul,show B.coeff (n-2)=1 by rw [← e];exact h.monic,
      show n+1=n-2+3 by omega,pow_add,show (-1:F)^3= -1 by ring] at he
  exact mul_ne_zero h2 (pow_ne_zero (n-2) (neg_ne_zero.mpr one_ne_zero))
    (by linear_combination he)

end LUGap

open Polynomial LUShift LUCurve in
theorem lu_shift_next_drop_iff {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    {n j : ℕ} {K : F} {B P : F[X]} (hn : 3 ≤ n) (hk : K ≠ 0)
    (h : State n K B P) (hj : j ≤ n-2)
    (run : ∀ i ≤ j, ((shift n K)^[i] (B,P)).1.natDegree=n-1) :
    ((shift n K)^[j+1] (B,P)).1.natDegree ≠ n-1 ↔
      ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ B ∣ f-P*g ∧ f.natDegree+j+4 ≤ n ∧ g.natDegree=j := by
  constructor
  · intro bad
    obtain ⟨f,g,hf,hg,rel,df,dg⟩ := LUGap.pull h hk hj run
    have := LUGap.gap h2 (LUGap.iter h hk (j+1)) hn bad
    exact ⟨f,g,hf,hg,rel,by omega,dg⟩
  · rintro ⟨f,g,hf,hg,rel,df,dg⟩ good
    have rr : ∀ i ≤ j+1, ((shift n K)^[i] (B,P)).1.natDegree=n-1 := by
      intro i hi
      rcases hi.eq_or_lt with h'|h'
      · rwa [h']
      · exact run i (by omega)
    exact hf (part hk (n-2-j) (j+1) (by omega) (by omega) h rr f g
      (low_of_deg (by omega)) (low_of_deg (by omega)) rel).1
