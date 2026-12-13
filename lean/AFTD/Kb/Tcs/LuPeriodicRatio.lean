import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftAvoid
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.SymB
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_periodic_ratio

Topic: graphs   Node: 96eea56d31b1

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F have odd order q, n ≥ 4 with n nonzero in F and q > 60(n+1). There are n nonzero weights c_i whose reverse product of matrices with rows (X,−c_i) and (1,0) has trace X^n. They satisfy c_i=r_i(x−r_{i+1}) cyclically over F for some nonzero x in F and some r_0,…,r_{n−1} in F.
-/

namespace LUThick
open Polynomial
variable {F : Type} [Field F] {m n l : ℕ}
noncomputable section
abbrev Mat (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]
variable {A B T R : Mat F}

def Bound (M : Mat F) (n : ℕ) := ∀ i j, (M i j).natDegree ≤ n
def Head (M : Mat F) (n : ℕ) := Bound M n ∧
    (M 0 0).coeff n = 1 ∧ (M 0 1).coeff n = 0 ∧ (M 1 0).coeff n = 0 ∧ (M 1 1).coeff n = 0

lemma Bound.mul (ha : Bound A m) (hb : Bound B n) : Bound (A*B) (m+n) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add (ha ..) (hb ..)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (ha ..) (hb ..))))

lemma Bound.adj (ha : Bound A m) : Bound A.adjugate m := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> apply ha

lemma Bound.coeff (ha : Bound A m) (hb : Bound B n) (i j : Fin 2) :
    ((A*B) i j).coeff (m+n) = (A i 0).coeff m*(B 0 j).coeff n +
      (A i 1).coeff m*(B 1 j).coeff n := by
  rw [Matrix.mul_apply,Fin.sum_univ_two,coeff_add,coeff_mul_add_eq_of_natDegree_le (ha ..) (hb ..),
    coeff_mul_add_eq_of_natDegree_le (ha ..) (hb ..)]

lemma Head.mul (ha : Head A m) (hb : Head B n) : Head (A*B) (m+n) := by
  refine ⟨ha.1.mul hb.1,?_⟩
  obtain ⟨h,a,b,c,d⟩ := ha
  obtain ⟨h',a',b',c',d'⟩ := hb
  simp only [h.coeff h',a,b,c,d,a',b',c',d',one_mul,zero_mul,add_zero,and_self]

lemma unit_compare (ha : Head A n) (hb : Head B n) (ht : Head T n)
    (hr : Bound R l) (k z : F)
    (h1 : R*A=C k • T) (h2 : B*R=C k • T) (h3 : R.adjugate*T=C z • A) :
    (R 0 0).coeff l = (C k).coeff l ∧ (R 0 1).coeff l=0 ∧ (R 1 0).coeff l=0 ∧
    (R 1 1).coeff l=(C z).coeff l := by
  have hc (x : F) : (C x).natDegree ≤ l := by simp
  have u (i) := hr.coeff ha.1 i 0
  have v := hb.1.coeff hr 0 1
  have w := hr.adj.coeff ht.1 0 0
  rw [h2,Matrix.smul_apply,smul_eq_mul,add_comm n l,
      coeff_mul_add_eq_of_natDegree_le (hc k) (ht.1 ..),ht.2.2.1,hb.2.1,hb.2.2.1] at v
  rw [h3,Matrix.smul_apply,smul_eq_mul,coeff_mul_add_eq_of_natDegree_le (hc z) (ha.1 ..),
    ha.2.1,ht.2.1,ht.2.2.2.1,Matrix.adjugate_fin_two] at w
  have u0 := u 0
  have u1 := u 1
  rw [h1,Matrix.smul_apply,smul_eq_mul,coeff_mul_add_eq_of_natDegree_le (hc k) (ht.1 ..),
    ht.2.1,ha.2.1,ha.2.2.2.1] at u0
  rw [h1,Matrix.smul_apply,smul_eq_mul,coeff_mul_add_eq_of_natDegree_le (hc k) (ht.1 ..),
    ht.2.2.2.1,ha.2.1,ha.2.2.2.1] at u1
  exact ⟨by simpa using u0.symm,by simpa using v.symm,by simpa using u1.symm,by simpa using w.symm⟩

lemma unit_rows (ha : Head A n) (hb : Head B n) (ht : Head T n)
    (hr : Bound R l) (k z : F)
    (h1 : R*A=C k • T) (h2 : B*R=C k • T) (h3 : R.adjugate*T=C z • A) :
    R = !![C k,0;0,C z] := by
  induction l with
  | zero =>
    obtain ⟨e,f,g,h⟩ := unit_compare ha hb ht hr k z h1 h2 h3
    have he (i j) : R i j = C ((R i j).coeff 0) := eq_C_of_natDegree_eq_zero (by have := hr i j;omega)
    apply Matrix.ext;intro i j
    fin_cases i <;> fin_cases j <;> rw [he] <;> simp [e,f,g,h]
  | succ l ih =>
    obtain ⟨e,f,g,h⟩ := unit_compare ha hb ht hr k z h1 h2 h3
    have he (i j) : (R i j).coeff (l+1) = 0 := by
      fin_cases i <;> fin_cases j <;> simp [e,f,g,h]
    apply ih
    intro i j
    have := hr i j
    by_contra! hu
    have hn : R i j ≠ 0 := fun h => by simp [h] at hu
    exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,show (R i j).natDegree=l+1 by omega,he])

lemma unique_matrix (ha : Head A n) (hb : Head B n) (ht : Head T n)
    (ha' : (A 1 0).coeff (n-1) = 1) (ht' : (T 1 0).coeff (n-1)=1)
    {k z : F} (hk : k ≠ 0) (hd : A.det=C k) (he : T.det=C z)
    (h : T*A=B*T) : T=A ∧ B=A := by
  let R := T*A.adjugate
  have h1 : R*A=C k • T := by
    rw [show R=T*A.adjugate from rfl,Matrix.mul_assoc,Matrix.adjugate_mul,hd,
      Matrix.mul_smul,Matrix.mul_one]
  have h2 : B*R=C k • T := by
    rw [show R=T*A.adjugate from rfl,← Matrix.mul_assoc,← h,Matrix.mul_assoc,
      Matrix.mul_adjugate,hd,Matrix.mul_smul,Matrix.mul_one]
  have h3 : R.adjugate*T=C z • A := by
    have hh : A.adjugate.adjugate=A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    rw [show R=T*A.adjugate from rfl,Matrix.adjugate_mul_distrib,hh,Matrix.mul_assoc,
      Matrix.adjugate_mul,he,Matrix.mul_smul,Matrix.mul_one]
  have eq := unit_rows ha hb ht (ht.1.mul ha.1.adj) k z h1 h2 h3
  change R = _ at eq
  have hz : z=k := by
    have h' := congrArg (fun M : Mat F => (M 1 0).coeff (n-1)) h1
    simpa [eq,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,coeff_C_mul,ha',ht'] using h'
  have hr : R=C k • (1 : Mat F) := by
    rw [eq,hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hr,Matrix.smul_mul,Matrix.one_mul] at h1
  rw [hr,Matrix.mul_smul,Matrix.mul_one] at h2
  have inj (U V : Mat F) (hu : C k • U=C k • V) : U=V := by
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ (C_ne_zero.mpr hk) (congrArg (fun M : Mat F => M i j) hu)
  exact ⟨(inj _ _ h1).symm,(inj _ _ h2).trans (inj _ _ h1).symm⟩
end
end LUThick

namespace LUThick
open Polynomial LUShift LUJac
variable {F : Type} [Field F] {n : ℕ} {K x y : F}
noncomputable section
abbrev Pair (F : Type) [Field F] := F[X] × F[X]

def frame (n : ℕ) (K : F) (v : Pair F) : Mat F :=
  !![X^n-v.2,(N n K v.2)/v.1;v.1,v.2]

variable {v : Pair F}

lemma frame_data (h : State n K v.1 v.2) (hk : K ≠ 0) (hf : Fine n x v) :
    Head (frame n K v) n ∧ ((frame n K v) 1 0).coeff (n-1) = 1 ∧
      (frame n K v).det=C K ∧ (frame n K v).trace=X^n ∧
      ∃ c : F, c ≠ 0 ∧ (frame n K v) 0 1=C c * (shift n K v).1 := by
  obtain ⟨hm,_,hs,c,hc,he⟩ := h.complement hk
  have hl := h.small
  have hd := (h.sizes hk).2.2.trans hl
  have hv := h.monic.ne_zero
  have eq : N n K v.2 / v.1 = C c * factor n K v.1 v.2 := by
    apply mul_left_cancel₀ hv
    rw [EuclideanDomain.mul_div_cancel' hv h.divides,he];ring
  have h0 : (X^n-v.2).natDegree ≤ n := (natDegree_sub_le ..).trans (max_le (by simp) hd.le)
  have h1 : (N n K v.2 / v.1).natDegree < n := by
    rw [eq,natDegree_C_mul hc];exact hs
  unfold frame
  refine ⟨⟨?_,?_,coeff_eq_zero_of_natDegree_lt h1,coeff_eq_zero_of_natDegree_lt hl,
    coeff_eq_zero_of_natDegree_lt hd⟩,?_,?_,?_,c,hc,eq⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1.le
    · exact hl.le
    · exact hd.le
  · change (X^n-v.2).coeff n=1
    rw [coeff_sub,coeff_X_pow_self,coeff_eq_zero_of_natDegree_lt hd,sub_zero]
  · change v.1.coeff (n-1)=1
    rw [← hf.1]
    exact h.monic
  · simp [Matrix.det_fin_two]
    rw [eq]
    unfold N at he
    linear_combination he
  · simp [Matrix.trace_fin_two]

end
end LUThick

namespace LUThick
open Polynomial LUShift LUJac
variable {F : Type} [Field F] {n : ℕ} {K x y : F} {v : Pair F}

lemma advance_eq (h2 : (2:F) ≠ 0) (h : State n K v.1 v.2) (hk : K ≠ 0)
    (hf : Fine n x (shift n K v)) :
    (shift n K v).2 = X^n-v.2-X*(shift n K v).1 := by
  let D := (shift n K v).1
  have hm : D.Monic := (h.shifted hk).monic
  have hd : D.natDegree = n-1 := hf.1
  have h0 := h.pos.trans h.small
  have h3 : 2 ≤ n := by have := h.pos;have := h.small;omega
  have hs : Sign (n+1) D := (h.shifted hk).symB
  have hz : D.coeff (n-2) = 0 := by
    have he := congrArg (fun f : F[X] => f.coeff (n-2)) hs
    have eq : (-1:F[X])^(n+1) = C ((-1:F)^(n+1)) := by simp
    rw [LUCurve.neg_coeff,eq,coeff_C_mul,
      show n+1=n-2+3 by omega,pow_add,show (-1:F)^3= -1 by ring] at he
    apply (mul_eq_zero.mp (_ : 2*(-1:F)^(n-2)*D.coeff (n-2) = 0)).resolve_left
      (mul_ne_zero h2 (pow_ne_zero _ (by simp)))
    linear_combination he
  have he : (X^n-v.2-X*D).degree < D.degree := by
    have hp : v.2.degree < D.degree := (h.other hk).low
    rw [degree_eq_natDegree hm.ne_zero,hd] at hp ⊢
    apply (degree_lt_iff_coeff_zero _ _).mpr
    rintro (_|i) hi
    · omega
    rw [coeff_sub,coeff_sub,coeff_X_pow,(degree_lt_iff_coeff_zero _ _).mp hp _ hi,
        sub_zero,mul_comm X,coeff_mul_X]
    split
    · rename_i hh
      rw [show i=D.natDegree by omega]
      exact sub_eq_zero.mpr (show D.coeff D.natDegree=1 from hm).symm
    · by_cases ha : i=n-2
      · rw [ha,hz,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < i),sub_self]
  change (X^n-v.2)%D = _
  have hh : D ∣ X^n-v.2 - (X^n-v.2)%D :=
    ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod _ _)).symm⟩
  refine LUCount.short_eq hm.ne_zero (degree_mod_lt _ hm.ne_zero) he ?_
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact dvd_add (dvd_sub_comm.mp hh) (dvd_mul_left _ _)

lemma conjugate (h2 : (2:F) ≠ 0) (h : State n K v.1 v.2) (hk : K ≠ 0)
    (hf : Fine n x v) (hg : Fine n x (shift n K v)) :
    ∃ c : F, c ≠ 0 ∧ M X c * frame n K v = frame n K (shift n K v) * M X c ∧
      ∀ y : F, y^2-x^n*y+K=0 →
        (y-v.2.eval x)/v.1.eval x * (x-(y-(shift n K v).2.eval x)/(shift n K v).1.eval x) = c := by
  let u := shift n K v
  obtain ⟨_,_,hd,_,c,hc,hc'⟩ := frame_data h hk hf
  have hd' := (frame_data (h.shifted hk) hk hg).2.2.1
  have hv := advance_eq h2 h hk hg
  let P := v.2
  let Q := u.2
  let B := v.1
  let D := u.1
  let H := N n K u.2 / u.1
  change Q = X^n-P-X*D at hv
  change N n K P / B = C c * D at hc'
  change (!![X^n-P,N n K P / B;B,P]).det=C K at hd
  change (!![X^n-Q,H;D,Q]).det=C K at hd'
  rw [hc'] at hd
  simp [Matrix.det_fin_two] at hd hd'
  have hk' : H = X*(Q-P)+C c*B := by
    have hn : D ≠ 0 := (h.shifted hk).monic.ne_zero
    apply mul_right_cancel₀ hn
    linear_combination hd - hd' + (P-Q)*hv
  refine ⟨-c,neg_ne_zero.mpr hc,?_,?_⟩
  · change M X (-c) * !![X^n-P,N n K P / B;B,P] = !![X^n-Q,H;D,Q] * M X (-c)
    rw [hc',hk',hv]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · intro y hy
    have he := congrArg (Polynomial.eval x) hd
    simp only [eval_sub,eval_pow,eval_X,eval_mul,eval_C] at he
    change (y-P.eval x)/B.eval x * (x-(y-Q.eval x)/D.eval x) = -c
    rw [hv,eval_sub,eval_sub,eval_mul,eval_pow,eval_X]
    have hB : B.eval x ≠ 0 := hf.2
    have hD : D.eval x ≠ 0 := hg.2
    field_simp
    linear_combination -hy - he
end LUThick

namespace LUThick
open Polynomial LUShift LUJac
variable {F : Type} [Field F] {n l : ℕ} {K x y : F} {v : Pair F}
noncomputable section

def Ratio (x : F) : F → List F → F → Prop
  | r,[],s => r=s
  | r,c::w,s => ∃ u : F, r*(x-u)=c ∧ Ratio x u w s

def value (x y : F) (v : Pair F) := (y-v.2.eval x)/v.1.eval x

lemma oneHead (a : F) : Head (M X a) 1 := by
  refine ⟨?_,by simp [LUJac.M],by simp [LUJac.M],by simp [LUJac.M,coeff_one],by simp [LUJac.M]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [LUJac.M]

lemma jac_head (w : List F) (hn : 0 < w.length) : Head (P X w) w.length := by
  induction w with
  | nil => simp at hn
  | cons a w ih =>
    cases w with
    | nil => simpa [P] using oneHead a
    | cons b w => exact (ih (by simp)).mul (oneHead a)

lemma jac_sub (w : List F) (hn : 0 < w.length) :
    (P X w 1 0).coeff (w.length-1) = 1 := by
  induction w with
  | nil => simp at hn
  | cons a w ih =>
    cases w with
    | nil => simp [P,LUJac.M]
    | cons b w =>
      have hl := jac_head (b::w) (by simp)
      rw [P,List.length_cons,Nat.add_sub_cancel,Matrix.mul_apply,Fin.sum_univ_two]
      change (P X (b::w) 1 0 * X + P X (b::w) 1 1 * 1).coeff (b::w).length = 1
      rw [mul_one,coeff_add,hl.2.2.2.2,add_zero,List.length_cons,coeff_mul_X]
      exact ih (by simp)

lemma jac_det (w : List F) : (P X w).det=C w.prod := by
  induction w with
  | nil => simp [P]
  | cons a w ih =>
    rw [P,Matrix.det_mul,ih,List.prod_cons,map_mul,mul_comm]
    simp [LUJac.M,Matrix.det_fin_two]

lemma follow (h2 : (2:F) ≠ 0) (h : State n K v.1 v.2) (hk : K ≠ 0)
    (hy : y^2-x^n*y+K=0) (hf : ∀ i ≤ l, Fine n x ((shift n K)^[i] v)) :
    let u := (shift n K)^[l] v
    ∃ w : List F, w.length=l ∧ (∀ c ∈ w, c ≠ 0) ∧
      P X w * frame n K v = frame n K u * P X w ∧
      Ratio x (value x y v) w (value x y u) ∧ State n K u.1 u.2 := by
  induction l generalizing v with
  | zero => exact ⟨[],rfl,by simp,by simp [P],rfl,h⟩
  | succ l ih =>
    have hf' : ∀ i ≤ l, Fine n x ((shift n K)^[i] (shift n K v)) := by
      intro i hi
      simpa only [Function.iterate_succ_apply] using hf (i+1) (by omega)
    obtain ⟨w,hl,hz,he,hr,hs⟩ := ih (h.shifted hk) hf'
    obtain ⟨c,hc,hm,ht⟩ := conjugate h2 h hk (hf 0 (by omega)) (hf' 0 (by omega))
    dsimp only
    rw [Function.iterate_succ_apply]
    refine ⟨c::w,by simp [hl],List.forall_mem_cons.mpr ⟨hc,hz⟩,?_,⟨_,ht y hy,hr⟩,hs⟩
    rw [P,Matrix.mul_assoc,hm,← Matrix.mul_assoc,he,Matrix.mul_assoc]
end
end LUThick

open LUThick Polynomial LUJac in
theorem lu_periodic_ratio (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (h4 : 4 ≤ n) (hn : (n:F) ≠ 0) (hq : 60*(n+1) < Nat.card F) :
    ∃ (w : List F) (x r : F), w.length=n ∧ (∀ a ∈ w, a ≠ 0) ∧ (P X w).trace=X^n ∧
      x ≠ 0 ∧ Ratio x r w r := by
  obtain ⟨K,x,y,v,hk,hx,hy,hs,hf⟩ := lu_shift_avoid F h2 n h4 hn hq
  obtain ⟨w,hl,hz,he,hr,hu⟩ := follow h2 hs hk hy hf
  have hpos : 0 < w.length := by omega
  obtain ⟨ha,ha',hd,ht,_⟩ := frame_data hs hk (hf 0 (by omega))
  have hb := (frame_data hu hk (hf n le_rfl)).1
  obtain ⟨he',hb'⟩ := unique_matrix ha hb (hl ▸ jac_head w hpos) ha'
    (by rw [← hl];exact jac_sub w hpos) hk hd (jac_det w) he
  have hv : (LUShift.shift n K)^[n] v = v := Prod.ext
    (congrArg (fun M : Mat F => M 1 0) hb') (congrArg (fun M : Mat F => M 1 1) hb')
  rw [hv] at hr
  exact ⟨w,x,_,hl,hz,he' ▸ ht,hx,hr⟩
