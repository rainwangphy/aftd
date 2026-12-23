import AFTD.Prelude
import AFTD.Kb.Physics.K2mRandomizedNegativity
import AFTD.Kb.Physics.CczFlowerNegativitySandwich
import AFTD.Kb.Physics.BipartiteNegativity
import AFTD.Kb.Tcs.MatrixTraceNorm

/-!
# k2m_half_negativity_bounds

Topic: quantum_mechanics   Node: 75c8d84aa03c

Provenance: helper lemma. OP-2960, IN-1516. Finite estimate for the two-center cut in the randomized graph-state model of arXiv:2506.20075, Section II. Uses the trace-one bounds from ccz_flower_negativity_sandwich. The half-success phase condition was identified in experiments 50082 and 50085.

For m positive, multiply the two-center negativity of the randomized complete bipartite graph K_{2,m} at success probability one half by 4 times 2^m. It differs from the square root of 3 times (2^m minus 1) by at most one.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500
noncomputable section
namespace TwoHubHalf

abbrev Bits (m : ℕ) := Fin m → Fin 2
abbrev Idx (m : ℕ) := Bits 2 × Bits m
variable {m : ℕ}

def left (x : Idx m) : ℝ := if x.1 = 0 then 1 else 0
def right (x : Idx m) : ℝ := if x.2 = 0 then 1 else 0
def hub (x : Idx m) : ℝ := if x = 0 then 1 else 0
def both (x : Idx m) : ℝ := if x.1 = 0 ∨ x.2 = 0 then 0 else 1
def ent (x y : Idx m) : ℝ :=
  left x * left y + right x * right y - hub x * hub y +
    hub x * both y + both x * hub y + (if x=y then both x else 0)

def normc (m : ℕ) : ℝ := 1/(4*2^m)
def mat (m : ℕ) : Matrix (Idx m) (Idx m) ℂ :=
  Matrix.of (fun x y => ((normc m * ent x y : ℝ) : ℂ))

lemma eq0 (x : Idx m) : x = 0 ↔ x.1 = 0 ∧ x.2 = 0 := Prod.ext_iff

lemma ent_same (x : Idx m) : ent x x = 1 := by
  by_cases a : x.1 = 0 <;> by_cases b : x.2 = 0 <;>
    norm_num [ent,left,right,both,hub,eq0,a,b]

lemma ent_iff (x y : Idx m) :
    ent x y = if x=y ∨ ((y.1=0 ∨ x.2=0) ∧ (x.1=0 ∨ y.2=0)) then 1 else 0 := by
  by_cases e : x = y
  · subst y; simp [ent_same]
  by_cases a : x.1 = 0 <;> by_cases b : x.2 = 0 <;>
    by_cases c : y.1 = 0 <;> by_cases d : y.2 = 0 <;>
    norm_num [ent,left,right,both,hub,eq0,a,b,c,d,e]

def hit (x y : Idx m) (e : Fin 2 × Fin m) := y.1 e.1 = 1 ∧ x.2 e.2 = 1
instance hitDec (x y : Idx m) (e : Fin 2 × Fin m) : Decidable (hit x y e) := by
  unfold hit
  infer_instance

lemma one_coord {k : ℕ} {a : Bits k} (h : a ≠ 0) : ∃ i, a i = 1 := by
  by_contra! hn
  apply h
  funext i
  exact (show ∀ j : Fin 2, j ≠ 1 → j = 0 by decide) (a i) (hn i)

lemma no_hit (x y : Idx m) : (∀ e, ¬ hit x y e) ↔ y.1=0 ∨ x.2=0 := by
  constructor
  · intro h
    by_contra! a
    obtain ⟨i,hi⟩ := one_coord a.1
    obtain ⟨j,hj⟩ := one_coord a.2
    exact h (i,j) ⟨hi,hj⟩
  rintro (h|h) e <;> simp [hit,h]

lemma aligned (x y : Idx m) :
    (∀ e, hit x y e ↔ hit y x e) ↔
      x=y ∨ ((y.1=0 ∨ x.2=0) ∧ (x.1=0 ∨ y.2=0)) := by
  constructor
  · intro h
    by_cases p : ∀ e, ¬hit x y e
    · exact Or.inr ⟨(no_hit x y).mp p,(no_hit y x).mp (fun e g => p e ((h e).mpr g))⟩
    push Not at p
    obtain ⟨⟨i,j⟩,p⟩ := p
    have q := (h (i,j)).mp p
    left
    have same : ∀ a b : Fin 2, (a=1 ↔ b=1) → a=b := by decide
    apply Prod.ext
    · funext k
      apply same
      have f := h (k,j)
      exact ⟨fun l => (f.mpr ⟨l,q.2⟩).1,fun l => (f.mp ⟨l,p.2⟩).1⟩
    · funext k
      apply same
      have f := h (i,k)
      exact ⟨fun l => (f.mp ⟨p.1,l⟩).2,fun l => (f.mpr ⟨q.1,l⟩).2⟩
  rintro (rfl|⟨a,b⟩) e
  · exact Iff.rfl
  exact iff_of_false ((no_hit x y).mpr a e) ((no_hit y x).mpr b e)

def phase (x y : Idx m) (e : Fin 2 × Fin m) : ℂ := if hit x y e then -1 else 1

lemma mask (x y : Idx m) :
    (∏ e, ((1:ℂ)/2 * (phase x y e * phase y x e) + 1/2)) = (ent x y : ℂ) := by
  classical
  rw [ent_iff]
  split
  next h =>
    have a := (aligned x y).mpr h
    rw [Complex.ofReal_one]
    apply prod_eq_one
    intro e _
    unfold phase
    simp only [a e]
    split <;> norm_num
  next h =>
    rw [Complex.ofReal_zero]
    have bad := mt (aligned x y).mp h
    push Not at bad
    obtain ⟨e,he⟩ := bad
    apply prod_eq_zero (mem_univ e)
    by_cases a : hit x y e <;> by_cases b : hit y x e <;>
      simp [phase,a,b] at he ⊢

lemma identity (m : ℕ) :
    k2m_randomized_negativity m (1/2) = ((mat m).traceNorm-1)/2 := by
  unfold k2m_randomized_negativity bipartite_negativity
  congr 3
  ext x y
  rw [Matrix.of_apply,Matrix.sum_apply,mat,Matrix.of_apply,Complex.ofReal_mul,←mask,
      Finset.prod_add,Finset.mul_sum]
  have c : (normc m:ℂ) = 1/(2:ℂ)^(m+2) := by
    unfold normc
    push_cast
    rw [pow_add];ring
  refine sum_congr rfl ?_
  intro F _
  rw [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,prod_mul_distrib,prod_const,prod_const,
    prod_mul_distrib,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,c]
  change _ * ((1/(2:ℂ)^(m+2) * ∏ e ∈ F, phase x y e) * ∏ e ∈ F, phase y x e) = _
  push_cast
  rw [show (1:ℂ)-1/2 = 1/2 by ring]
  ring

lemma pos_c (m : ℕ) : 0 < normc m := by unfold normc; positivity

lemma tr (m : ℕ) : (mat m).trace.re = 1 := by
  simp only [trace,diag_apply,mat,of_apply,ent_same,mul_one,Complex.re_sum,Complex.ofReal_re]
  simp [Idx,Bits,normc]; field_simp

def vec (a : ℝ) (x : Idx m) := a*hub x+both x
def patch (m : ℕ) (s : ℝ) : Matrix (Idx m) (Idx m) ℂ :=
  (normc m:ℂ) • (FlowerCut.outer hub + ((1/(2*s):ℝ):ℂ) • FlowerCut.outer (vec (-s)))

lemma patch_pos (m : ℕ) (s : ℝ) (hs : 0 < s) : (patch m s).PosSemidef := by
  exact ((FlowerCut.op _).add ((FlowerCut.op _).smul
    (Complex.zero_le_real.mpr (by positivity)))).smul (Complex.zero_le_real.mpr (pos_c m).le)

lemma both_nonneg (x : Idx m) : 0 ≤ both x := by unfold both; split <;> norm_num

lemma repaired (m : ℕ) (s : ℝ) (hs : 0 < s) : (mat m + patch m s).PosSemidef := by
  let B : Matrix (Idx m) (Idx m) ℂ := diagonal (fun i => (both i:ℂ))
  have hb : B.PosSemidef := posSemidef_diagonal_iff.mpr
    (fun i => Complex.zero_le_real.mpr (both_nonneg i))
  have e : mat m + patch m s =
      (normc m:ℂ) • (FlowerCut.outer left + FlowerCut.outer right + B +
       ((1/(2*s):ℝ):ℂ) • FlowerCut.outer (vec s)) := by
    ext x y
    simp only [Matrix.add_apply,mat,of_apply,patch,Matrix.smul_apply,smul_eq_mul,
      FlowerCut.oa,B,diagonal_apply,ent,vec]
    by_cases h : x=y <;> simp [h] <;> field_simp <;> ring
  rw [e]
  exact ((((FlowerCut.op _).add (FlowerCut.op _)).add hb).add
    ((FlowerCut.op _).smul (Complex.zero_le_real.mpr (by positivity)))).smul
      (Complex.zero_le_real.mpr (pos_c m).le)

lemma card_both (m : ℕ) : (∑ i : Idx m, both i) = 3*(2^m-1) := by
  have a (x : Idx m) : both x = 1-left x-right x+hub x := by
    by_cases l : x.1=0 <;> by_cases r : x.2=0 <;> norm_num [both,left,right,hub,eq0,l,r]
  simp only [a,sum_add_distrib,sum_sub_distrib]
  have h : (∑ i : Idx m, hub i) = 1 := by simp [hub]
  rw [h]
  have l : (∑ i : Idx m, left i) = 2^m := by
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simp [left,Bits]
  have r : (∑ i : Idx m, right i) = 4 := by
    rw [Fintype.sum_prod_type]
    simp [right,Bits]
  rw [l,r]
  simp [Idx,Bits]; ring

lemma norm_vec (m : ℕ) (a : ℝ) :
    (∑ i : Idx m, vec a i*vec a i) = a^2+3*(2^m-1) := by
  have e (x : Idx m) : vec a x*vec a x = (if x=0 then a^2 else 0) + both x := by
    by_cases h : x=0
    · simp [h,vec,hub,both,sq]
    simp [vec,hub,h]
    unfold both
    split <;> ring
  simp only [e,sum_add_distrib,card_both]
  simp

lemma tr_patch (m : ℕ) (s : ℝ) (_hs : 0 < s) (e : s^2=3*(2^m-1)) :
    (patch m s).trace.re = normc m*(s+1) := by
  rw [patch,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul]
  have a : (∑ i : Idx m, hub i * hub i) = 1 := by simp [hub]
  simp only [smul_eq_mul,trace,diag_apply,FlowerCut.oa,←Complex.ofReal_sum,←Complex.ofReal_mul,
    ←Complex.ofReal_add,Complex.ofReal_re,norm_vec,a,←e]
  field_simp
  ring

lemma quad (m : ℕ) (a : ℝ) :
    (∑ x : Idx m, ∑ y : Idx m, vec a x * ent x y * vec a y) =
      a^2+(2*a+1)*(3*(2^m-1)) := by
  have pt (x y : Idx m) : vec a x * ent x y * vec a y =
      (if x=0 then a * vec a y else 0) + (if y=0 then both x*a else 0)
        + (if y=x then both x else 0) := by
    by_cases hx : x = 0
    · subst x
      have z : ent (0:Idx m) y = 1 := by simp [ent_iff]
      simp [z,vec,hub,both]
    by_cases hy : y = 0
    · subst y
      have z : ent x 0 = 1 := by simp [ent_iff]
      simp [z,vec,hub,both,hx,Ne.symm hx]
    by_cases h : y=x
    · subst y
      simp only [vec,hub,hx,if_false,mul_zero,zero_add,if_true,ent_same,mul_one]
      unfold both
      split <;> norm_num
    by_cases r : x.1=0 ∨ x.2=0
    · simp [vec,hub,both,hx,hy,h,r]
    by_cases s : y.1=0 ∨ y.2=0
    · simp [vec,hub,both,hx,hy,h,s]
    push Not at r s
    simp [ent_iff,Ne.symm h,hx,hy,r.1,s.2,h]
  have total : (∑ x : Idx m, vec a x) = a+3*(2^m-1) := by
    simp [vec,sum_add_distrib,hub,card_both]
  simp only [pt,sum_add_distrib]
  rw [sum_comm (f:=fun x y : Idx m => if x=0 then a * vec a y else 0)]
  simp [←mul_sum,←sum_mul,total,card_both]
  ring
end TwoHubHalf
end

open TwoHubHalf

theorem k2m_half_negativity_bounds (m : ℕ) (hm : 0 < m) :
    (Real.sqrt (3*((2:ℝ)^m-1))-1)/(4*2^m) ≤ k2m_randomized_negativity m (1/2) ∧
    k2m_randomized_negativity m (1/2) ≤ (Real.sqrt (3*((2:ℝ)^m-1))+1)/(4*2^m) := by
  let s := Real.sqrt (3*((2:ℝ)^m-1))
  have hp : 0 < 3*((2:ℝ)^m-1) :=
    mul_pos (by norm_num) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne'))
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have e : s^2=3*((2:ℝ)^m-1) := Real.sq_sqrt hp.le
  have z := FlowerCut.spectral _ _ (patch_pos m s hs) (repaired m s hs) (tr m)
  rw [identity]
  constructor
  · have h := FlowerCut.test_psd (fun x y : Idx m => ent x y) (normc m) _ z.2 (vec (-s))
    rw [quad,norm_vec,←e] at h
    have t : 0 < 2*s^2 := by positivity
    apply le_of_mul_le_mul_left _ t
    rw [show (Real.sqrt (3*((2:ℝ)^m-1))-1)/(4*2^m) = normc m*(s-1) by unfold normc s;ring]
    linarith only [h]
  · refine z.1.trans_eq ?_
    rw [tr_patch m s hs e]
    unfold normc s
    ring
