import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# lu_curve_points

Topic: graphs   Node: 89cc7a1208e9

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Over a finite field E of odd characteristic with Q elements, for every positive integer n with Q > 400n² and every nonzero K in E, at least 9Q/20 elements x admit y in E such that y² − xⁿy + K = 0.
-/

namespace LUCount
open Polynomial Finset
variable {E : Type} [Field E] [Fintype E]
noncomputable section
open Classical

def sq (x : E) : ℤ := ∑ y : E, if y^2=x then 1 else 0

omit [Fintype E] in
lemma poly_bound {s : Finset E} (n : ℕ) (hn : 0 < n) (b : E)
    (h : ∀ x ∈ s, x^n=b) : s.card ≤ n := by
  let P : E[X] := X^n-C b
  have he : P.degree = ↑n := by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X_pow]
    exact degree_C_le.trans_lt (by exact_mod_cast hn)
  have hp : P ≠ 0 := by intro e;rw [e,degree_zero] at he;exact WithBot.coe_ne_bot he.symm
  rw [← natDegree_eq_of_degree_eq_some he]
  apply card_le_degree_of_subset_roots
  intro x hx
  change x ∈ s at hx
  rw [mem_roots hp]
  simp [IsRoot,P,h x hx]

lemma sq_bound (x : E) : sq x ≤ 2 := by
  have h : #{y : E | y^2=x} ≤ 2 := poly_bound 2 (by decide) x (fun _ hy => (mem_filter.mp hy).2)
  simpa [sq,← sum_filter] using (show (#{y : E | y^2=x} : ℤ) ≤ 2 by exact_mod_cast h)

lemma sum_ite {α : Type} [Fintype α] (x : α) (f : α → ℤ) :
    (∑ a : α, (if x=a then (1:ℤ) else 0) * f a) = f x := by
  simp [ite_mul]

lemma mass (t : E) : (∑ a : E, sq (t-a)) = Fintype.card E := by
  unfold sq
  rw [sum_comm]
  have he (y a : E) : y^2=t-a ↔ t-y^2=a := by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add',eq_comm]
  simp_rw [he]
  simp

lemma pair (h2 : (2:E) ≠ 0) (u v : E) :
    (∑ a : E, (sq (u-a)-1)*(sq (v-a)-1)) ≤
      if u=v then (Fintype.card E : ℤ) else 0 := by
  have h : (∑ a : E, sq (u-a)*sq (v-a)) ≤
      (if u=v then (Fintype.card E : ℤ) else 0) + Fintype.card E := by
    have he : (∑ a : E, sq (u-a)*sq (v-a)) =
        ∑ y : E, ∑ z : E, if y^2-z^2=u-v then (1:ℤ) else 0 := by
      conv_lhs => arg 2; ext a; lhs; unfold sq
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      simp_rw [show ∀ a : E, y^2=u-a ↔ u-y^2=a by intro a;rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add',eq_comm]]
      rw [sum_ite]
      unfold sq
      apply sum_congr rfl
      intro z _
      have e : z^2=v-(u-y^2) ↔ y^2-z^2=u-v := by
        constructor <;> intro e <;> linear_combination -e
      simp [e]
    rw [he]
    by_cases h : u=v
    · subst v
      simp only [sub_self,sub_eq_zero,if_true]
      have hl := sum_le_sum (s:=univ) (fun (y : E) _ => sq_bound (y^2))
      simpa [sq,eq_comm,two_mul,mul_two] using hl
    rw [if_neg h,zero_add]
    let e : E × E ≃ E × E := {
      toFun := fun p => (p.1-p.2,p.1+p.2)
      invFun := fun p => ((p.1+p.2)/2,(p.2-p.1)/2)
      left_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> field_simp <;> ring }
    have hv : (∑ y : E, ∑ z : E, if y^2-z^2=u-v then (1:ℤ) else 0) =
        ∑ a : E, ∑ b : E, if a*b=u-v then (1:ℤ) else 0 := by
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      apply Fintype.sum_equiv e
      rintro ⟨x,y⟩
      simp only [e,Equiv.coe_fn_mk,show (x-y)*(x+y)=x^2-y^2 by ring]
    rw [hv]
    have hl (a : E) : (∑ b : E, if a*b=u-v then (1:ℤ) else 0) ≤ 1 := by
      by_cases ha : a=0
      · simp [ha,(sub_ne_zero.mpr h).symm]
      · simp_rw [show ∀ b : E, a*b=u-v ↔ b=(u-v)/a by intro b; rw [eq_div_iff ha,mul_comm a]]
        simp
    simpa using sum_le_sum (s:=univ) (fun a _ => hl a)
  simp_rw [show ∀ x y : ℤ, (x-1)*(y-1) = x*y-x-y+1 by intros;ring]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,mass,mass]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

def bias (n : ℕ) (a : E) := ∑ x : E, (sq (x^(2*n)-a)-1)

lemma variance (h2 : (2:E) ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∑ a : E, (bias n a)^2 ≤ (2*n:ℤ)*Fintype.card E^2 := by
  let q : ℤ := Fintype.card E
  have row (x : E) : (∑ y : E, ∑ a : E, (sq (x^(2*n)-a)-1)*(sq (y^(2*n)-a)-1))
      ≤ (2*n:ℤ)*q := by
    apply le_trans (sum_le_sum (s:=univ) (fun y _ => pair h2 (x^(2*n)) (y^(2*n))))
    have ht : #{y : E | x^(2*n)=y^(2*n)} ≤ 2*n :=
      poly_bound _ (by omega) _ (fun y hy => (mem_filter.mp hy).2.symm)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    exact_mod_cast ht
  unfold bias
  simp only [show ∀ a : ℤ, a^2 = a*a from fun _ => pow_two _,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _x : E, (2*n:ℤ)*q) (sum_le_sum ?_) ?_
  · intro x _; rw [sum_comm]; simpa only [mul_comm] using row x
  simp [q]
  ring_nf
  exact le_rfl
end
end LUCount

namespace LUCount
open Polynomial Finset
variable {E : Type} [Field E] [Fintype E]
noncomputable section
open Classical

lemma scaled (n : ℕ) (a z : E) (hz : z ≠ 0) :
    bias n (z^(2*n)*a) = bias n a := by
  have e := pow_ne_zero n hz
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ z hz)
  intro x
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft₀ (z^n) e)
  intro y
  simp only [Equiv.mulLeft₀_apply,mul_pow,← mul_sub]
  rw [show (z^n)^2=z^(2*n) by rw [← pow_mul,mul_comm],mul_right_inj' (pow_ne_zero _ hz)]

lemma spread (h2 : (2:E) ≠ 0) (n : ℕ) (hn : 0 < n) (a : E) (ha : a ≠ 0) :
    ((Fintype.card E:ℤ)-1)*(bias n a)^2 ≤ (2*(n:ℤ))^2*Fintype.card E^2 := by
  let V := (univ : Finset E).erase 0
  let f := fun z : E => z^(2*n)*a
  have hV : (V.card : ℤ) = (Fintype.card E:ℤ)-1 := by
    simp only [V,card_erase_of_mem (mem_univ _),card_univ]
    rw [Int.ofNat_sub (by exact Fintype.card_pos)];simp
  have h (c : E) : ∑ z ∈ V.filter (fun z => f z = c), (bias n (f z))^2 ≤
      (2*n:ℤ)*(bias n c)^2 := by
    have ht : (V.filter (fun z => f z = c)).card ≤ 2*n := by
      apply poly_bound _ (by omega) (c/a)
      intro z hz
      exact (eq_div_iff ha).mpr (mem_filter.mp hz).2
    have he := sum_congr (s₁:=V.filter (fun z => f z = c)) rfl
      (fun z hz => congrArg (fun b => (bias n b)^2) (mem_filter.mp hz).2)
    rw [he,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
  have hh := sum_le_sum (s:=univ) (fun c _ => h c)
  rw [sum_fiberwise_of_maps_to (fun z (_ : z ∈ V) => mem_univ (f z)),← mul_sum] at hh
  have he : ∑ z ∈ V, (bias n (f z))^2 = ∑ _z ∈ V, (bias n a)^2 := by
    apply sum_congr rfl
    intro z hz
    rw [show f z=z^(2*n)*a from rfl,scaled n _ _ (mem_erase.mp hz).1]
  rw [he,sum_const,nsmul_eq_mul,hV] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (variance h2 n hn) (by positivity : (0:ℤ) ≤ 2*n)).trans
    (by ring_nf;exact le_rfl))

end
end LUCount

open Classical Finset in
theorem lu_curve_points {E : Type} [Field E] [Fintype E] (h2 : (2:E) ≠ 0)
    (n : ℕ) (hn : 0 < n) (hq : 400*n^2 < Fintype.card E) (K : E) (hk : K ≠ 0) :
    9 * Fintype.card E ≤ 20 * #{x : E | ∃ y : E, y^2-x^n*y+K=0} := by
  let a := 4*K
  have ha : a ≠ 0 := mul_ne_zero (by rw [show (4:E)=2*2 by ring];exact mul_ne_zero h2 h2) hk
  have hs := LUCount.spread h2 n hn a ha
  let Q : ℤ := Fintype.card E
  have hq' : 400*(n:ℤ)^2 < Q := by unfold Q; exact_mod_cast hq
  have hn' : 1 ≤ (n:ℤ)^2 := by exact_mod_cast (show 1 ≤ n^2 by exact Nat.one_le_pow 2 n hn)
  have hl : 9*Q ≤ 10 * ∑ x : E, LUCount.sq (x^(2*n)-a) := by
    by_contra! he
    have hu : 10 * LUCount.bias n a < -Q := by
      unfold LUCount.bias
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
      unfold Q at *
      linarith
    have hv : Q^2 < 100*(LUCount.bias n a)^2 := by nlinarith
    change (Q-1)*_ ≤ (2*(n:ℤ))^2*Q^2 at hs
    have hd := mul_lt_mul_of_pos_left hv (show 0 < Q-1 by linarith)
    have hc := mul_le_mul_of_nonneg_right (show 400*(n:ℤ)^2 ≤ Q-1 by linarith) (show 0≤Q^2 by nlinarith)
    nlinarith
  let P := fun x : E => ∃ y : E, y^2-x^n*y+K=0
  have hb (x : E) : LUCount.sq (x^(2*n)-a) ≤ if P x then 2 else 0 := by
    split
    · exact LUCount.sq_bound _
    · rename_i he
      have hz : ∀ y : E, y^2 ≠ x^(2*n)-a := by
        intro y hy
        apply he
        refine ⟨(y+x^n)/2,?_⟩
        rw [mul_comm 2 n,pow_mul] at hy
        unfold a at hy
        field_simp
        linear_combination hy
      simp [LUCount.sq,hz]
  have h := sum_le_sum (s:=univ) (fun x _ => hb x)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h
  have he : 9*Q ≤ 20 * ((univ.filter P).card : ℤ) := by linarith
  unfold Q P at he
  exact_mod_cast he
