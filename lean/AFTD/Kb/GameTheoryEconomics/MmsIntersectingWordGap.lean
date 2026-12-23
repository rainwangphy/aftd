import AFTD.Prelude

/-!
# mms_intersecting_word_gap

Topic: fair_division   Node: 89107d3c1478

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here for the protected loss reduction. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. For related direct product stability see arXiv:1904.02595.

Let q be at least 100 and r at most q+1. If each pair of length-r words from a family F over q symbols agrees somewhere, and no coordinate is constant on F (for every coordinate and symbol some word in F differs from it there), then 20 times q times the size of F is at most 19 times q to the power r.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def av (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

lemma cong {f g : X → ℝ} (e : ∀ x, f x = g x) : av f = av g := congrArg av (funext e)
lemma mono {f g : X → ℝ} (e : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => e x)) (by positivity)
lemma nn {f : X → ℝ} (e : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun x _ => e x)) (by positivity)
lemma zero : av (fun _ : X => 0) = 0 := by simp [av]
lemma const [Nonempty X] (a : ℝ) : av (fun _ : X => a) = a := by
  have h : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ a h.ne'
lemma plus (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
lemma minus (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]
lemma scale (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := by
  simp only [av,← Finset.mul_sum]; ring
lemma right (a : ℝ) (f : X → ℝ) : av (fun x => f x * a) = av f * a := by
  simp only [av,← Finset.sum_mul]; ring
lemma commute (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]
lemma distribute {κ : Type} (s : Finset κ) (f : X → κ → ℝ) :
    av (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av (fun x => f x i) := by
  simp only [av,← sum_div]; rw [sum_comm]
lemma times (f : X → ℝ) (g : Y → ℝ) :
    av f * av g = av (fun x => av (fun y => f x * g y)) := by
  simp only [scale,right]

lemma pair_mean (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun z : X × Y => f z.1 z.2) := by
  simp only [av,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← sum_div]
  ring

variable [DecidableEq I]
lemma independent [Nonempty X] (S : Finset I) (f : I → X → ℝ) :
    av (fun x : I → X => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, av (f i) := by
  have full (g : I → X → ℝ) :
      av (fun x : I → X => ∏ i, g i (x i)) = ∏ i, av (g i) := by
    simp only [av,← Fintype.prod_sum g,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fun,Nat.cast_pow]
  have h := full (fun i a => if i ∈ S then f i a else 1)
  have e (i) : av (fun a => if i ∈ S then f i a else 1) = if i ∈ S then av (f i) else 1 := by
    by_cases hi : i ∈ S <;> simp [hi,const]
  simpa only [e,Fintype.prod_ite_mem] using h

lemma one [Nonempty X] (i : I) (g : X → ℝ) :
    av (fun x : I → X => g (x i)) = av g := by
  simpa using independent ({i} : Finset I) (fun _ => g)

lemma refresh [Nonempty X] (i : I) (g : (I → X) → ℝ) :
    av g = av (fun x : I → X => av fun a => g (Function.update x i a)) := by
  let e : ((I → X) × X) ≃ ((I → X) × X) :=
    Function.Involutive.toPerm (fun z => (Function.update z.1 i z.2,z.1 i))
      (by rintro ⟨x,a⟩; simp)
  have h : av (fun z : (I → X) × X => g z.1) =
      av (fun z : (I → X) × X => g (Function.update z.1 i z.2)) := by
    unfold av
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun z => by
      change g z.1 = g (Function.update (Function.update z.1 i z.2) i (z.1 i))
      simp
  rw [pair_mean]
  have t := pair_mean (fun (x : I → X) (_ : X) => g x)
  simp only [const] at t
  exact t.trans h

lemma centered [Nonempty X] (i : I) (g : X → ℝ) (hg : av g = 0) (f : (I → X) → ℝ)
    (ign : ∀ x a, f (Function.update x i a) = f x) :
    av (fun x => g (x i) * f x) = 0 := by
  rw [refresh i]
  simp only [Function.update_self,ign,right,hg,zero_mul,zero]

def flag (p : Prop) : ℝ := if p then 1 else 0

lemma flag_nonneg (p) : 0 ≤ flag p := by simp [flag]; split <;> norm_num
lemma flag_mul (p : Prop) (a : ℝ) : flag p * a = if p then a else 0 := by
  by_cases h : p <;> simp [flag,h]
lemma flag_same (p : Prop) : flag p * flag p = flag p := by
  by_cases h : p <;> simp [flag,h]

lemma flag_ne {p : Prop} (h : flag p ≠ 0) : p := by
  by_contra e
  exact h (by simp [flag,e])

lemma flag_bit (p : Prop) : flag p = 0 ∨ flag p = 1 := by
  by_cases h : p <;> simp [flag,h]

lemma flag_eq (p : Prop) [Decidable p] : flag p = if p then 1 else 0 := by
  by_cases h : p <;> simp [flag,h]

lemma point (a : X) (g : X → ℝ) :
    av (fun x => flag (a=x) * g x) = g a / Fintype.card X := by
  simp only [av,flag_mul]
  simp

lemma atom (a : X) : av (fun x => flag (a=x)) = 1 / (Fintype.card X : ℝ) := by
  simpa using point a (fun _ => 1)

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def K (a b : Fin q) : ℝ := q * flag (a = b) - 1

lemma kmean (a : Fin q) : av (fun b => K a b) = 0 := by
  simp only [K,minus,scale,atom,const,Fintype.card_fin]
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
  <;> ring

lemma flip (a b : Fin q) : K a b = K b a := by simp [K,eq_comm]
lemma contract (a b : Fin q) : av (fun z => K a z * K b z) = K a b := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  calc
    _ = av (fun z => q * (flag (a=z)* K b z) - K b z) := by
      apply cong
      intro z
      change ((q:ℝ) * flag (a=z)-1)*_ = _
      ring
    _ = _ := by
      rw [minus,scale,point,kmean,sub_zero,Fintype.card_fin,flip a]
      field_simp

def ker (s : Finset I) (x y : I → Fin q) : ℝ := ∏ i ∈ s, K (x i) (y i)
def W (f : (I → Fin q) → ℝ) (s : Finset I) : ℝ :=
  av fun x => av fun y => f x * f y * ker s x y

lemma W_nn (f : (I → Fin q) → ℝ) (s : Finset I) : 0 ≤ W f s := by
  have id (x y : I → Fin q) :
      av (fun z => ker s x z * ker s y z) = ker s x y := by
    simp only [ker,← prod_mul_distrib]
    rw [independent s (fun i a => K (x i) a * K (y i) a)]
    simp only [contract]
  have e : W f s = av (fun z => av (fun x => f x * ker s x z) *
      av (fun y => f y * ker s y z)) := by
    simp only [times (fun x => f x * ker s x _) (fun y => f y * ker s y _)]
    rw [commute (fun z x => av fun y => (f x * ker s x z) * (f y * ker s y z))]
    apply cong
    intro x
    rw [commute (fun z y => (f x * ker s x z) * (f y * ker s y z))]
    apply cong
    intro y
    rw [← id x y,←scale]
    apply cong
    intro z
    ring
  rw [e]
  exact nn (fun z => mul_self_nonneg _)

lemma W_empty (f : (I → Fin q) → ℝ) : W f ∅ = av f ^ 2 := by
  unfold W
  simp only [ker,prod_empty,mul_one,scale,right,pow_two]

lemma expand (f : (I → Fin q) → ℝ) (c : ℝ) :
    (∑ s : Finset I, c ^ s.card * W f s) =
      av (fun x => av fun y => f x * f y * ∏ i, (1 + c * K (x i) (y i))) := by
  simp only [prod_one_add,powerset_univ,mul_sum,distribute]
  apply sum_congr rfl
  intro s _
  unfold W
  rw [←scale]
  apply cong
  intro x
  rw [←scale]
  apply cong
  intro y
  rw [prod_mul_distrib,prod_const]
  unfold ker
  ring

lemma allW (f : (I → Fin q) → ℝ) (bit : ∀ x, f x * f x = f x) :
    ∑ s, W f s = av f := by
  have h := expand f 1
  simp only [one_pow,one_mul] at h
  rw [h]
  apply cong
  intro x
  have delta (y : I → Fin q) : (∏ i, (1 + K (x i) (y i))) =
      flag (x=y) * Fintype.card (I → Fin q) := by
    by_cases e : x = y
    · subst y
      simp [K,flag,Fintype.card_fun]
    have p : ∃ i, x i ≠ y i := by
      by_contra! no
      exact e (funext no)
    obtain ⟨i,ne⟩ := p
    rw [prod_eq_zero (mem_univ i) (by simp [K,flag,ne])]
    simp [flag,e]
  simp only [delta]
  calc
    _ = av (fun y => flag (x=y)*(f x*f y) * Fintype.card (I → Fin q)) := by
      apply cong
      intro y
      ring
    _ = f x := by
      rw [right,point,bit]
      exact div_mul_cancel₀ _ (by positivity)

lemma zeroW (f : (I → Fin q) → ℝ) (hq : 2 ≤ q)
    (hit : ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ i, x i = y i) :
    ∑ s : Finset I, (-1/((q:ℝ)-1)) ^ s.card * W f s = 0 := by
  have h : (1:ℝ) < q := by exact_mod_cast hq
  rw [expand,←zero (X := I → Fin q)]
  apply cong
  intro x
  rw [←zero (X := I → Fin q)]
  apply cong
  intro y
  by_cases a : f x = 0
  · simp [a]
  by_cases b : f y = 0
  · simp [b]
  obtain ⟨i,e⟩ := hit _ _ a b
  have p : 1 + -1/((q:ℝ)-1) * K (x i) (y i) = 0 := by
    simp only [K,flag,e,if_true,mul_one]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring
  rw [prod_eq_zero (mem_univ i) p,mul_zero]

def singleton (f : (I → Fin q) → ℝ) := ∑ i, W f {i}

lemma filter_one (f : (I → Fin q) → ℝ) :
    (∑ s : Finset I, (if s.card = 1 then W f s else 0)) = singleton f := by
  have eq : univ.filter (fun s : Finset I => s.card = 1) =
      (univ : Finset I).image (fun i => {i} : I → Finset I) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,card_eq_one,mem_image]
    exact exists_congr fun i => eq_comm
  rw [← sum_filter,eq,sum_image]
  · rfl
  intro i _ j _ e
  simpa using e

lemma eigenvalue (q n : ℕ) (hq : 2 ≤ q) :
    (if n = 0 then (q:ℝ)-1 else 0) ≤
      ((q:ℝ)-1)*(-1/((q:ℝ)-1))^n +
      (if n = 1 then (1 : ℝ) else 0) + (1/((q:ℝ)-1))^2 := by
  have h : (1:ℝ) ≤ (q:ℝ)-1 := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let a := 1/((q:ℝ)-1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := by unfold a; exact one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num)
  have hc : ((q:ℝ)-1)*a = 1 := by unfold a; field_simp
  rw [neg_div]
  change _ ≤ _ * (-a)^n + _ + a^2
  match n with
  | 0 => simp [sq_nonneg]
  | 1 => simp; nlinarith [sq_nonneg a]
  | 2 => norm_num; nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)-1 by linarith) (sq_nonneg a)]
  | n+3 =>
    have hd : -a^(n+3) ≤ (-a)^(n+3) := by
      simpa [abs_of_nonneg ha,abs_pow] using neg_abs_le ((-a)^(n+3))
    have e := mul_le_mul_of_nonneg_left hd (show 0 ≤ (q:ℝ)-1 by linarith)
    have e' : ((q:ℝ)-1)*a^(n+3) ≤ a^2 := by
      rw [pow_succ, mul_left_comm, hc, mul_one]
      exact pow_le_pow_of_le_one ha hb (by omega)
    simp only [show n+3 ≠ 0 by omega,show n+3 ≠ 1 by omega,if_false]
    linarith

lemma first_bound (f : (I → Fin q) → ℝ) (hq : 2 ≤ q) (bit : ∀ x, f x * f x = f x)
    (hit : ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ i, x i = y i) :
    ((q:ℝ)-1)*(av f)^2 ≤ singleton f + (1/((q:ℝ)-1))^2 * av f := by
  have h (s : Finset I) :
      (if s = ∅ then ((q:ℝ)-1)*W f s else 0) ≤
      ((q:ℝ)-1)*((-1/((q:ℝ)-1))^s.card * W f s) +
        (if s.card = 1 then W f s else 0) + (1/((q:ℝ)-1))^2 * W f s := by
    have e := mul_le_mul_of_nonneg_right (eigenvalue q s.card hq) (W_nn f s)
    simpa only [card_eq_zero,ite_mul,mul_assoc,add_mul,zero_mul,one_mul] using e
  have t := sum_le_sum (s := univ) (fun s _ => h s)
  simpa only [sum_add_distrib,←Finset.mul_sum,zeroW f hq hit,allW f bit,filter_one,
    sum_ite_eq',mem_univ,if_true,mul_zero,zero_add,W_empty] using t

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def part (f : (I → Fin q) → ℝ) (i : I) (a : Fin q) :=
  av fun y => K a (y i) * f y

def Z (f : (I → Fin q) → ℝ) (x : I → Fin q) := ∑ i, part f i (x i)

lemma part_zero (f : (I → Fin q) → ℝ) (i : I) : av (part f i) = 0 := by
  unfold part
  rw [commute]
  have z (a : Fin q) : av (fun b => K b a) = 0 := by
    simp_rw [flip _ a]
    exact kmean a
  simp only [right,z,zero_mul,zero]

lemma Z_zero (f : (I → Fin q) → ℝ) : av (Z f) = 0 := by
  unfold Z
  rw [distribute]
  simp only [one,part_zero,sum_const_zero]

lemma part_W (f : (I → Fin q) → ℝ) (i : I) :
    av (fun x => f x * part f i (x i)) = W f {i} := by
  apply cong
  intro x
  unfold part
  rw [←scale]
  apply cong
  intro y
  simp only [ker,prod_singleton]
  ring

lemma cov (f : (I → Fin q) → ℝ) :
    av (fun x => f x * Z f x) = singleton f := by
  unfold Z
  simp only [mul_sum,distribute,part_W,singleton]

lemma remainder (f : (I → Fin q) → ℝ) (i : I) (x : I → Fin q) (a : Fin q) :
    Z f (Function.update x i a) - part f i ((Function.update x i a) i) =
    Z f x - part f i (x i) := by
  unfold Z
  rw [← sum_erase_eq_sub (mem_univ i),← sum_erase_eq_sub (mem_univ i)]
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma z_square (f : (I → Fin q) → ℝ) :
    av (fun x => Z f x ^ 2) = singleton f := by
  have aux (i : I) : av (fun x => part f i (x i) * Z f x) = W f {i} := by
    have e := centered i (part f i) (part_zero f i)
      (fun x => Z f x - part f i (x i)) (remainder f i)
    simp only [mul_sub,minus,sub_eq_zero] at e
    rw [e]
    unfold part
    calc
      _ = av (fun z : I → Fin q => av fun x => av fun y =>
            K (z i) (x i) * f x * (K (z i) (y i) * f y)) := by
          apply cong
          intro z
          exact times _ _
      _ = _ := by
        rw [commute]
        apply cong
        intro x
        rw [commute]
        apply cong
        intro y
        simp only [ker,prod_singleton]
        calc
          _ = av (fun z : I → Fin q => f x * f y * (K (x i) (z i) * K (y i) (z i))) := by
            apply cong
            intro z
            rw [flip (z i) (x i),flip (z i) (y i)]
            ring
          _ = _ := by rw [scale,one i (fun z => K (x i) z * K (y i) z),contract]
  have eq (x : I → Fin q) : Z f x ^ 2 = ∑ i, part f i (x i) * Z f x := by
    rw [←sum_mul]
    exact pow_two _
  simp only [eq,distribute,aux,singleton]

lemma cube (f : (I → Fin q) → ℝ) (hi : ∀ i a, part f i a ≤ 3/4) :
    av (fun x => (Z f x)^3) ≤ 3/4 * singleton f := by
  have aux (i : I) : av (fun x => part f i (x i) * (Z f x)^2) ≤
      3/4 * av (fun x => part f i (x i) * Z f x) := by
    let p := part f i
    let r (x : I → Fin q) := Z f x - p (x i)
    have ig : ∀ x a, r (Function.update x i a) = r x := remainder f i
    have pr : av (fun x => p (x i)*r x) = 0 := centered _ _ (part_zero f i) r ig
    have pr2 : av (fun x => p (x i)*r x^2) = 0 :=
      centered _ _ (part_zero f i) _ (fun x a => congrArg (fun v : ℝ => v^2) (ig x a))
    have r0 : av r = 0 := by
      unfold r
      rw [minus,one i p,Z_zero,show av p = 0 from part_zero f i,sub_zero]
    have p2r : av (fun x => p (x i)^2*r x) = 0 := by
      let a := av (fun s => p s^2)
      have e := centered i (fun s => p s^2-a) (by rw [minus,const]; exact sub_self _) r ig
      simp only [sub_mul,minus,scale,r0,mul_zero,sub_zero] at e
      exact e
    have est : av (fun x : I → Fin q => p (x i)^3) ≤
        3/4 * av (fun x : I → Fin q => p (x i)^2) := by
      rw [←scale]
      apply mono
      intro x
      rw [pow_succ', pow_two]
      exact mul_le_mul_of_nonneg_right (hi _ _) (mul_self_nonneg _)
    have e1 (x) : part f i (x i) * Z f x = p (x i)^2 + p (x i) * r x := by
      unfold r p
      ring
    have e2 (x) : part f i (x i) * (Z f x)^2 =
        p (x i)^3 + 2*(p (x i)^2*r x) + p (x i)*r x^2 := by
      unfold r p
      ring
    simpa only [e2,e1,plus,scale,pr,pr2,p2r,mul_zero,add_zero] using est
  have e2 (x : I → Fin q) : Z f x ^ 2 = ∑ i, part f i (x i) * Z f x := by
    rw [←sum_mul]; exact pow_two _
  have e3 (x : I → Fin q) : Z f x ^ 3 = ∑ i, part f i (x i) * (Z f x)^2 := by
    rw [←sum_mul]; exact pow_succ' _ _
  rw [←z_square f]
  have a : av (fun x => Z f x ^ 2) = ∑ i, av (fun x => part f i (x i)*Z f x) := by
    simp only [e2,distribute]
  rw [a]
  simp only [e3,distribute,mul_sum]
  exact sum_le_sum (fun i _ => aux i)

lemma moment (f : (I → Fin q) → ℝ)
    (nonneg : ∀ x, 0 ≤ f x) (bit : ∀ x, f x * f x = f x)
    (hi : ∀ i a, part f i a ≤ 3/4) (lo : ∀ x, -11/10 ≤ Z f x) :
    singleton f ≤ 93/100 * av f := by
  have point (x) :
      0 ≤ (Z f x)^3 + (11/10)*(Z f x)^2 - (26/5)*(f x * Z f x) + (31/10)*f x := by
    have a := mul_nonneg (show 0 ≤ (11/10 : ℝ) + Z f x by linarith only [lo x])
      (sq_nonneg (Z f x - f x))
    have b := mul_nonneg (nonneg x) (sq_nonneg (Z f x - 1))
    nlinarith only [a,b,bit x,congrArg (fun y => Z f x * y) (bit x)]
  have le := nn point
  simp only [plus,minus,scale,z_square,cov] at le
  linarith only [le,cube f hi,nn nonneg]

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

lemma pow_lower (q r : ℕ) (hq : 100 ≤ q) (hr : r ≤ q) :
    (1:ℝ)/4 ≤ (1 - 1/(q:ℝ))^r := by
  have eq : (100:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by linarith
  have h : (3:ℝ)/4 ≤ 1 - 1/(q:ℝ) := by
    field_simp; linarith
  have h' : 1 - 1/(q:ℝ) ≤ 1 := by linarith [one_div_pos.mpr pos]
  have n : 0 ≤ 1 - 1/(q:ℝ) := by linarith
  apply le_trans _ (pow_le_pow_of_le_one n h' hr)
  have k := Real.one_add_inv_pow_le_exp (n := q-1)
  have s : (↑(q-1 : ℕ) : ℝ) = (q:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [s] at k
  have one : (1 - 1/(q:ℝ))*(1 + ((q:ℝ)-1)⁻¹) = 1 := by
    have p : (0:ℝ) < q-1 := by linarith
    field_simp
    <;> ring
  have pp : (1:ℝ) ≤ (1-1/(q:ℝ))^(q-1) * 3 := by
    calc
      _ = ((1 - 1/(q:ℝ))*(1 + ((q:ℝ)-1)⁻¹))^(q-1) := by rw [one,one_pow]
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (k.trans Real.exp_one_lt_three.le) (pow_nonneg n _)
  have e : (1 - 1/(q:ℝ))^q = (1 - 1/(q:ℝ))^(q-1) * (1 - 1/(q:ℝ)) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e]
  nlinarith [pow_nonneg n (q-1)]

lemma part_form (f : (I → Fin q) → ℝ) (i : I) (a : Fin q) :
    part f i a = q * av (fun x => flag (a=x i)*f x) - av f := by
  unfold part
  simp only [K,sub_mul,mul_assoc,one_mul,minus,scale]

lemma avoids (i : I) (a : Fin q) (y : I → Fin q) :
    av (fun x : I → Fin q =>
      flag (a=x i) * ∏ j ∈ univ.erase i, flag (y j ≠ x j)) =
    (1 / (q:ℝ)) * (1-1/(q:ℝ))^(Fintype.card I - 1) := by
  let g (j : I) (u : Fin q) := if j=i then flag (a=u) else flag (y j ≠ u)
  have ev (x : I → Fin q) : flag (a=x i) * ∏ j ∈ univ.erase i, flag (y j ≠ x j) =
      ∏ j, g j (x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [g]
    · exact prod_congr rfl fun j hj => by simp [g,(mem_erase.mp hj).1]
  simp only [ev]
  rw [independent _ g,← mul_prod_erase _ _ (mem_univ i)]
  have hi : av (g i) = 1/(q:ℝ) := by simp [g,atom]
  rw [hi]
  congr 1
  have h (j : I) (ne : j ≠ i) : av (g j) = 1-1/(q:ℝ) := by
    have eq : g j = fun u => 1 - flag (y j=u) := by
      funext u
      by_cases e : y j = u <;> simp [g,ne,flag,e]
    rw [eq,minus,const,atom,Fintype.card_fin]
  have e : (univ.erase i).card = Fintype.card I - 1 := by simp
  rw [←e,←prod_const]
  exact prod_congr rfl fun j hj => h j (mem_erase.mp hj).1

lemma gap (f : (I → Fin q) → ℝ) (hq : 100 ≤ q) (size : Fintype.card I ≤ q+1)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hit : ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x, f x ≠ 0 ∧ x i ≠ a) :
    q * av f ≤ 19/20 := by
  have bit (x) : f x * f x = f x := by rcases hf x with h|h <;> simp [h]
  have pos (x) : 0 ≤ f x := by rcases hf x with h|h <;> simp [h]
  have pp := nn pos
  have big : 100 ≤ (q:ℝ) := by exact_mod_cast hq
  have pq : 0 < (q:ℝ) := by linarith
  have approx : (1/((q:ℝ)-1))^2 ≤ 1/100 := by
    have he : 1/((q:ℝ)-1) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have ge : 0 ≤ 1/((q:ℝ)-1) := by
      have : (0:ℝ) < q-1 := by linarith
      positivity
    nlinarith
  have bound : ((q:ℝ)-1)*(av f)^2 ≤ singleton f + (1/100)*av f :=
    (first_bound f (by omega) bit hit).trans (by gcongr)
  by_cases e : av f = 0
  · norm_num [e]
  have pp' := lt_of_le_of_ne pp (Ne.symm e)
  have crude : singleton f ≤ av f := by
    have h := nn (fun x => sq_nonneg (Z f x - f x))
    have ee (x) : (Z f x - f x)^2 = (Z f x)^2 - 2*(f x * Z f x) + f x := by
      nlinarith only [bit x]
    simp only [ee,plus,minus,scale,z_square,cov] at h
    linarith
  have c1 : ((q:ℝ)-1)*av f ≤ 101/100 := by
    apply le_of_mul_le_mul_right _ pp'
    nlinarith only [bound,crude]
  have c2 : av f ≤ 1/50 := by nlinarith
  have lo (x) : -11/10 ≤ Z f x := by
    have h : ∑ _i : I, -av f ≤ Z f x := by
      apply sum_le_sum
      intro i _
      rw [part_form]
      have r := nn (fun y => mul_nonneg (flag_nonneg (x i=y i)) (pos y))
      linarith only [mul_nonneg pq.le r]
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    have r : (Fintype.card I : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast size
    nlinarith
  have hi (i a) : part f i a ≤ 3/4 := by
    obtain ⟨y,hy,ne⟩ := weak i a
    have pointwise (x : I → Fin q) :
        flag (a=x i)*f x ≤ flag (a=x i) - flag (a=x i) *
          ∏ j ∈ univ.erase i, flag (y j ≠ x j) := by
      by_cases hx : a = x i
      · rw [show flag (a=x i) = 1 by simp [flag,hx],one_mul,one_mul]
        by_cases fx : f x = 0
        · have p : ∏ j ∈ univ.erase i, flag (y j ≠ x j) ≤ 1 :=
            prod_le_one (fun _ _ => flag_nonneg _) (fun j _ => by unfold flag; split <;> simp)
          linarith
        obtain ⟨j,hj⟩ := hit y x hy fx
        have ji : j ≠ i := by rintro rfl; exact ne (hj.trans hx.symm)
        rw [prod_eq_zero (mem_erase.mpr ⟨ji,mem_univ j⟩) (by simp [flag,hj])]
        rcases hf x with r|r <;> simp [r]
      simp [flag,hx]
    have r := mono pointwise
    rw [minus,one i (fun z => flag (a=z)),atom,Fintype.card_fin,avoids] at r
    have t := pow_lower q (Fintype.card I-1) hq (by omega)
    rw [part_form]
    have eq : (q:ℝ)*(1/(q:ℝ)) = 1 := by field_simp
    have z := mul_le_mul_of_nonneg_left r pq.le
    rw [mul_sub,←mul_assoc,eq,one_mul] at z
    linarith
  have moment' := moment f pos bit hi lo
  have res : ((q:ℝ)-1)*av f ≤ 94/100 := by
    apply le_of_mul_le_mul_right _ pp'
    nlinarith only [bound,moment']
  have c3 : av f ≤ 1/100 := by nlinarith
  linarith

end
end MmsLarge

theorem mms_intersecting_word_gap (q r : ℕ) (hq : 100 ≤ q) (hr : r ≤ q+1)
    (F : Finset (Fin r → Fin q))
    (hit : ∀ x ∈ F, ∀ y ∈ F, ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x ∈ F, x i ≠ a) :
    20*q*F.card ≤ 19*q^r := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  let f (x : Fin r → Fin q) := MmsLarge.flag (x ∈ F)
  have w (i a) : ∃ x, f x ≠ 0 ∧ x i ≠ a := by
    obtain ⟨x,h,e⟩ := weak i a
    exact ⟨x,by simp [f,MmsLarge.flag,h],e⟩
  have b := MmsLarge.gap f hq (by simpa using hr) (fun _ => MmsLarge.flag_bit _)
    (fun x y hx hy => hit x (MmsLarge.flag_ne hx) y (MmsLarge.flag_ne hy)) w
  have e : MmsLarge.av f = (F.card:ℝ)/(q:ℝ)^r := by
    simp only [MmsLarge.av,f,MmsLarge.flag_eq,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow]
  rw [e] at b
  have : (0:ℝ) < q := by positivity
  field_simp at b
  exact_mod_cast (show (20:ℝ)*q*F.card ≤ 19*(q:ℝ)^r by linarith)
