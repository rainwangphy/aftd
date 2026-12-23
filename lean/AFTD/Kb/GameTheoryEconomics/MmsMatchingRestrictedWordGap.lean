import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.Matching

/-!
# mms_matching_restricted_word_gap

Topic: fair_division   Node: c38c83a0f519

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, proposed extension of mms_intersecting_word_gap to matchings of forbidden pairs. Compare arXiv:1904.02595 on stability in unrestricted direct products.

Let q be at least 100000 and r at most q+1. V consists of length-r words on q symbols that avoid a matching of forbidden pairs of coordinate-symbol labels, represented in both orders, each pair using two different coordinates. Let F be a subfamily of V such that every pair in F agrees somewhere and for each coordinate and symbol a member differs from it there. Then 100 times q times the size of F is at most 99 times the size of V.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace MmsLarge
noncomputable section
open Finset
open Classical

structure Matching (I : Type) (q : ℕ) where
  rel : I → Fin q → I → Fin q → Prop
  ne : ∀ i a j b, rel i a j b → i ≠ j
  rev : ∀ i a j b, rel i a j b → rel j b i a
  uniq : ∀ i a j b k c, rel i a j b → rel i a k c → j = k ∧ b = c

namespace Matching

variable {I : Type} {q : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Matching I q)

def free (x : I → Fin q) := ∀ i j, ¬ M.rel i (x i) j (x j)
def clear (i : I) (x : I → Fin q) :=
  ∀ j k, j ≠ i → k ≠ i → ¬ M.rel j (x j) k (x k)
def incident (i : I) (x : I → Fin q) := ∃ j, M.rel i (x i) j (x j)
def G (x : I → Fin q) := flag (M.free x)
def A (i : I) (x : I → Fin q) := flag (M.clear i x)
def H (i : I) (x : I → Fin q) := flag (M.incident i x)
def P (i : I) (x : I → Fin q) :=
  av (fun a => M.H i (Function.update x i a))

lemma ignores (i : I) (x : I → Fin q) (a : Fin q) :
    M.A i (Function.update x i a) = M.A i x := by
  apply congrArg flag
  apply propext
  constructor
  · intro h j k hj hk
    simpa only [Function.update_of_ne hj,Function.update_of_ne hk] using h j k hj hk
  intro h j k hj hk
  simpa only [Function.update_of_ne hj,Function.update_of_ne hk] using h j k hj hk

lemma remove (i : I) (x : I → Fin q) :
    0 ≤ M.A i x - M.G x ∧ M.A i x - M.G x ≤ M.H i x := by
  have h := flag_nonneg (M.incident i x)
  by_cases e : M.free x
  · have r : M.clear i x := fun j k _ _ => e j k
    simpa [A,G,H,e,r,flag] using h
  by_cases c : M.clear i x
  · have b : M.incident i x := by
      unfold free at e
      push Not at e
      obtain ⟨j,k,r⟩ := e
      by_cases a : j=i
      · subst j; exact ⟨k,r⟩
      by_cases v : k=i
      · subst k; exact ⟨j,M.rev _ _ _ _ r⟩
      exact (c _ _ a v r).elim
    simp [G,H,A,flag,e,c,b]
  simpa [A,G,H,flag,c,e] using h

lemma invalid (x : I → Fin q) : 2*(1 - M.G x) ≤ ∑ i, M.H i x := by
  by_cases e : M.free x
  · rw [show M.G x = 1 from if_pos e,sub_self,mul_zero]
    exact sum_nonneg (fun _ _ => flag_nonneg _)
  rw [show M.G x = 0 from if_neg e,sub_zero,mul_one]
  unfold free at e
  push Not at e
  obtain ⟨i,j,h⟩ := e
  have ne := M.ne _ _ _ _ h
  have r := sum_le_sum_of_subset_of_nonneg (f := fun k => M.H k x)
    (subset_univ ({i,j} : Finset I)) (fun _ _ _ => flag_nonneg _)
  rw [sum_insert (by simpa using ne),sum_singleton,
    show M.H i x = 1 from if_pos ⟨j,h⟩,show M.H j x = 1 from if_pos ⟨i,M.rev _ _ _ _ h⟩,
    one_add_one_eq_two] at r
  exact r

lemma hit_given (i : I) (a : Fin q) :
    av (fun x : I → Fin q => M.H i (Function.update x i a)) ≤ 1/(q:ℝ) := by
  by_cases ex : ∃ j b, M.rel i a j b
  · obtain ⟨j,b,hit⟩ := ex
    have le (x : I → Fin q) :
        M.H i (Function.update x i a) ≤ flag (b=x j) := by
      by_cases bad : M.incident i (Function.update x i a)
      · obtain ⟨k,hk⟩ := bad
        rw [Function.update_self] at hk
        obtain ⟨jk,eq⟩ := M.uniq _ _ _ _ _ _ hit hk
        subst k
        rw [Function.update_of_ne (M.ne _ _ _ _ hit).symm] at eq
        rw [show flag (b=x j) = 1 from if_pos eq]
        rcases flag_bit (M.incident i (Function.update x i a)) with e|e <;> simp [H,e]
      rw [show M.H i (Function.update x i a) = 0 from if_neg bad]
      exact flag_nonneg _
    apply (mono le).trans
    rw [one j (fun t => flag (b=t)),atom,Fintype.card_fin]
  have z (x : I → Fin q) : M.H i (Function.update x i a) = 0 := by
    refine if_neg ?_
    rintro ⟨k,hk⟩
    rw [Function.update_self] at hk
    exact ex ⟨_,_,hk⟩
  simp only [z,zero]
  positivity

lemma hit_weight (i : I) (g : Fin q → ℝ) (ng : ∀ a, 0 ≤ g a) :
    av (fun x : I → Fin q => M.H i x * g (x i)) ≤ 1/(q:ℝ) * av g := by
  rw [refresh i,commute,←scale]
  apply mono
  intro a
  simp only [Function.update_self,right]
  exact mul_le_mul_of_nonneg_right (M.hit_given i a) (ng a)

lemma hit_all (i : I) : av (M.H i) ≤ 1/(q:ℝ) := by
  simpa only [mul_one,const] using M.hit_weight i (fun _ => 1) (fun _ => le_rfl.trans zero_le_one)

lemma alpha (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1) :
    499/1000 ≤ av M.G ∧ av M.G ≤ 1 := by
  have e := mono M.invalid
  rw [distribute,scale,minus,const] at e
  have r := e.trans (sum_le_sum fun i _ => M.hit_all i)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  have big : (100000:ℝ) ≤ q := by exact_mod_cast hq
  have b : (Fintype.card I:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hr
  have h : (Fintype.card I:ℝ)*(1/(q:ℝ)) ≤ 1001/1000 := by
    have pos : (0:ℝ) < q := by positivity
    field_simp
    <;> linarith
  refine ⟨by linarith only [r,h],?_⟩
  have one (x : I → Fin q) : M.G x ≤ 1 := by
    unfold G; rcases flag_bit (M.free x) with a|a <;> simp [a]
  simpa only [const] using mono one

lemma sends (x : I → Fin q) (i : I) (a : Fin q) :
    M.H i (Function.update x i a) ≤ ∑ j, flag (M.rel j (x j) i a) := by
  by_cases r : M.incident i (Function.update x i a)
  · rw [show M.H i (Function.update x i a) = 1 from if_pos r]
    obtain ⟨j,hj⟩ := r
    rw [Function.update_self] at hj
    rw [Function.update_of_ne (M.ne _ _ _ _ hj).symm] at hj
    have b := single_le_sum (s := univ) (f := fun j => flag (M.rel j (x j) i a))
      (fun _ _ => flag_nonneg _) (mem_univ j)
    rwa [show flag (M.rel j (x j) i a) = 1 from if_pos (M.rev _ _ _ _ hj)] at b
  rw [show M.H i (Function.update x i a) = 0 from if_neg r]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma unique (j : I) (b : Fin q) :
    ∑ i, ∑ a, flag (M.rel j b i a) ≤ 1 := by
  by_cases e : ∃ k c, M.rel j b k c
  · obtain ⟨k,c,h⟩ := e
    have eq (i a) : M.rel j b i a ↔ i=k ∧ a=c := by
      refine ⟨fun t => M.uniq _ _ _ _ _ _ t h,?_⟩
      rintro ⟨rfl,rfl⟩; exact h
    have ef (i a) : flag (M.rel j b i a) = if i=k then (if a=c then 1 else 0) else 0 := by
      by_cases r : i = k <;> by_cases s : a = c <;> simp [flag,eq,r,s]
    have z (i) : ∑ a, flag (M.rel j b i a) = if i=k then 1 else 0 := by
      by_cases t : i=k <;> simp [ef,t]
    simp [z]
  push Not at e
  simp [flag,e]

lemma rate (x : I → Fin q) : ∑ i, M.P i x ≤ (Fintype.card I:ℝ)/(q:ℝ) := by
  have s := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun a _ => M.sends x i a
  have t : ∑ i, ∑ a, ∑ j, flag (M.rel j (x j) i a) ≤ (Fintype.card I:ℝ) := by
    have e (i) : ∑ a, ∑ j, flag (M.rel j (x j) i a) = ∑ j, ∑ a, flag (M.rel j (x j) i a) :=
      sum_comm
    simp only [e]
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) fun j _ => M.unique j (x j)
  simp only [P,av,←sum_div,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (s.trans t) (by positivity)

lemma refresh_H (i : I) (g : (I → Fin q) → ℝ)
    (ig : ∀ x a, g (Function.update x i a) = g x) :
    av (fun x => M.H i x * g x) = av (fun x => M.P i x * g x) := by
  rw [refresh i]
  simp only [ig,right,P]

lemma clear_weight (i : I) (g : Fin q → ℝ) :
    av (fun x : I → Fin q => M.A i x * g (x i)) = av (M.A i) * av g := by
  rw [refresh i]
  simp only [ignores,Function.update_self,scale,right]

lemma clear_le (i : I) : av (M.A i) ≤ av M.G + 1/(q:ℝ) := by
  have le := mono (fun x => (M.remove i x).2)
  rw [minus] at le
  linarith only [le,M.hit_all i]

end Matching
end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical
namespace Matching

variable {I : Type} {q : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Matching I q)

def Q (i : I) (a : Fin q) (y x : I → Fin q) :=
  flag (a = x i ∧ ∀ k, k ≠ i → y k ≠ x k)

lemma q_size (i : I) (a : Fin q) (y : I → Fin q) :
    av (Q i a y) = (1 / (q:ℝ)) * (1-1/(q:ℝ))^(Fintype.card I - 1) := by
  rw [←avoids i a y]
  apply cong
  intro x
  by_cases r : ∀ k, k ≠ i → y k ≠ x k
  · rw [prod_eq_one (s := univ.erase i) (f := fun k => flag (y k ≠ x k))
      (fun k hk => if_pos (r k (mem_erase.mp hk).1))]
    simp only [Q,and_iff_left r,mul_one]
  have z : Q i a y x = 0 := if_neg (fun h => r h.2)
  push Not at r
  obtain ⟨j,ne,eq⟩ := r
  rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ j⟩) (by simp [flag,eq]),mul_zero,z]

lemma q_hit (hq : 100000 ≤ q) (i : I) (a : Fin q) (y : I → Fin q)
    (j : I) (ne : j ≠ i) :
    av (fun x => M.H j x * Q i a y x) ≤ 101/100 *
      av (fun x => M.P j x * Q i a y x) := by
  rw [refresh j,refresh j (fun x => M.P j x * Q i a y x),←scale]
  apply mono
  intro x
  have ig (b : Fin q) : M.P j (Function.update x j b) = M.P j x := by
    simp [P]
  have h (b : Fin q) :
      Q i a y (Function.update x j b) =
      if a=x i ∧ ∀ k, k ≠ i → k ≠ j → y k ≠ x k then flag (y j ≠ b) else 0 := by
    let R := a=x i ∧ ∀ k, k ≠ i → k ≠ j → y k ≠ x k
    have e : (a = (Function.update x j b) i ∧
        ∀ k, k ≠ i → y k ≠ (Function.update x j b) k) ↔ R ∧ y j ≠ b := by
      rw [Function.update_of_ne ne.symm]
      constructor
      · rintro ⟨s,t⟩
        exact ⟨⟨s,fun k u v => by simpa only [Function.update_of_ne v] using t k u⟩,
          by simpa using t j ne⟩
      rintro ⟨⟨s,t⟩,d⟩
      refine ⟨s,fun k hk => ?_⟩
      by_cases v : k=j
      · subst k; simpa
      simpa only [Function.update_of_ne v] using t k hk v
    change _ = if R then _ else _
    by_cases r : R <;> simp only [Q,e,r,true_and,false_and,if_true,if_false] <;> simp [flag]
  simp only [h,ig]
  split
  case isFalse => simp [zero]
  have u := mono (fun b : Fin q => show M.H j (Function.update x j b) * flag (y j ≠ b) ≤
      M.H j (Function.update x j b) by
    by_cases e : y j = b
    · rw [show flag (y j ≠ b) = 0 by simp [flag,e],mul_zero]; exact flag_nonneg _
    rw [show flag (y j ≠ b) = 1 from if_pos e,mul_one])
  refine u.trans ?_
  have e (b : Fin q) : flag (y j ≠ b) = 1-flag (y j=b) := by
    by_cases r : y j=b <;> simp [flag,r]
  simp only [scale,e,minus,const,atom,Fintype.card_fin]
  have b : 1/(q:ℝ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have p : 0 ≤ M.P j x := nn fun _ => flag_nonneg _
  change M.P j x ≤ _
  nlinarith only [p,mul_le_mul_of_nonneg_left b p]

lemma Qmass (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1)
    (i : I) (a : Fin q) (y : I → Fin q) :
    12/100 ≤ q * av (fun x => M.G x * Q i a y x) := by
  let T := Q i a y
  have pos (x) : 0 ≤ T x := flag_nonneg _
  have ex : av (fun x => M.H i x * T x) ≤ (1/(q:ℝ)) * (1/(q:ℝ)) := by
    have t := M.hit_weight i (fun b => flag (a=b)) (fun _ => flag_nonneg _)
    rw [atom,Fintype.card_fin] at t
    refine le_trans (mono ?_) t
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (flag_nonneg _)
    by_cases e : a = x i
    · rw [show flag (a=x i) = 1 from if_pos e]
      unfold T Q flag; split <;> norm_num
    simp [T,Q,flag,e]
  have rate' : (Fintype.card I:ℝ)/(q:ℝ) ≤ 101/100 := by
    have a : (Fintype.card I:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hr
    have b : (100000:ℝ) ≤ q := by exact_mod_cast hq
    have z : (0:ℝ) < q := by positivity
    field_simp
    <;> linarith
  have rhs : ∑ j ∈ univ.erase i, av (fun x => M.P j x*T x) ≤ 101/100 * av T := by
    rw [←distribute _ (fun x j => M.P j x*T x),←scale]
    apply mono
    intro x
    rw [←sum_mul]
    have b := sum_le_sum_of_subset_of_nonneg (f := fun j => M.P j x)
      (erase_subset i univ) (fun _ _ _ => nn fun _ => flag_nonneg _)
    exact mul_le_mul_of_nonneg_right (b.trans ((M.rate x).trans rate')) (pos x)
  have e := mono (fun x => mul_le_mul_of_nonneg_right (M.invalid x) (pos x))
  have z (x) : 2*(1 - M.G x)*T x = 2*(T x - M.G x*T x) := by ring
  simp only [z,Finset.sum_mul,distribute,scale,minus] at e
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  have z2 := sum_le_sum (s := univ.erase i) (fun j hj =>
    M.q_hit hq i a y j (mem_erase.mp hj).1)
  rw [←mul_sum] at z2
  have pq : 0 < (q:ℝ) := by positivity
  have z3 : 1/4 ≤ q * av T := by
    unfold T
    rw [q_size,←mul_assoc,mul_one_div_cancel (by positivity : (q:ℝ) ≠ 0),one_mul]
    exact pow_lower _ _ (by omega) (by omega)
  have small : 1/(q:ℝ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have u : 2*(av T - av (fun x => M.G x*T x)) ≤
      1/(q:ℝ) * (1/(q:ℝ)) + 101/100 * (101/100 * av T) :=
    e.trans (add_le_add ex (z2.trans (mul_le_mul_of_nonneg_left rhs (by norm_num))))
  have rule : (q:ℝ)*(1/(q:ℝ)) = 1 := by field_simp
  have v := mul_le_mul_of_nonneg_left u pq.le
  rw [mul_add,←mul_assoc _ (1/(q:ℝ)),rule,one_mul] at v
  change 12/100 ≤ q * av (fun x => M.G x * T x)
  linarith only [v,z3,small]

lemma slice_max (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1)
    (f : (I → Fin q) → ℝ) (bit : ∀ x, f x = 0 ∨ f x = 1)
    (valid : ∀ x, f x ≠ 0 → M.free x)
    (hit : ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x, f x ≠ 0 ∧ x i ≠ a)
    (i : I) (a : Fin q) : part f i a ≤ av M.G - 119/1000 := by
  obtain ⟨y,hy,ne⟩ := weak i a
  have pointwise (x : I → Fin q) :
      flag (a=x i)*f x ≤ M.A i x * flag (a=x i) - M.G x * Q i a y x := by
    have r := (M.remove i x).1
    by_cases fx : f x = 0
    · rw [fx,mul_zero,sub_nonneg]
      apply mul_le_mul (show M.G x ≤ M.A i x by linarith)
      · by_cases e : a=x i
        · rw [show flag (a=x i) = 1 from if_pos e]; unfold Q flag; split <;> norm_num
        simp [Q,flag,e]
      · exact flag_nonneg _
      exact flag_nonneg _
    have z : Q i a y x = 0 := by
      refine if_neg ?_
      rintro ⟨e,b⟩
      obtain ⟨j,eq⟩ := hit y x hy fx
      exact b _ (fun u => ne (by subst j; exact eq.trans e.symm)) eq
    have v : M.G x = 1 := if_pos (valid x fx)
    have one : f x = 1 := (bit x).resolve_left fx
    rw [one,mul_one,z,mul_zero,sub_zero]
    exact le_mul_of_one_le_left (flag_nonneg _) (by linarith)
  have h := mono pointwise
  rw [minus,M.clear_weight i (fun b => flag (a=b)),atom,Fintype.card_fin] at h
  have p := M.Qmass hq hr i a y
  have pq : 0 < (q:ℝ) := by positivity
  have u := mul_le_mul_of_nonneg_left h pq.le
  rw [mul_sub,mul_left_comm _ (av (M.A i)),mul_one_div_cancel (by positivity : (q:ℝ) ≠ 0),mul_one] at u
  have sm : 1/(q:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have pos := nn (f := f) (fun x => by rcases bit x with e|e <;> simp [e])
  rw [part_form]
  linarith only [u,p,sm,pos,M.clear_le i]

end Matching
end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical
namespace Matching
variable {I : Type} {q : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Matching I q)
variable (f : (I → Fin q) → ℝ)

def U (i : I) (x : I → Fin q) := part f i (x i)
def Rest (i : I) (x : I → Fin q) := Z f x - U f i x
def V (i : I) := av (fun x => (U f i x)^2)

lemma independent_first (i : I) (g : Fin q → ℝ) (h : (I → Fin q) → ℝ)
    (e : ∀ x a, h (Function.update x i a) = h x) :
    av (fun x => g (x i)*h x) = av g * av h := by
  rw [refresh i]
  simp only [Function.update_self,e,right,scale]

lemma part_remainder (i : I) : av (fun x => U f i x * Rest f i x) = 0 :=
  centered i (part f i) (part_zero f i) (Rest f i) (remainder f i)

lemma V_sum : ∑ i, V f i = singleton f := by
  have e (i) : av (fun x => U f i x * Z f x) = V f i := by
    have h (x) : U f i x * Z f x = (U f i x)^2 + U f i x * Rest f i x := by
      unfold Rest; ring
    simp only [h,plus,part_remainder,add_zero,V]
  rw [←z_square]
  have r (x) : Z f x ^ 2 = ∑ i, U f i x * Z f x := by
    rw [←sum_mul]; exact pow_two _
  simp only [r,distribute,e]

lemma V_pos (i : I) : 0 ≤ V f i := nn fun _ => sq_nonneg _
lemma V_at (i : I) : av (fun a => (part f i a)^2) = V f i :=
  (one i (fun a => (part f i a)^2)).symm

lemma rest_variance (i : I) : av (fun x => Rest f i x ^ 2) ≤ singleton f := by
  have e (x) : Z f x ^ 2 = (U f i x)^2 + 2*(U f i x * Rest f i x) + Rest f i x^2 := by
    unfold Rest; ring
  have h := z_square f
  simp only [e,plus,scale,part_remainder,mul_zero,add_zero] at h
  exact h ▸ le_add_of_nonneg_left (V_pos f i)

lemma mixed_fourth (i : I) :
    av (fun x => (U f i x)^2 * (Rest f i x)^2) ≤ V f i * singleton f := by
  have ig (x a) : (Rest f i (Function.update x i a))^2 = (Rest f i x)^2 :=
    congrArg (fun v : ℝ => v^2) (remainder f i x a)
  unfold U
  rw [independent_first i (fun a => part f i a ^ 2) (fun x => Rest f i x ^ 2) ig,V_at]
  exact mul_le_mul_of_nonneg_left (rest_variance _ _) (V_pos _ _)

lemma small_U (i : I) :
    av (fun x => M.H i x * (U f i x)^2) ≤ (1/(q:ℝ))*V f i := by
  rw [← V_at f i]
  exact M.hit_weight i _ (fun _ => sq_nonneg _)

lemma small_R (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1) :
    ∑ i, av (fun x => M.H i x * (Rest f i x)^2) ≤ 201/100*singleton f := by
  have pr (i) : av (fun x => M.P i x) ≤ 1/(q:ℝ) := by
    unfold P
    rw [←refresh]
    exact M.hit_all i
  have d (i) : av (fun x => M.P i x * (U f i x)^2) ≤ 1/(q:ℝ)*V f i := by
    have ig (x a) : M.P i (Function.update x i a) = M.P i x := by simp [P]
    have h := independent_first i (fun a => part f i a ^ 2) (M.P i) ig
    rw [V_at] at h
    simp only [mul_comm _ (M.P i _)] at h
    rw [mul_comm _ (V f i)]
    exact h.le.trans (mul_le_mul_of_nonneg_left (pr i) (V_pos f i))
  have e (i) : av (fun x => M.H i x * (Rest f i x)^2) ≤
      2 * av (fun x => M.P i x * Z f x ^ 2) + 2 * (1/(q:ℝ) * V f i) := by
    rw [M.refresh_H i (fun x => Rest f i x ^ 2) (fun x a =>
      congrArg (fun v : ℝ => v^2) (remainder f i x a))]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (d i) (by norm_num)))
    rw [←scale,←scale,←plus]
    apply mono
    intro x
    have a : 0 ≤ M.P i x := nn fun _ => flag_nonneg _
    unfold Rest
    nlinarith only [mul_nonneg a (sq_nonneg (Z f x + U f i x))]
  have bound := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,V_sum] at bound
  have high : ∑ i, av (fun x => M.P i x * Z f x ^ 2) ≤
      (Fintype.card I:ℝ)/(q:ℝ)*singleton f := by
    rw [←distribute _ (fun x i => M.P i x * Z f x ^ 2),←z_square,←scale]
    apply mono
    intro x
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (M.rate x) (sq_nonneg _)
  have cap : 2*((Fintype.card I:ℝ)/q) + 2*(1/(q:ℝ)) ≤ 201/100 := by
    have a : (Fintype.card I:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hr
    have b : (100000:ℝ) ≤ q := by exact_mod_cast hq
    have z : (0:ℝ) < q := by positivity
    field_simp
    <;> linarith
  have pos : 0 ≤ singleton f := (nn fun x => sq_nonneg (Z f x)).trans (z_square f).le
  linarith only [bound,high,mul_le_mul_of_nonneg_right cap pos]

lemma diag (i : I) :
    av (fun x => M.G x * (U f i x)^2) ≤ (av M.G + 1/(q:ℝ)) * V f i := by
  have le (x) : M.G x * (U f i x)^2 ≤ M.A i x * (U f i x)^2 :=
    mul_le_mul_of_nonneg_right (sub_nonneg.mp (M.remove i x).1) (sq_nonneg _)
  apply (mono le).trans
  unfold U
  rw [M.clear_weight i (fun a => part f i a ^ 2),V_at]
  exact mul_le_mul_of_nonneg_right (M.clear_le i) (V_pos f i)

lemma center_cross (i : I) (k : ℕ) :
    av (fun x => M.G x * (U f i x * Rest f i x ^ k)) =
    av (fun x => (M.G x - M.A i x) * (U f i x * Rest f i x ^ k)) := by
  have e := centered i (part f i) (part_zero f i) (fun x => M.A i x * Rest f i x ^ k)
    (by
      intro x a
      rw [M.ignores,show Rest f i (Function.update x i a) = Rest f i x from remainder f i x a])
  have h : av (fun x => M.A i x * (U f i x * Rest f i x ^ k)) = 0 := by
    simpa only [U,mul_left_comm (M.A i _) (part f i _)] using e
  simp only [sub_mul,minus,h,sub_zero]

lemma second (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1) :
    av (fun x => M.G x * Z f x ^ 2) ≤ (av M.G + 5/1000)*singleton f := by
  have a (i) : av (fun x => M.G x * (U f i x * Z f x)) ≤
      (av M.G + 251*(1/(q:ℝ)))*V f i +
       (1/1000)*av (fun x => M.H i x * (Rest f i x)^2) := by
    have h (x) : M.G x * (U f i x * Z f x) =
        M.G x * (U f i x)^2 + M.G x * (U f i x * Rest f i x ^ 1) := by
      unfold Rest; ring
    simp only [h,plus]
    rw [M.center_cross]
    have p (x) : (M.G x - M.A i x) * (U f i x * Rest f i x ^ 1) ≤
        250*(M.H i x * (U f i x)^2) + (1/1000)*(M.H i x * (Rest f i x)^2) := by
      have e := (M.remove i x).1
      have b := sub_nonneg.mpr (M.remove i x).2
      nlinarith only [mul_nonneg e (sq_nonneg (500*U f i x + Rest f i x)),
        mul_nonneg b (sq_nonneg (U f i x)),mul_nonneg b (sq_nonneg (Rest f i x))]
    have d := mono p
    rw [plus,scale,scale] at d
    linarith only [d,M.diag f i,M.small_U f i]
  have e (x) : M.G x * Z f x ^ 2 = ∑ i, M.G x * (U f i x * Z f x) := by
    rw [←mul_sum,←sum_mul,pow_two]; rfl
  simp only [e,distribute]
  have h := sum_le_sum (s := univ) fun i _ => a i
  rw [sum_add_distrib,←mul_sum,←mul_sum,V_sum] at h
  have eq : 1/(q:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have pos : 0 ≤ singleton f := (nn fun x => sq_nonneg (Z f x)).trans (z_square f).le
  linarith only [h,M.small_R f hq hr,pos,mul_le_mul_of_nonneg_right eq pos]

end Matching
end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical
namespace Matching
variable {I : Type} {q : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Matching I q) (f : (I → Fin q) → ℝ)

lemma middle (i : I) :
    av (fun x => M.G x * (U f i x ^ 2 * Rest f i x)) ≤
      100 * (V f i * singleton f) + (1/400)*V f i := by
  have e (x) : M.G x * (U f i x ^ 2 * Rest f i x) ≤
      100 * (U f i x ^ 2 * Rest f i x ^ 2) + (1/400)*U f i x ^ 2 := by
    have h := mul_self_nonneg (U f i x * Rest f i x)
    rcases flag_bit (M.free x) with a|a
    · rw [show M.G x = 0 from a,zero_mul]
      positivity
    rw [show M.G x = 1 from a,one_mul]
    nlinarith only [sq_nonneg (200 * U f i x * Rest f i x - U f i x)]
  have a := mono e
  rw [plus,scale,scale] at a
  exact a.trans (add_le_add (mul_le_mul_of_nonneg_left (mixed_fourth _ _) (by norm_num)) le_rfl)

lemma last (i : I) :
    av (fun x => M.G x * (U f i x * Rest f i x ^ 2)) ≤
      (1/1000)*av (fun x => M.H i x * Rest f i x ^ 2) + 250 * (V f i * singleton f) := by
  rw [M.center_cross]
  have e (x) : (M.G x - M.A i x) * (U f i x * Rest f i x ^ 2) ≤
      (1/1000)*(M.H i x * Rest f i x ^ 2) + 250 * (U f i x ^ 2 * Rest f i x ^ 2) := by
    have a := (M.remove i x).1
    have b := sub_nonneg.mpr (M.remove i x).2
    have c : M.H i x ≤ 1 := by
      rcases flag_bit (M.incident i x) with z|z <;> simp [H,z]
    have d := sub_nonneg.mpr ((M.remove i x).2.trans c)
    nlinarith only [mul_nonneg a (sq_nonneg (500 * U f i x * Rest f i x + Rest f i x)),
      mul_nonneg b (sq_nonneg (Rest f i x)),mul_nonneg d (sq_nonneg (U f i x * Rest f i x))]
  have a := mono e
  rw [plus,scale,scale] at a
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mixed_fourth _ _) (by norm_num)))

lemma third (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1)
    (hi : ∀ i a, part f i a ≤ av M.G - 119/1000)
    (sm : singleton f ≤ 11/1000000) :
    av (fun x => M.G x * Z f x ^ 3) ≤ 94/100 * (av M.G)^2 * singleton f := by
  obtain ⟨a,b⟩ := M.alpha hq hr
  have eq : 1/(q:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have d (i) : av (fun x => M.G x * U f i x ^ 3) ≤
      (882/1000)*(av M.G)^2 * V f i := by
    have e (x) : M.G x * U f i x ^ 3 ≤ (av M.G - 119/1000)*(M.G x * U f i x ^ 2) := by
      have u := mul_le_mul_of_nonneg_right (hi i (x i))
        (mul_nonneg (show 0 ≤ M.G x from flag_nonneg _) (sq_nonneg (U f i x)))
      change U f i x * _ ≤ _ at u
      linarith only [u]
    have est : (av M.G - 119/1000)*(av M.G+1/(q:ℝ)) ≤ (882/1000)*(av M.G)^2 := by
      have b1 : av M.G - 119/1000 ≤ (881/1000)*av M.G := by linarith
      have b2 : av M.G+1/(q:ℝ) ≤ 1001/1000*av M.G := by linarith
      nlinarith only [mul_le_mul b1 b2 (by linarith [show 0 ≤ 1/(q:ℝ) by positivity] : 0 ≤ av M.G+1/(q:ℝ))
        (by linarith : 0 ≤ (881/1000)*av M.G),sq_nonneg (av M.G)]
    have h := mono e
    rw [scale] at h
    apply (h.trans (mul_le_mul_of_nonneg_left (M.diag _ _) (by linarith))).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right est (V_pos f i)
  have e (i) : av (fun x => M.G x * (U f i x * Z f x ^ 2)) ≤
      882/1000 * (av M.G)^2 * V f i + 450 * (V f i * singleton f) +
      (1/200)*V f i + (1/1000)*av (fun x => M.H i x * Rest f i x ^ 2) := by
    have r (x) : M.G x * (U f i x * Z f x ^ 2) =
        M.G x * U f i x ^ 3 + 2*(M.G x*(U f i x ^ 2*Rest f i x)) +
          M.G x * (U f i x * Rest f i x ^ 2) := by unfold Rest; ring
    simp only [r,plus,scale]
    linarith only [d i,M.middle f i,M.last f i]
  have t (x) : M.G x * Z f x ^ 3 = ∑ i, M.G x * (U f i x * Z f x ^ 2) := by
    rw [←mul_sum,←sum_mul,pow_succ' _ 2]; rfl
  simp only [t,distribute]
  have h := sum_le_sum (s := univ) fun i _ => e i
  simp only [sum_add_distrib,←mul_sum,←sum_mul,V_sum] at h
  have pos : 0 ≤ singleton f := (nn fun x => sq_nonneg (Z f x)).trans (z_square f).le
  have aa : 24/100 ≤ (av M.G)^2 := by nlinarith
  linarith only [h,M.small_R f hq hr,pos,mul_le_mul_of_nonneg_right sm pos,
    mul_le_mul_of_nonneg_right aa pos]

lemma relative (hq : 100000 ≤ q) (hr : Fintype.card I ≤ q+1)
    (bit : ∀ x, f x = 0 ∨ f x = 1)
    (valid : ∀ x, f x ≠ 0 → M.free x)
    (hit : ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x, f x ≠ 0 ∧ x i ≠ a) :
    q * av f ≤ 99/100 * av M.G := by
  have sq (x) : f x * f x = f x := by rcases bit x with a|a <;> simp [a]
  have pos (x) : 0 ≤ f x := by rcases bit x with a|a <;> simp [a]
  have μ := nn pos
  have qs : (100000:ℝ) ≤ q := by exact_mod_cast hq
  have pq : 0 < (q:ℝ) := by positivity
  obtain ⟨a,b⟩ := M.alpha hq hr
  by_contra! low
  have mu : 0 < av f := by
    by_contra! no
    linarith only [low,a,mul_nonpos_of_nonneg_of_nonpos pq.le no]
  have spectral : ((q:ℝ)-1)*(av f)^2 ≤ singleton f + (1/100000)*av f := by
    have r : (1/((q:ℝ)-1))^2 ≤ 1/100000 := by
      have p : 0 ≤ 1/((q:ℝ)-1) := one_div_nonneg.mpr (by linarith)
      have h : 1/((q:ℝ)-1) ≤ 1/1000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith
    exact (first_bound f (by omega) sq hit).trans (by gcongr)
  have lin (x) : 2*(av M.G + 5/1000)*(f x*Z f x) ≤
      M.G x * Z f x ^ 2 + (av M.G + 5/1000)^2 * f x := by
    by_cases e : f x = 0
    · rw [e,zero_mul,mul_zero,mul_zero,add_zero]
      exact mul_nonneg (flag_nonneg _) (sq_nonneg _)
    rw [show f x = 1 from (bit x).resolve_left e,show M.G x = 1 from if_pos (valid x e)]
    nlinarith only [sq_nonneg (Z f x - (av M.G+5/1000))]
  have l := mono lin
  simp only [scale,cov,plus] at l
  have s := M.second f hq hr
  have Vmax : singleton f ≤ (av M.G + 5/1000) * av f := by
    apply le_of_mul_le_mul_left _ (show 0 < av M.G + 5/1000 by linarith)
    linarith only [l,s]
  have upper : ((q:ℝ)-1)*av f ≤ av M.G+501/100000 := by
    apply le_of_mul_le_mul_right _ mu
    linarith only [spectral,Vmax]
  have am : av f ≤ 107/10000000 := by nlinarith
  have Vsmall : singleton f ≤ 11/1000000 := by nlinarith
  have vmin : 989/1000*av M.G*av f ≤ singleton f := by
    linarith only [spectral,mul_le_mul_of_nonneg_right low.le μ,
      mul_le_mul_of_nonneg_right am μ,mul_le_mul_of_nonneg_right a μ,μ]
  have lo (x) : -(11/10)*av M.G ≤ Z f x := by
    have h : ∑ _i : I, -av f ≤ Z f x := by
      apply sum_le_sum
      intro i _
      rw [part_form]
      have r := nn (fun y => mul_nonneg (flag_nonneg (x i=y i)) (pos y))
      linarith only [mul_nonneg pq.le r]
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    have t : (Fintype.card I:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hr
    linarith only [h,upper,am,a,mul_le_mul_of_nonneg_right t μ]
  have third := M.third f hq hr (M.slice_max hq hr f bit valid hit weak) Vsmall
  have base (x) : 0 ≤ M.G x * Z f x ^ 3 + (11/10*av M.G)*(M.G x * Z f x ^ 2) -
      (26/5*(av M.G)^2)*(f x * Z f x) + (31/10*(av M.G)^3)*f x := by
    have r : 0 ≤ Z f x + 11/10*av M.G := by linarith only [lo x]
    by_cases e : f x = 0
    · rw [e,zero_mul,mul_zero,mul_zero,sub_zero,add_zero]
      linarith only [mul_nonneg (mul_nonneg (show 0 ≤ M.G x from flag_nonneg _)
        (sq_nonneg (Z f x))) r]
    rw [show f x = 1 from (bit x).resolve_left e,show M.G x = 1 from if_pos (valid x e)]
    linarith only [mul_nonneg r (sq_nonneg (Z f x-av M.G)),
      mul_nonneg (show 0 ≤ av M.G by linarith) (sq_nonneg (Z f x-av M.G))]
  have l3 := nn base
  simp only [plus,minus,scale,cov] at l3
  have vp : 0 < singleton f := lt_of_lt_of_le (by
    have : 0 < av M.G := by linarith
    positivity) vmin
  have pa : 0 < av M.G := by linarith
  have c : (11/10*av M.G) * ((av M.G + 5/1000)*singleton f) ≤
      1112/1000 * (av M.G)^2 * singleton f := by
    linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg pa.le vp.le),
      mul_pos pa vp]
  linarith only [l3,third,c,mul_le_mul_of_nonneg_left s
    (show 0 ≤ 11/10*av M.G by positivity),
    mul_le_mul_of_nonneg_left vmin (sq_nonneg (av M.G)),mul_pos (pow_pos pa 2) vp]

end Matching
end
end MmsLarge

theorem mms_matching_restricted_word_gap (q r : ℕ) (hq : 100000 ≤ q) (hr : r ≤ q+1)
    (R : Finset ((Fin r × Fin q) × (Fin r × Fin q)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (unique : ∀ l k h, (l,k) ∈ R → (l,h) ∈ R → k = h)
    (V F : Finset (Fin r → Fin q))
    (valid : ∀ x, x ∈ V ↔ ∀ i j, ((i,x i),(j,x j)) ∉ R)
    (sub : F ⊆ V)
    (hit : ∀ x ∈ F, ∀ y ∈ F, ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x ∈ F, x i ≠ a) :
    100*q*F.card ≤ 99*V.card := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  let M : MmsLarge.Matching (Fin r) q := {
    rel := fun i a j b => ((i,a),(j,b)) ∈ R
    ne := fun i a j b h => sep ((i,a),(j,b)) h
    rev := fun i a j b h => sym ((i,a),(j,b)) h
    uniq := fun i a j b k c h t => Prod.mk.inj (unique (i,a) (j,b) (k,c) h t)
  }
  let f (x) := MmsLarge.flag (x ∈ F)
  have w (i a) : ∃ x, f x ≠ 0 ∧ x i ≠ a := by
    obtain ⟨x,h,e⟩ := weak i a
    exact ⟨x,by simp [f,MmsLarge.flag,h],e⟩
  have h := M.relative f hq (by simpa using hr) (fun _ => MmsLarge.flag_bit _)
    (fun x hx => (valid x).mp (sub (MmsLarge.flag_ne hx)))
    (fun x y hx hy => hit x (MmsLarge.flag_ne hx) y (MmsLarge.flag_ne hy)) w
  have g : M.G = fun x => MmsLarge.flag (x ∈ V) := by
    funext x
    exact congrArg MmsLarge.flag (propext (valid x).symm)
  rw [g] at h
  simp only [MmsLarge.av,f,MmsLarge.flag_eq,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow] at h
  have pq : 0 < (q:ℝ) := by positivity
  field_simp at h
  exact_mod_cast (show (100:ℝ)*q*F.card ≤ 99*(V.card:ℝ) by linarith)
