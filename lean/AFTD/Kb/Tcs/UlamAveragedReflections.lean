import AFTD.Prelude

/-!
# ulam_averaged_reflections

Topic: combinatorics   Node: f3f74979e952

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Choose D positive independent uniform reflection sums on a nonempty cyclic grid and keep the same list for the entire string. Given the list, average a mean-zero function of the string reflected independently at each coordinate using a uniform index in the list. Averaged over lists, its squared norm is at most 1/D of the original squared norm, in every dimension. The displayed sums clear the normalizing factors.
-/

open Finset

theorem ulam_reflection_variance {N D : ℕ} [NeZero N] [NeZero D] (f : ZMod N → ℝ)
    (hf : ∑ x, f x = 0) :
    (∑ s : Fin D → ZMod N, ∑ x : ZMod N, (∑ a : Fin D, f (s a - x)) ^ 2) =
      (N:ℝ)^D * D * ∑ x, f x ^ 2 := by
  have cross (x : ZMod N) (a b : Fin D) (hab : a ≠ b) :
      (∑ s : Fin D → ZMod N, f (s a - x) * f (s b - x)) = 0 := by
    let g := fun s : Fin D → ZMod N => f (s a - x) * f (s b - x)
    let h := fun (y : ZMod N) (i : Fin D) => if i = a then y else 0
    have shift (y : ZMod N) : (∑ s : Fin D → ZMod N, g (s + h y)) = ∑ s, g s :=
      Equiv.sum_comp (Equiv.addRight (h y)) g
    have zero (s : Fin D → ZMod N) : (∑ y, g (s + h y)) = 0 := by
      have tr : (∑ y : ZMod N, f (s a + y - x)) = 0 := by
        refine Eq.trans ?_ hf
        refine Fintype.sum_equiv (Equiv.addLeft (s a - x)) _ _ ?_
        intro y
        change f (s a + y - x) = f (s a - x + y)
        congr 1
        abel
      simp only [g, h, Pi.add_apply, if_pos rfl, if_neg hab.symm, ite_true, add_zero,
        ← sum_mul, tr, zero_mul]
    have nz : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have total : (N : ℝ) * (∑ s, g s) = 0 := by
      calc
        _ = ∑ _y : ZMod N, ∑ s, g s := by
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        _ = ∑ y : ZMod N, ∑ s : Fin D → ZMod N, g (s + h y) :=
          sum_congr rfl fun y _ => (shift y).symm
        _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun s _ => zero s
    exact (mul_eq_zero.mp total).resolve_left nz
  have expand (x : ZMod N) (s : Fin D → ZMod N) :
      (∑ a : Fin D, f (s a - x)) ^ 2 =
        ∑ a : Fin D, ∑ b : Fin D, f (s a - x) * f (s b - x) := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun a _ => mul_sum _ _ _
  have terms (x : ZMod N) :
      (∑ s : Fin D → ZMod N, (∑ a : Fin D, f (s a - x)) ^ 2) =
        ∑ a : Fin D, ∑ s : Fin D → ZMod N, f (s a - x) ^ 2 := by
    simp_rw [expand]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_eq_single a]
    · simp only [sq]
    · intro b _ hba
      exact cross x a b hba.symm
    · exact fun ha => (ha (mem_univ a)).elim
  have diag (a : Fin D) :
      (∑ x : ZMod N, ∑ s : Fin D → ZMod N, f (s a - x) ^ 2) =
        (N:ℝ)^D * ∑ x, f x ^ 2 := by
    have reflection (s : Fin D → ZMod N) :
        (∑ x : ZMod N, f (s a - x) ^ 2) = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.subLeft (s a)) (fun x => f x ^ 2)
    rw [sum_comm]
    simp only [reflection, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  rw [sum_comm]
  simp_rw [terms]
  rw [sum_comm]
  simp only [diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

namespace UReflect
open Finset
variable {n N D : ℕ} [NeZero N] [NeZero D]

abbrev Vec (n N : ℕ) := Fin n → ZMod N
def flip (s : Fin D → ZMod N) (c : Fin n → Fin D) (x : Vec n N) : Vec n N :=
  fun i => s (c i) - x i

noncomputable def act (s : Fin D → ZMod N) (f : Vec n N → ℝ) (x : Vec n N) :=
  ∑ c : Fin n → Fin D, f (flip s c x)

lemma contract (s : Fin D → ZMod N) (f : Vec n N → ℝ) :
    (∑ x, (act s f x)^2) ≤ ((D:ℝ)^n)^2 * ∑ x, (f x)^2 := by
  have perm (c : Fin n → Fin D) :
      (∑ x, f (flip s c x)^2) = ∑ x, (f x)^2 := by
    exact Equiv.sum_comp (Equiv.subLeft (fun i => s (c i))) (fun x => f x ^ 2)
  calc
    _ ≤ ∑ x, ((D:ℝ)^n * ∑ c : Fin n → Fin D, f (flip s c x)^2) := by
      refine sum_le_sum fun x _ => ?_
      simpa only [act,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
        sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun c : Fin n → Fin D => f (flip s c x))
    _ = _ := by
      rw [←mul_sum,sum_comm]
      simp only [perm,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow]
      ring

lemma split (s : Fin D → ZMod N) (f : Vec (n+1) N → ℝ) (a : ZMod N) (x : Vec n N)
    (μ : Vec n N → ℝ) (g : ZMod N → Vec n N → ℝ)
    (e : ∀ b y, f (Fin.cons b y) = μ y + g b y) :
    act s f (Fin.cons a x) = D * act s μ x +
      act s (fun y => ∑ i : Fin D, g (s i-a) y) x := by
  have step (i : Fin D) (c : Fin n → Fin D) :
      flip s (Fin.cons i c) (Fin.cons a x) = Fin.cons (s i-a) (flip s c x) := by
    funext j
    cases j using Fin.cases <;> simp [flip]
  unfold act
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin D)),
    Fintype.sum_prod_type,sum_comm]
  change (∑ c : Fin n → Fin D, ∑ i, f (flip s (Fin.cons i c) (Fin.cons a x))) = _
  simp only [step,e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]

lemma variance {α : Type} [Fintype α] (a : ℝ) (f : α → ℝ) (h : ∑ x, f x = 0) :
    (∑ x, (a + f x)^2) = (Fintype.card α:ℝ)*a^2 + ∑ x, (f x)^2 := by
  simp only [add_sq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,h,mul_zero,add_zero]

lemma one_step (s : Fin D → ZMod N) (f : Vec (n+1) N → ℝ) (μ : Vec n N → ℝ)
    (g : ZMod N → Vec n N → ℝ) (zero : ∀ y, ∑ b, g b y = 0)
    (e : ∀ b y, f (Fin.cons b y) = μ y + g b y) :
    (∑ x, (act s f x)^2) ≤ (N:ℝ) * D^2 * (∑ x, (act s μ x)^2) +
      ((D:ℝ)^n)^2 * ∑ y, ∑ a, (∑ i, g (s i-a) y)^2 := by
  let H (a : ZMod N) (y : Vec n N) := ∑ i, g (s i-a) y
  have hz (y) : ∑ a, H a y = 0 := by
    unfold H
    rw [sum_comm]
    exact sum_eq_zero fun i _ =>
      (Equiv.sum_comp (Equiv.subLeft (s i)) (fun b => g b y)).trans (zero y)
  have az (x) : ∑ a, act s (H a) x = 0 := by
    unfold act
    rw [sum_comm]
    exact sum_eq_zero fun c _ => hz _
  have parts (x : Vec n N) :
      (∑ a, act s f (Fin.cons a x)^2) =
        (N:ℝ)*D^2*(act s μ x)^2 + ∑ a, (act s (H a) x)^2 := by
    simp_rw [split s f _ _ μ g e]
    rw [variance _ (fun a => act s (H a) x) (az x),ZMod.card,mul_pow,mul_assoc]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
    Fintype.sum_prod_type,sum_comm]
  change (∑ x : Vec n N, ∑ a, act s f (Fin.cons a x)^2) ≤ _
  simp_rw [parts]
  rw [sum_add_distrib,←mul_sum]
  refine add_le_add le_rfl ?_
  rw [sum_comm,sum_comm (f:=fun y a => (∑ i, g (s i-a) y)^2),mul_sum]
  exact sum_le_sum fun a _ => contract s (H a)

end UReflect
open Finset UReflect

theorem ulam_averaged_reflections {N D n : ℕ} [NeZero N] [NeZero D]
    (f : (Fin n → ZMod N) → ℝ) (hf : ∑ x, f x = 0) :
    (D:ℝ) * (∑ s : Fin D → ZMod N, ∑ x : Fin n → ZMod N,
      (∑ c : Fin n → Fin D, f (fun i => s (c i) - x i))^2) ≤
        ((D:ℝ)^n)^2 * (N:ℝ)^D * ∑ x, f x ^2 := by
  change (D:ℝ) * (∑ s : Fin D → ZMod N, ∑ x, act s f x ^2) ≤ _
  induction n with
  | zero =>
    have h : ∀ x, f x = 0 := by
      intro x
      rw [Fintype.sum_unique] at hf
      have aux (x y) : f x = f y := congrArg f (Subsingleton.elim _ _)
      exact (aux x _).trans hf
    simp [act,h]
  | succ n ih =>
    let μ (y : Vec n N) := (∑ b, f (Fin.cons b y)) / (N:ℝ)
    let g (b : ZMod N) (y : Vec n N) := f (Fin.cons b y) - μ y
    have e (b y) : f (Fin.cons b y) = μ y + g b y := by unfold g; ring
    have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    have zero (y) : ∑ b, g b y = 0 := by
      simp only [g,μ,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      field_simp
      <;> ring
    have muzero : ∑ y, μ y = 0 := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
        Fintype.sum_prod_type,sum_comm] at hf
      unfold μ
      rw [← sum_div]
      exact congrArg (· / (N:ℝ)) hf |>.trans (zero_div _)
    have norm : (∑ x, (f x)^2) =
        (N:ℝ) * (∑ y, (μ y)^2) + ∑ y, ∑ b, (g b y)^2 := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
        Fintype.sum_prod_type,sum_comm,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      change (∑ b, f (Fin.cons b y)^2) = _
      simp_rw [e]
      simpa only [ZMod.card] using variance (μ y) (fun b => g b y) (zero y)
    have tail : (∑ s : Fin D → ZMod N, ∑ y, ∑ a, (∑ i, g (s i-a) y)^2) =
        (N:ℝ)^D * D * ∑ y, ∑ b, g b y ^2 := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun y _ => ulam_reflection_variance (fun b => g b y) (zero y)
    have step := sum_le_sum (s:=univ) (fun s _ => one_step (D:=D) s f μ g zero e)
    rw [sum_add_distrib,←mul_sum,←mul_sum,tail] at step
    refine (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) D)).trans ?_
    rw [norm,pow_succ (D:ℝ) n]
    have b := mul_le_mul_of_nonneg_left (ih μ muzero)
      (by positivity : 0 ≤ (N:ℝ)*D^2)
    linarith only [b]
