import AFTD.Prelude

/-!
# ulam_average_shift_cut

Topic: combinatorics   Node: 0d9c69daed22

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

For a mean-zero real function on a prime cyclic grid, take two uniform offsets independently. For each pair of offsets choose an arbitrary set A and any B containing A and all its translates by one and by either offset. The expected sum over A minus the expected excess of the size of B over that of A is at most 64 times the sum of squares of the function. The sets may depend on both offsets.
-/

open Finset
noncomputable section

namespace ULongMove
variable {N : ℕ} [NeZero N]

private def mark (A : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ A then 1 else 0

private lemma mass (A : Finset (ZMod N)) : (∑ x, mark A x) = (A.card : ℝ) := by
  simp only [mark, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one]

private lemma slide (z : ZMod N) (f : ZMod N → ℝ) :
    (∑ x, f (x - z)) = ∑ x, f x := by
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
    Equiv.sum_comp (Equiv.addRight (-z)) f

private def gap (A : Finset (ZMod N)) (z : ZMod N) : ℝ :=
  ∑ x, |mark A x - mark A (x - z)|

private lemma step (A B : Finset (ZMod N)) (u : ZMod N)
    (sub : A ⊆ B) (first : ∀ x ∈ A, x+u ∈ B) :
    gap A u ≤ 2*((B.card:ℝ)-A.card) := by
  calc
    _ ≤ ∑ x, ((mark B x - mark A x) + (mark B x - mark A (x-u))) := by
      unfold gap
      refine sum_le_sum fun x _ => ?_
      have aa : mark A x ≤ mark B x := by
        by_cases h : x ∈ A
        · simp [mark, h, sub h]
        · simp only [mark, if_neg h]
          split <;> norm_num
      have ab : mark A (x-u) ≤ mark B x := by
        by_cases h : x-u ∈ A
        · have hb : x ∈ B := by simpa using first (x-u) h
          simp [mark, h, hb]
        · simp only [mark, if_neg h]
          split <;> norm_num
      exact abs_le.mpr ⟨by linarith only [ab], by linarith only [aa]⟩
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, slide u (mark A),
        mass, mass]
      ring

private lemma triangle (A : Finset (ZMod N)) (u v : ZMod N) :
    gap A (u+v) ≤ gap A u + gap A v := by
  calc
    _ ≤ ∑ x, (|mark A x - mark A (x-u)| +
        |mark A (x-u) - mark A (x-u-v)|) := by
      unfold gap
      refine sum_le_sum fun x _ => ?_
      rw [← sub_sub]
      exact abs_sub_le _ _ _
    _ = _ := by
      unfold gap
      rw [sum_add_distrib, slide u (fun y => |mark A y - mark A (y-v)|)]

private lemma steps (A : Finset (ZMod N)) (u : ZMod N) (j : ℕ) :
    gap A ((j : ZMod N)*u) ≤ (j:ℝ) * gap A u := by
  induction j with
  | zero => simp [gap]
  | succ j ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (triangle A _ _).trans (add_le_add ih le_rfl)

private lemma weighted (A : Finset (ZMod N)) (z : ZMod N) (g : ZMod N → ℝ) :
    (∑ x, mark A (x-z) * g x) = ∑ x ∈ A, g (x+z) := by
  calc
    _ = ∑ x, mark A x * g (x+z) := by
      simpa only [sub_add_cancel] using slide z (fun x => mark A x * g (x+z))
    _ = _ := by
      simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter,
        filter_mem_eq_inter, univ_inter]

omit [NeZero N] in
private lemma scalar (A : Finset (ZMod N)) (x y : ZMod N) (w c : ℝ) (cp : 0 < c) :
    (mark A x - mark A y)*w ≤ |mark A x - mark A y| * c + w^2/c := by
  have up : w ≤ c + w^2/c := by
    rw [← sub_le_iff_le_add', le_div_iff₀ cp]
    nlinarith only [sq_nonneg (w-c), sq_nonneg w, sq_nonneg c]
  have low : -w ≤ c + w^2/c := by
    rw [← sub_le_iff_le_add', le_div_iff₀ cp]
    nlinarith only [sq_nonneg (w+c), sq_nonneg w, sq_nonneg c]
  have nn : 0 ≤ w^2/c := div_nonneg (sq_nonneg _) cp.le
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [mark, hx, hy, up, low, nn]

private lemma estimate (A : Finset (ZMod N)) (z : ZMod N) (g : ZMod N → ℝ)
    (c : ℝ) (cp : 0 < c) :
    (∑ x ∈ A, g x) - (∑ x ∈ A, g (x+z)) ≤ gap A z*c + (∑ x,g x ^2)/c := by
  have base : (∑ x, mark A x * g x) = (∑ x ∈ A, g x) := by
    simpa using weighted A 0 g
  rw [← base, ← weighted A z g, ← sum_sub_distrib, gap, sum_mul, sum_div,
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul]
  exact scalar A _ _ _ _ cp

end ULongMove

open ULongMove in
theorem ulam_shift_boundary {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (u v : ZMod N) (sub : A ⊆ B) (first : ∀ x ∈ A, x+u ∈ B)
    (second : ∀ x ∈ A, x+v ∈ B) (r m l : ℕ) (mr : m ≤ r) (lr : l ≤ r)
    (g : ZMod N → ℝ) (c : ℝ) (cp : 0 < c) :
    (∑ x ∈ A, g x) - (∑ x ∈ A, g (x + (m : ZMod N)*u + (l : ZMod N)*v)) ≤
      4*(r:ℝ)*((B.card:ℝ)-A.card)*c + (∑ x,g x ^2)/c := by
  let z := (m : ZMod N)*u + (l : ZMod N)*v
  have bd : gap A z ≤ 4*(r:ℝ)*((B.card:ℝ)-A.card) := by
    have nn : 0 ≤ 2*((B.card:ℝ)-A.card) := by
      have h : (A.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card sub
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)
    have one (w : ZMod N) (j : ℕ) (jr : j ≤ r) (hw : ∀ x ∈ A, x+w ∈ B) :
        gap A ((j:ZMod N)*w) ≤ (r:ℝ)*(2*((B.card:ℝ)-A.card)) := by
      refine (steps A w j).trans ?_
      exact (mul_le_mul_of_nonneg_left (step A B w sub hw) (Nat.cast_nonneg j)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast jr) nn)
    exact ((triangle A _ _).trans (add_le_add (one u m mr first) (one v l lr second))).trans_eq
      (by ring)
  simp only [add_assoc]
  exact (estimate A z g c cp).trans
    (add_le_add (mul_le_mul_of_nonneg_right bd cp.le) le_rfl)

end

namespace UAverage
open Finset
variable {N r : ℕ} [Fact N.Prime]

def offset (s : ZMod N × ZMod N) (p : Fin r × Fin r) : ZMod N :=
  (p.1.val : ZMod N) * s.1 + (p.2.val : ZMod N) * s.2

noncomputable def box (f : ZMod N → ℝ) (r : ℕ) (s : ZMod N × ZMod N) (x : ZMod N) :=
  (∑ p : Fin r × Fin r, f (x + offset s p)) / (r:ℝ)^2

lemma linear_zero (f : ZMod N → ℝ) (hf : ∑ x, f x = 0) (x a b : ZMod N)
    (nz : a ≠ 0 ∨ b ≠ 0) :
    (∑ s : ZMod N × ZMod N, f (x + (a * s.1 + b * s.2))) = 0 := by
  have perm (u v : ZMod N) (h : u ≠ 0) : (∑ z, f (v + u*z)) = 0 :=
    (Equiv.sum_comp ((Equiv.mulLeft₀ u h).trans (Equiv.addLeft v)) f).trans hf
  rw [Fintype.sum_prod_type]
  rcases nz with h|h
  · rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    simp_rw [show ∀ z, x + (a*z + b*y) = x + b*y + a*z from fun z => by abel]
    exact perm a _ h
  · refine sum_eq_zero fun y _ => ?_
    simp_rw [← add_assoc]
    exact perm b _ h

lemma dot (f : ZMod N → ℝ) (s : ZMod N × ZMod N) (p q : Fin r × Fin r) :
    (∑ x, f (x + offset s p) * f (x + offset s q)) =
      ∑ x, f x * f (x + (offset s q - offset s p)) := by
  refine Fintype.sum_equiv (Equiv.addRight (offset s p)) _ _ fun x => ?_
  change _ = f (x + offset s p) * f (x + offset s p + _)
  rw [show x + offset s p + (offset s q - offset s p) = x + offset s q by abel]

lemma orthogonal (f : ZMod N → ℝ) (hf : ∑ x, f x = 0) (rn : r ≤ N)
    (p q : Fin r × Fin r) :
    (∑ s : ZMod N × ZMod N, ∑ x, f (x + offset s p) * f (x + offset s q)) =
      if q = p then (N:ℝ)^2 * ∑ x, f x ^ 2 else 0 := by
  simp_rw [dot]
  split_ifs with eq
  · subst q
    simp [sq, ZMod.card]
  have inj (a b : Fin r) (ab : (a.val : ZMod N) - b.val = 0) : a = b := by
    have e := congrArg ZMod.val (sub_eq_zero.mp ab)
    rw [ZMod.val_natCast_of_lt (a.isLt.trans_le rn),
      ZMod.val_natCast_of_lt (b.isLt.trans_le rn)] at e
    exact Fin.ext e
  have nz : (q.1.val : ZMod N) - p.1.val ≠ 0 ∨ (q.2.val : ZMod N) - p.2.val ≠ 0 := by
    by_contra! bad
    exact eq (Prod.ext (inj _ _ bad.1) (inj _ _ bad.2))
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [← mul_sum]
  have e (s : ZMod N × ZMod N) : offset s q - offset s p =
      ((q.1.val : ZMod N)-p.1.val)*s.1 + ((q.2.val : ZMod N)-p.2.val)*s.2 := by
    unfold offset
    ring
  simp_rw [e]
  rw [linear_zero f hf x _ _ nz,mul_zero]

lemma energy (f : ZMod N → ℝ) (hf : ∑ x, f x = 0) (rp : 0 < r) (rn : r ≤ N) :
    (∑ s : ZMod N × ZMod N, ∑ x, (box f r s x)^2) =
      ((N:ℝ)^2 * ∑ x, f x ^ 2) / (r:ℝ)^2 := by
  have expand (s : ZMod N × ZMod N) (x : ZMod N) :
      (box f r s x)^2 = (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
        f (x + offset s p) * f (x + offset s q)) / ((r:ℝ)^2)^2 := by
    rw [box,div_pow, sq (∑ p : Fin r × Fin r, f (x + offset s p)),sum_mul_sum]
  simp_rw [expand,← sum_div]
  have reorder {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (F : α → β → γ → δ → ℝ) :
      (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
    have h := sum_comm (s:=univ) (t:=univ) (f:=fun (p : α × β) (q : γ × δ) => F p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using h
  rw [reorder]
  simp only [orthogonal f hf rn,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp

lemma double_box (f : ZMod N → ℝ) (rp : 0 < r) (s : ZMod N × ZMod N) (x : ZMod N) :
    4 * box f (r+r) s x = box f r s x + box f r s (x + r*s.1) +
      box f r s (x + r*s.2) + box f r s (x + r*s.1 + r*s.2) := by
  have four : (∑ p : Fin (r+r) × Fin (r+r), f (x + offset s p)) =
      (∑ p : Fin r × Fin r, f (x + offset s p)) +
      (∑ p : Fin r × Fin r, f (x + r*s.1 + offset s p)) +
      ((∑ p : Fin r × Fin r, f (x + r*s.2 + offset s p)) +
        (∑ p : Fin r × Fin r, f (x + r*s.1 + r*s.2 + offset s p))) := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_add,offset,Fin.val_castAdd,Fin.val_natAdd,
      Nat.cast_add,sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (congrArg₂ (· + ·) ?_ ?_)
    all_goals
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg f ?_
      ring
  unfold box
  rw [four,Nat.cast_add,show (r:ℝ)+r = 2*r by ring]
  field_simp
  <;> ring
end UAverage

namespace UAverage
open Finset
variable {N r : ℕ} [Fact N.Prime]

lemma terminal (g : ZMod N → ℝ) (zero : ∑ x, g x = 0)
    (A B : Finset (ZMod N)) (sub : A ⊆ B) (st : ∀ x ∈ A, x+1 ∈ B)
    (big : N < r+r) (c : ℝ) (cp : 0 < c) :
    (∑ x ∈ A, g x) ≤ 4*(r:ℝ)*((B.card:ℝ)-A.card)*c + (∑ x,g x ^2)/c := by
  have nn : (A.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card sub
  have pos : 0 ≤ (∑ x,g x ^2)/c :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) cp.le
  by_cases e : A.card = B.card
  · rw [e,sub_self,mul_zero,zero_mul,zero_add]
    rcases A.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simpa only [h,sum_empty] using pos
    have ab := eq_of_subset_of_card_le sub e.ge
    have all (i : ℕ) : x + (i : ZMod N) ∈ A := by
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [Nat.cast_succ,←add_assoc,ab]
        exact st _ ih
    have full : A = univ := by
      apply eq_univ_of_forall
      intro y
      simpa using all (y-x).val
    rw [full,zero]
    exact pos
  have gap : (1:ℝ) ≤ (B.card:ℝ) - A.card := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast Nat.lt_of_le_of_ne (card_le_card sub) e
  calc
    _ ≤ ∑ x ∈ A, (c + g x ^ 2 / c) := by
      refine sum_le_sum fun x _ => ?_
      rw [← sub_le_iff_le_add', le_div_iff₀ cp]
      nlinarith only [sq_nonneg (g x - c),sq_nonneg (g x),sq_nonneg c]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ cp.le)
        (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ A)
          (fun _ _ _ => sq_nonneg _)) cp.le)
      have an : A.card ≤ N := by simpa [ZMod.card] using card_le_univ A
      exact le_trans (show (A.card:ℝ) ≤ 4*r by exact_mod_cast (by omega : A.card ≤ 4*r))
        (le_mul_of_one_le_right (by positivity) gap)

lemma mean_zero (f : ZMod N → ℝ) (hf : ∑ x, f x = 0) (s : ZMod N × ZMod N) :
    ∑ x, box f r s x = 0 := by
  unfold box
  rw [← sum_div,sum_comm,sum_eq_zero,zero_div]
  exact fun p _ => (Equiv.sum_comp (Equiv.addRight (offset s p)) f).trans hf

lemma grow (f : ZMod N → ℝ) (rp : 0 < r) (s : ZMod N × ZMod N)
    (A B : Finset (ZMod N)) (sub : A ⊆ B) (first : ∀ x ∈ A, x+s.1 ∈ B)
    (second : ∀ x ∈ A, x+s.2 ∈ B) (c : ℝ) (cp : 0 < c) :
    (∑ x ∈ A, box f r s x) ≤ (∑ x ∈ A, box f (r+r) s x) +
      (4*(r:ℝ)*((B.card:ℝ)-A.card)*c + (∑ x,box f r s x ^2)/c) := by
  have h := fun m l (hm : m ≤ r) (hl : l ≤ r) =>
    ulam_shift_boundary A B s.1 s.2 sub first second r m l hm hl (box f r s) c cp
  have dbl := sum_congr (s₁:=A) rfl (fun x _ => double_box f rp s x)
  simp only [← mul_sum,sum_add_distrib] at dbl
  have h1 := h r 0 le_rfl (Nat.zero_le _)
  have h2 := h 0 r (Nat.zero_le _) le_rfl
  have h0 := h 0 0 (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,add_zero] at h1 h2 h0
  linarith only [dbl,h1,h2,h0,h r r le_rfl le_rfl]

lemma iterate (f : ZMod N → ℝ) (hf : ∑ x, f x = 0)
    (A B : ZMod N × ZMod N → Finset (ZMod N))
    (edge : ∀ s, ∀ x ∈ A s, x ∈ B s ∧ x+1 ∈ B s ∧ x+s.1 ∈ B s ∧ x+s.2 ∈ B s)
    (r : ℕ) (rp : 0 < r) (rn : r ≤ N) (d : ℝ) (dp : 0 < d) :
    (∑ s, ∑ x ∈ A s, box f r s x) ≤
      d * (∑ s, ((B s).card - ((A s).card:ℝ))) +
      64 * ((N:ℝ)^2 * ∑ x, f x ^ 2) / (d*r) := by
  let E := (N:ℝ)^2 * ∑ x, f x ^ 2
  let S := ∑ s, ((B s).card - ((A s).card:ℝ))
  have en : 0 ≤ E := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have sub (s) : A s ⊆ B s := fun x hx => (edge s x hx).1
  have sn : 0 ≤ S := sum_nonneg fun s _ => sub_nonneg.mpr (by exact_mod_cast card_le_card (sub s))
  change _ ≤ d*S + 64*E/(d*r)
  induction h : N-r using Nat.strong_induction_on generalizing r d with
  | h k ih =>
    let c := d / (16*r)
    have cp : 0 < c := by unfold c; positivity
    let toll (s : ZMod N × ZMod N) := 4*(r:ℝ)*(((B s).card:ℝ) - (A s).card)*c +
      (∑ x,box f r s x ^ 2)/c
    have cost : (∑ s, toll s) = d/4 * S + 16*E/(d*r) := by
      unfold toll
      rw [sum_add_distrib,←sum_div,energy f hf rp rn,←sum_mul,←mul_sum]
      change 4*(r:ℝ)*S*c + (E/(r:ℝ)^2)/c = _
      unfold c
      field_simp
      ring
    have ep : 0 ≤ E/(d*r) := by positivity
    have sp : 0 ≤ d*S := mul_nonneg dp.le sn
    by_cases rr : r+r ≤ N
    · have recur := ih (N-(r+r)) (by omega) (r+r) (by omega) rr (3*d/4) (by positivity) rfl
      calc
        _ ≤ ∑ s, ((∑ x ∈ A s, box f (r+r) s x) + toll s) :=
          sum_le_sum fun s _ => grow f rp s _ _ (sub s)
            (fun x hx => (edge s x hx).2.2.1) (fun x hx => (edge s x hx).2.2.2) c cp
        _ ≤ _ := by
          rw [sum_add_distrib,cost]
          refine (add_le_add recur le_rfl).trans ?_
          push_cast
          field_simp
          nlinarith only [en]
    · refine (sum_le_sum (s:=univ) (g:=toll) (fun s _ => terminal _ (mean_zero f hf s)
        _ _ (sub s) (fun x hx => (edge s x hx).2.1) (lt_of_not_ge rr) c cp)).trans ?_
      rw [cost]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [dp]) sn)
        (div_le_div_of_nonneg_right (by linarith only [en]) (by positivity))

end UAverage

open Finset

theorem ulam_average_shift_cut {N : ℕ} [Fact N.Prime]
    (f : ZMod N → ℝ) (hf : ∑ x, f x = 0)
    (A B : ZMod N × ZMod N → Finset (ZMod N))
    (edge : ∀ s, ∀ x ∈ A s, x ∈ B s ∧ x+1 ∈ B s ∧ x+s.1 ∈ B s ∧ x+s.2 ∈ B s) :
    (∑ s, ((∑ x ∈ A s, f x) - ((B s).card - ((A s).card:ℝ)))) ≤
      64 * (N:ℝ)^2 * ∑ x, f x ^ 2 := by
  have hn : 1 ≤ N := (Fact.out (p:=N.Prime)).pos
  have h := UAverage.iterate f hf A B edge 1 (by decide) hn 1 (by norm_num)
  simp [UAverage.box,UAverage.offset,Fintype.sum_prod_type] at h
  rw [sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type, mul_assoc]
  apply sub_le_iff_le_add'.mpr
  simpa only [sum_sub_distrib] using h
