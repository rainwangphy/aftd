import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoWindowPairing
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_path_cell_gap

Topic: combinatorics   Node: cdd05c23a17d

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cells-3959.md

Suppose at each tie and coordinate the input letters have rows 0 through n, each of uniform mass at least α>0. For any two letters in the same or neighboring rows, the auxiliary choices admit a partial coupling of mass at least α dominated in both marginals by the uniform law, supported on outputs related by R. Then UCell.GapAt holds for any ρ with (1−ρ²)(4α+4+8n²)≤α².
-/

set_option maxHeartbeats 1700000
namespace UChainGap
open Finset
open scoped BigOperators
noncomputable section
variable {D E : Type} [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
variable {n : ℕ} {α : ℝ}

def Meet (R : E → E → Prop) (α : ℝ) : Prop :=
  ∃ w : E → E → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y ≠ 0 → R x y) ∧
    (∀ x, (𝔼 y, w x y) ≤ 1) ∧ (∀ y, (𝔼 x, w x y) ≤ 1) ∧
    α ≤ 𝔼 x, 𝔼 y, w x y

def Path (R : D × E → D × E → Prop) (n : ℕ) (α : ℝ) : Prop :=
  ∃ f : D → Fin (n+1), (∀ i, α ≤ 𝔼 d, if f d = i then (1:ℝ) else 0) ∧
    ∀ d d', (f d).val ≤ (f d').val + 1 → (f d').val ≤ (f d).val + 1 →
      Meet (fun x y => R (d,x) (d',y)) α

lemma distance {R : E → E → Prop} (meet : Meet R α) (a b : ℝ) (g h : E → ℝ)
    (eq : ∀ x y, R x y → g x = h y) :
    α * (a-b)^2 ≤ 2 * ((𝔼 x, (a-g x)^2) + (𝔼 y, (b-h y)^2)) := by
  obtain ⟨w, hw, supp, row, col, mass⟩ := meet
  have left : (𝔼 x, 𝔼 y, w x y * (a-g x)^2) ≤ 𝔼 x, (a-g x)^2 := by
    refine expect_le_expect fun x _ => ?_
    rw [← expect_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (row x)
  have right : (𝔼 x, 𝔼 y, w x y * (b-h y)^2) ≤ 𝔼 y, (b-h y)^2 := by
    rw [expect_comm]
    refine expect_le_expect fun y _ => ?_
    rw [← expect_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (col y)
  calc
    α * (a-b)^2 ≤ (𝔼 x, 𝔼 y, w x y) * (a-b)^2 :=
      mul_le_mul_of_nonneg_right mass (sq_nonneg _)
    _ = 𝔼 x, 𝔼 y, w x y * (a-b)^2 := by simp only [expect_mul]
    _ ≤ 𝔼 x, 𝔼 y, 2 * (w x y * (a-g x)^2 + w x y * (b-h y)^2) := by
      refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
      by_cases hz : w x y = 0
      · simp [hz]
      rw [← mul_add, mul_left_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (hw x y)
      rw [eq x y (supp x y hz)]
      nlinarith only [sq_nonneg (a + b - 2*h y)]
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect]
      exact mul_le_mul_of_nonneg_left (add_le_add left right) (by norm_num)

lemma representative (f : D → Fin (n+1)) (c : D → ℝ) (hc : ∀ d, 0 ≤ c d)
    (i : Fin (n+1)) (ha : 0 < α)
    (mass : α ≤ 𝔼 d, if f d = i then (1:ℝ) else 0) :
    ∃ d, f d = i ∧ α * c d ≤ 𝔼 e, c e := by
  let S := univ.filter fun d => f d = i
  have hs : S.Nonempty := by
    by_contra h
    have z : (𝔼 d, if f d = i then (1:ℝ) else 0) = 0 := by
      refine expect_eq_zero fun d hd => if_neg ?_
      exact fun eq => h ⟨d, mem_filter.mpr ⟨hd, eq⟩⟩
    exact (not_le_of_gt ha) (mass.trans_eq z)
  obtain ⟨d, hd, least⟩ := S.exists_min_image c hs
  refine ⟨d, (mem_filter.mp hd).2, (mul_le_mul_of_nonneg_right mass (hc d)).trans ?_⟩
  rw [expect_mul]
  refine expect_le_expect fun e he => ?_
  by_cases h : f e = i
  · rw [if_pos h, one_mul]
    exact least e (mem_filter.mpr ⟨he, h⟩)
  rw [if_neg h, zero_mul]
  exact hc e

lemma along (u : Fin (n+1) → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (step : ∀ i : Fin n, α^2 * (u i.succ - u i.castSucc)^2 ≤ 4 * B)
    (i : Fin (n+1)) :
    α^2 * (u i - u 0)^2 ≤ 4 * (n:ℝ)^2 * B := by
  have jump (j : Fin n) : |α * (u j.succ - u j.castSucc)| ≤ 2 * Real.sqrt B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hb]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using step j
  have aux (k : Fin (n+1)) : |α * (u k - u 0)| ≤ (k.val:ℝ) * (2 * Real.sqrt B) := by
    induction k using Fin.induction with
    | zero => simp
    | succ j ih =>
      calc
        _ = |α * (u j.succ - u j.castSucc) + α * (u j.castSucc - u 0)| := by
          congr 1
          ring
        _ ≤ 2 * Real.sqrt B + (j.castSucc.val:ℝ) * (2 * Real.sqrt B) :=
          (abs_add_le _ _).trans (add_le_add (jump j) ih)
        _ = _ := by rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  calc
    _ = |α * (u i - u 0)|^2 := by rw [sq_abs, mul_pow]
    _ ≤ ((n:ℝ) * (2 * Real.sqrt B))^2 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (aux i).trans (mul_le_mul_of_nonneg_right hi (by positivity))
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hb]; ring

lemma row_bound (f : D → Fin (n+1)) (u c : D → ℝ)
    (ha : 0 < α) (hc : ∀ d, 0 ≤ c d) (hz : (𝔼 d, u d) = 0)
    (mass : ∀ i, α ≤ 𝔼 d, if f d = i then (1:ℝ) else 0)
    (near : ∀ d e, (f d).val ≤ (f e).val + 1 → (f e).val ≤ (f d).val + 1 →
      α * (u d - u e)^2 ≤ 2 * (c d + c e)) :
    α^2 * (𝔼 d, u d^2) ≤ (4*α + 4 + 8*(n:ℝ)^2) * (𝔼 d, c d) := by
  choose p line cost using fun i => representative f c hc i ha (mass i)
  let B := 𝔼 d, c d
  have hb : 0 ≤ B := expect_nonneg fun d _ => hc d
  have step (i : Fin n) :
      α^2 * (u (p i.succ) - u (p i.castSucc))^2 ≤ 4 * B := by
    have h := near (p i.succ) (p i.castSucc)
      (by rw [line, line, Fin.val_succ, Fin.val_castSucc] <;> omega)
      (by rw [line, line, Fin.val_succ, Fin.val_castSucc]; omega)
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le, cost i.succ, cost i.castSucc]
  have point (d : D) :
      α^2 * (u d - u (p 0))^2 ≤ 4*α*c d + (4+8*(n:ℝ)^2)*B := by
    have h := near d (p (f d)) (by rw [line]; omega) (by rw [line]; omega)
    have edge : α^2 * (u d - u (p (f d)))^2 ≤ 2*α*c d + 2*B := by
      unfold B
      nlinarith only [mul_le_mul_of_nonneg_left h ha.le, cost (f d)]
    have path := along (fun i => u (p i)) hb step (f d)
    have tri : (u d - u (p 0))^2 ≤
        2 * ((u d - u (p (f d)))^2 + (u (p (f d)) - u (p 0))^2) := by
      nlinarith only [sq_nonneg (u d + u (p 0) - 2 * u (p (f d)))]
    nlinarith only [mul_le_mul_of_nonneg_left tri (sq_nonneg α), edge, path]
  have center : (𝔼 d, u d^2) ≤ 𝔼 d, (u d - u (p 0))^2 := by
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
      ← mul_expect, Fintype.expect_const, hz]
    nlinarith only [sq_nonneg (u (p 0))]
  calc
    _ ≤ 𝔼 d, α^2 * (u d - u (p 0))^2 := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left center (sq_nonneg _)
    _ ≤ 𝔼 d, (4*α*c d + (4+8*(n:ℝ)^2)*B) := expect_le_expect fun d _ => point d
    _ = _ := by
      rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
      unfold B
      ring

lemma residual {R : D × E → D × E → Prop} (path : Path R n α) (ha : 0 < α)
    (f g : D × E → ℝ) (hf : ∀ a b : D × E, a.1 = b.1 → f a = f b)
    (hg : ∀ a b, R a b → g a = g b) (hz : (𝔼 x, f x) = 0) :
    α^2 * (𝔼 x, f x^2) ≤ (4*α + 4 + 8*(n:ℝ)^2) * (𝔼 x, (f x - g x)^2) := by
  obtain ⟨r, mass, neighbor⟩ := path
  let u (d : D) := f (d, Classical.arbitrary E)
  let c (d : D) := 𝔼 y, (u d - g (d,y))^2
  have fact (d : D) (y : E) : f (d,y) = u d := hf _ _ rfl
  have hc (d : D) : 0 ≤ c d := expect_nonneg fun _ _ => sq_nonneg _
  have hu : (𝔼 d, u d) = 0 := by
    simpa only [UFans.eprod, fact, Fintype.expect_const] using hz
  simp only [UFans.eprod, fact, Fintype.expect_const]
  refine row_bound r u c ha hc hu mass ?_
  intro d e h k
  exact distance (neighbor d e h k) (u d) (u e) (fun x => g (d,x)) (fun y => g (e,y))
    (fun x y hxy => hg _ _ hxy)

lemma corr {R : D × E → D × E → Prop} (path : Path R n α) (ha : 0 < α)
    {ρ : ℝ} (rate : (1-ρ^2) * (4*α + 4 + 8*(n:ℝ)^2) ≤ α^2)
    (f g : D × E → ℝ) (hf : ∀ a b : D × E, a.1 = b.1 → f a = f b)
    (hg : ∀ a b, R a b → g a = g b) (hz : (𝔼 x, f x) = 0) :
    (𝔼 x, f x * g x)^2 ≤ ρ^2 * (𝔼 x, f x^2) * (𝔼 x, g x^2) := by
  let A := 𝔼 x, f x^2
  let B := 𝔼 x, g x^2
  let C := 𝔼 x, f x * g x
  have ap : 0 ≤ A := expect_nonneg fun _ _ => sq_nonneg _
  have bp : 0 ≤ B := expect_nonneg fun _ _ => sq_nonneg _
  have reg (t : ℝ) : (1-ρ^2)*A ≤ A - 2*t*C + t^2*B := by
    have loss : (1-ρ^2)*A ≤ 𝔼 x, (f x - t * g x)^2 := by
      have kp : 0 < 4*α + 4 + 8*(n:ℝ)^2 := by positivity
      apply le_of_mul_le_mul_left _ kp
      calc
        _ = (1-ρ^2) * (4*α + 4 + 8*(n:ℝ)^2) * A := by ring
        _ ≤ α^2 * A := mul_le_mul_of_nonneg_right rate ap
        _ ≤ _ := residual path ha f (fun x => t * g x) hf
          (fun a b h => congrArg (t * ·) (hg a b h)) hz
    have split_sq (x : D × E) :
        (f x - t * g x)^2 = f x^2 - 2*t*(f x * g x) + t^2 * g x^2 := by ring
    simpa only [split_sq, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      A, B, C] using loss
  change C^2 ≤ ρ^2 * A * B
  rcases bp.eq_or_lt with h | h
  · have schwarz : C^2 ≤ A*B := expect_mul_sq_le_sq_mul_sq univ f g
    simpa only [← h, mul_zero] using schwarz
  have opt : (1-ρ^2)*A ≤ A - C^2/B := by
    refine (reg (C/B)).trans_eq ?_
    field_simp
    <;> ring
  exact (div_le_iff₀ h).mp (by linarith only [opt] : C^2/B ≤ ρ^2 * A)

end
end UChainGap

theorem ulam_path_cell_gap {ι A Z D E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype Z] [Nonempty Z] [Fintype D] [Nonempty D]
    [Fintype E] [Nonempty E] {n : ℕ} {α ρ : ℝ}
    (ha : 0 < α) (rate : (1-ρ^2) * (4*α + 4 + 8*(n:ℝ)^2) ≤ α^2)
    (e : A ≃ Z × D) (R : ι → A → E → A → E → Prop)
    (path : ∀ z i, UChainGap.Path (fun a b : D × E =>
      R i (e.symm (z,a.1)) a.2 (e.symm (z,b.1)) b.2) n α) :
    UCell.GapAt e R ρ := by
  intro z i f g hf hg hz _
  exact UChainGap.corr (path z i) ha rate f g hf hg hz
