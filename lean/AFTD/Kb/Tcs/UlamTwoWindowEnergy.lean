import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoWindowHighDegrees
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamSparsePriorityPreparation
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellJumpCharge

/-!
# ulam_two_window_energy

Topic: combinatorics   Node: c7afb71475b1

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices in OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/energy-3959.md and shift-3959.md.

In the two windows setting, a uniform letter is represented bijectively as a tie and a residual letter for each phase θ. Let Eθ(g) sum the squared deviations of g from integrating out each residual letter at fixed ties. Suppose r²≤j+1 and (j+1)r²≤K, under the group size h and phase field hypotheses of ulam_two_window_projection. For f with every centered degree below (j+1)h zero and arbitrary tests gθ, twice r times the mean pairing of f and gθ is bounded by four times the squared norm of f plus the average squared norm and average Eθ of gθ.
-/

set_option maxHeartbeats 1600000
namespace UCell
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A Z D : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype Z] [Nonempty Z] [Fintype D] [Nonempty D]

def draw (e : A ≃ Z × D) (z : ι → Z) (y : ι → D) : ι → A :=
  fun i => e.symm (z i, y i)
def ties (e : A ≃ Z × D) (x : ι → A) : ι → Z := fun i => (e (x i)).1
def rest (e : A ≃ Z × D) (x : ι → A) : ι → D := fun i => (e (x i)).2

def inFiber (e : A ≃ Z × D) (f : (ι → A) → ℝ) (z : ι → Z) (y : ι → D) : ℝ :=
  f (draw e z y)
def cpart (e : A ≃ Z × D) (f : (ι → A) → ℝ) (B : Finset ι) (x : ι → A) : ℝ :=
  Coord (inFiber e f (ties e x)) B (rest e x)
def trunc (e : A ≃ Z × D) (j : ℕ) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ B ∈ UShift.masks ι j, cpart e f B x
def fiberVar (e : A ≃ Z × D) (v : A → ℝ) : ℝ :=
  𝔼 z, 𝔼 y, (v (e.symm (z,y)) - 𝔼 t, v (e.symm (z,t)))^2
def energy (e : A ≃ Z × D) (f : (ι → A) → ℝ) : ℝ :=
  ∑ i : ι, 𝔼 x, fiberVar e (fun a => f (Function.update x i a))

lemma draw_avg (e : A ≃ Z × D) (f : (ι → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 z, 𝔼 y, f (draw e z y) := by
  let map : ((ι → Z) × (ι → D)) ≃ (ι → A) :=
    { toFun := fun p => draw e p.1 p.2
      invFun := fun x => (ties e x, rest e x)
      left_inv := by intro p; ext i <;> simp [draw,ties,rest]
      right_inv := by intro x; funext i; simp [draw,ties,rest] }
  exact (Fintype.expect_equiv map (fun p => f (draw e p.1 p.2)) f (fun _ => rfl)).symm.trans
    (UFans.eprod _)

lemma in_part (e : A ≃ Z × D) (f : (ι → A) → ℝ) (B : Finset ι) (z : ι → Z) (y : ι → D) :
    cpart e f B (draw e z y) = Coord (inFiber e f z) B y := by
  have e₁ : ties e (draw e z y) = z := by funext i; simp [ties,draw]
  have e₂ : rest e (draw e z y) = y := by funext i; simp [rest,draw]
  simp only [cpart,e₁,e₂]

lemma trunc_draw (e : A ≃ Z × D) (j : ℕ) (f : (ι → A) → ℝ) (z : ι → Z) (y : ι → D) :
    trunc e j f (draw e z y) = Low j (inFiber e f z) y := by
  simp only [trunc,in_part,UShift.masks,Low]

lemma fiber_tail (j : ℕ) (v : (ι → D) → ℝ) :
    (j+1:ℝ) * (𝔼 y, (v y - Low j v y)^2) ≤
      ∑ i : ι, 𝔼 y, (v y - 𝔼 d, v (Function.update y i d))^2 := by
  have by_site (i : ι) :
      (𝔼 y, (v y - 𝔼 d, v (Function.update y i d))^2) =
        ∑ S : Finset ι, if i ∈ S then en v S else 0 := by
    calc
      _ = ∑ S, en (UFilter.swing v i) S := by
        simp only [← UFilter.swing_eq]
        exact (UFans.parseval (UFilter.swing v i)).symm
      _ = _ := sum_congr rfl fun S _ => UFilter.swing_en v i S
  simp only [by_site, UPulse.sp_tail_eq]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext i; simp,
    sum_const, nsmul_eq_mul]
  have hv : 0 ≤ en v S := expect_nonneg fun _ _ => sq_nonneg _
  by_cases hs : S.card ≤ j
  · rw [if_neg (not_not.mpr hs), mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hv
  rw [if_pos hs]
  have h : j + 1 ≤ S.card := Nat.lt_of_not_ge hs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hv

lemma low_norm (j : ℕ) (v : (ι → D) → ℝ) :
    (𝔼 y, Low j v y ^ 2) ≤ 𝔼 y, v y^2 :=
  UPulse.low_le v j


lemma dc_clean (e : A ≃ Z × D) (f : (ι → A) → ℝ) (B S : Finset ι) (z : ι → Z) :
    Clean B (fun y => Coord (cpart e f B) S (draw e z y)) := by
  have hp (T : Finset ι) : Clean B (fun y => pin T (cpart e f B) (draw e z y)) := by
    have eq (y : ι → D) : pin T (cpart e f B) (draw e z y) =
        𝔼 z', pin T (Coord (inFiber e f (mix T z z')) B) y := by
      unfold pin
      rw [draw_avg e (fun x => cpart e f B (mix T (draw e z y) x))]
      refine expect_congr rfl fun z' _ => ?_
      refine expect_congr rfl fun y' _ => ?_
      have m : mix T (draw e z y) (draw e z' y') =
          draw e (mix T z z') (mix T y y') := by
        funext i
        by_cases hi : i ∈ T <;> simp [mix, draw, hi]
      rw [m, in_part]
    constructor
    · intro u v
      simp only [eq]
      refine expect_congr rfl fun z' _ => ?_
      have c := UFans.clean (inFiber e f (mix T z z')) B
      rw [pin_clean c, pin_clean c, c.1]
    · intro i hi u
      simp only [eq]
      rw [expect_comm]
      refine expect_eq_zero fun z' _ => ?_
      have c := UFans.clean (inFiber e f (mix T z z')) B
      by_cases ht : B ⊆ T
      · simp only [pin_clean c, if_pos ht, c.2 i hi]
      · simp only [pin_clean c, if_neg ht, expect_const_zero]
  constructor
  · intro u v
    unfold Coord
    refine sum_congr rfl fun T _ => ?_
    exact congrArg (fun w : ℝ => (-1 : ℝ)^(S.card-T.card) * w) ((hp T).1 u v)
  · intro i hi u
    unfold Coord
    rw [expect_sum_comm]
    refine sum_eq_zero fun T _ => ?_
    rw [← mul_expect]
    exact mul_eq_zero_of_right _ ((hp T).2 i hi u)

lemma fiber_energy (e : A ≃ Z × D) (f : (ι → A) → ℝ) :
    energy e f = 𝔼 z, ∑ i : ι, 𝔼 y,
      (inFiber e f z y - 𝔼 d, inFiber e f z (Function.update y i d))^2 := by
  rw [energy, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let F := fun x : ι → A =>
    (f x - 𝔼 d, f (Function.update x i (e.symm ((e (x i)).1, d))))^2
  have site (x : ι → A) :
      fiberVar e (fun a => f (Function.update x i a)) = 𝔼 a, F (Function.update x i a) := by
    refine Eq.trans ?_ (Fintype.expect_equiv e.symm
      (fun p => F (Function.update x i (e.symm p)))
      (fun a => F (Function.update x i a)) (fun _ => rfl))
    rw [UFans.eprod]
    simp only [fiberVar, F, Function.update_self, Equiv.apply_symm_apply, Function.update_idem]
  have put (z : ι → Z) (y : ι → D) (d : D) :
      Function.update (draw e z y) i (e.symm (z i, d)) = draw e z (Function.update y i d) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [draw]
    simp [draw, h]
  have atDraw (z : ι → Z) (y : ι → D) : F (draw e z y) =
      (inFiber e f z y - 𝔼 d, inFiber e f z (Function.update y i d))^2 := by
    have ht : (e (draw e z y i)).1 = z i := by simp [draw]
    simp only [F, ht, put, inFiber]
  simp only [site, UFans.avupd i F, draw_avg e F, atDraw]


lemma sum_cpart (e : A ≃ Z × D) (f : (ι → A) → ℝ) (j : ℕ) (S : Finset ι) (x : ι → A) :
    (∑ B ∈ UShift.masks ι j, Coord (cpart e f B) S x) = Coord (trunc e j f) S x := by
  simp only [Coord,pin,trunc,expect_sum_comm,mul_sum]
  rw [sum_comm]

lemma component_at (e : A ≃ Z × D) (f : (ι → A) → ℝ) (B S : Finset ι)
    (x y : ι → A) (same : ∀ i ∈ B, x i = y i) (ht : ties e x = ties e y) :
    Coord (cpart e f B) S x = Coord (cpart e f B) S y := by
  let F := fun u => Coord (cpart e f B) S (draw e (ties e x) u)
  have cf : Clean B F := dc_clean e f B S (ties e x)
  have eq : mix B (rest e x) (rest e y) = rest e y := by
    funext i
    by_cases hi : i ∈ B
    · simp [mix,hi,rest,same i hi]
    simp [mix,hi]
  have a := cf.1 (rest e x) (rest e y)
  rw [eq] at a
  have id (u : ι → A) : draw e (ties e u) (rest e u) = u := by
    funext i
    simp [draw,ties,rest]
  unfold F at a
  rw [id x, ht, id y] at a
  exact a.symm

lemma trunc_norm (e : A ≃ Z × D) (j : ℕ) (f : (ι → A) → ℝ) :
    (𝔼 x, trunc e j f x ^ 2) ≤ 𝔼 x, f x^2 := by
  rw [draw_avg e (fun x => trunc e j f x ^ 2),draw_avg e (fun x => f x ^ 2)]
  simp only [trunc_draw]
  exact expect_le_expect fun z _ => low_norm j (inFiber e f z)

lemma trunc_loss (e : A ≃ Z × D) (j : ℕ) (f : (ι → A) → ℝ) :
    (j+1:ℝ)*(𝔼 x, (f x - trunc e j f x)^2) ≤ energy e f := by
  rw [draw_avg e (fun x => (f x - trunc e j f x)^2),fiber_energy,mul_expect]
  simp only [trunc_draw]
  exact expect_le_expect fun z _ => fiber_tail j (inFiber e f z)

section
variable [Field Z]

lemma few (e : Z → A ≃ Z × D) (j : ℕ) (g : Z → (ι → A) → ℝ) (s : ℝ) (S : Finset ι) :
    UShift.Few j (fun θ a => (e θ a).1) (fun θ => Coord (fun x => s * trunc (e θ) j (g θ) x) S) := by
  refine ⟨fun θ B x => s * Coord (cpart (e θ) (g θ) B) S x, ?_, ?_, ?_⟩
  · intro θ x
    rw [← mul_sum,sum_cpart]
    simp only [Coord,pin,← mul_expect,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro θ B _ C _ ne
    rw [draw_avg (e θ)]
    refine expect_eq_zero fun z _ => ?_
    have h := ortho (dc_clean (e θ) (g θ) B S z) (dc_clean (e θ) (g θ) C S z) ne
    simp only [mul_mul_mul_comm s _ s,← mul_expect,h,mul_zero]
  intro θ B _ x y eq he
  dsimp only
  rw [component_at (e θ) (g θ) B S x y eq he]

end

section
variable [Field Z]

lemma energy_charge (e : Z → A ≃ Z × D) {L R : A → ℝ} {p H r : ℝ} {j h K : ℕ}
    (w : UShift.Windows (fun θ a => (e θ a).1) L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    (hj : r^2 ≤ (j:ℝ)+1) (hK : ((j:ℝ)+1)*r^2 ≤ K)
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, Coord f S x = 0)
    (g : Z → (ι → A) → ℝ) :
    2*r*(𝔼 θ, 𝔼 x, f x * g θ x) ≤
      4*(𝔼 x, f x ^ 2) + (𝔼 θ, 𝔼 x, g θ x ^ 2) + (𝔼 θ, energy (e θ) (g θ)) := by
  let P := fun θ => trunc (e θ) j (g θ)
  have part : ∀ S, UShift.Few j (fun θ a => (e θ a).1) (fun θ => Coord (P θ) S) := by
    intro S
    simpa only [one_mul] using few e j g 1 S
  have centered (S : Finset ι) (hs : S.card < (j+1)*h) (x : ι → A) :
      Coord (fun y => r*f y) S x = 0 := by
    have a : Coord (fun y => r*f y) S x = r * Coord f S x := by
      simp only [Coord,pin,← mul_expect,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [a,cf S hs,mul_zero]
  have temp := UShift.high_corr w hk distinct ph nh large centered part
  simp only [mul_assoc r, mul_pow, ← mul_expect] at temp
  have low : 2*r*(𝔼 θ, 𝔼 x, f x*P θ x) ≤
      3*(𝔼 x, f x^2) + 𝔼 θ, 𝔼 x, P θ x ^ 2 := by
    have nn : 0 ≤ 𝔼 x, f x^2 := expect_nonneg fun _ _ => sq_nonneg _
    apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by positivity)
    linarith only [temp, mul_le_mul_of_nonneg_right hK nn]
  have high (θ : Z) :
      2*r*(𝔼 x, f x*g θ x) ≤ 2*r*(𝔼 x, f x*P θ x) + (𝔼 x, f x^2) + energy (e θ) (g θ) := by
    have hl : r^2*(𝔼 x, (g θ x - P θ x)^2) ≤ energy (e θ) (g θ) :=
      (mul_le_mul_of_nonneg_right hj (expect_nonneg fun _ _ => sq_nonneg _)).trans
        (trunc_loss (e θ) j (g θ))
    refine le_trans ?_ (add_le_add le_rfl hl)
    simp only [mul_expect,← expect_add_distrib]
    exact expect_le_expect fun x _ => by
      nlinarith only [sq_nonneg (f x-r*(g θ x - P θ x))]
  have q := expect_le_expect (s := univ) fun θ _ => high θ
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const] at q
  have n : (𝔼 θ, 𝔼 x, P θ x^2) ≤ 𝔼 θ, 𝔼 x, g θ x^2 :=
    expect_le_expect fun θ _ => trunc_norm (e θ) j (g θ)
  linarith only [q,low,n]

end
end
end UCell

open scoped BigOperators

theorem ulam_two_window_energy {ι A Z D : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Field Z] [Fintype Z] [Fintype D] [Nonempty D] (e : Z → A ≃ Z × D) {L R : A → ℝ} {p H r : ℝ} {j h K : ℕ}
    (w : UShift.Windows (fun θ a => (e θ a).1) L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    (hj : r^2 ≤ (j:ℝ)+1) (hK : ((j:ℝ)+1)*r^2 ≤ K)
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, UFans.Coord f S x = 0)
    (g : Z → (ι → A) → ℝ) :
    2*r*(𝔼 θ, 𝔼 x, f x * g θ x) ≤
      4*(𝔼 x, f x ^ 2) + (𝔼 θ, 𝔼 x, g θ x ^ 2) + (𝔼 θ, UCell.energy (e θ) (g θ)) := by
  exact UCell.energy_charge e w hk distinct ph nh large hj hK cf g
