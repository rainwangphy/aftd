import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_shared_phase_erasure

Topic: combinatorics   Node: aeeb8f693858

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices at OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/erase-3959.md. This replaces the periodic approximations of phases.md.

Let each of N disjoint equal positive mass windows in a finite uniform letter space carry a uniform value in a finite abelian group. For a shared phase θ the observed tie on window j is that value minus a shift s_j(θ). Assume each difference of distinct shifts is uniform over phases. On independent letters apply an arbitrary phase-dependent test Fθ to the tuple of ties. Let Gθ be the average after independently refreshing all ties in the windows to uniform values. N times the squared norm of the phase average of Fθ−Gθ, plus the average squared norm of Gθ, is at most the average squared norm of Fθ. Outside the windows the tie rule is arbitrary.
-/

set_option maxHeartbeats 1400000
namespace UErase
open Finset
open scoped BigOperators
noncomputable section
variable {ι A Z J Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype Z] [AddCommGroup Z] [Fintype J] [Fintype Θ] [Nonempty Θ]

/-- On each window j inside the erased set E the tie equals a uniform base
minus the shift of j. Each difference between two shifts is uniform. -/
structure Runs (E : A → Prop) (τ : Θ → A → Z) (b : A → Z) (tag : A → J)
    (shift : J → Θ → Z) (p : ℝ) [DecidablePred E] : Prop where
  pp : 0 < p
  mass : ∀ f : J → Z → ℝ, (𝔼 a, if E a then f (tag a) (b a) else 0) =
    p * ∑ j, 𝔼 z, f j z
  rule : ∀ a, E a → ∀ θ, τ θ a = b a - shift (tag a) θ
  pair : ∀ j k, j ≠ k → ∀ f : Z → ℝ, (𝔼 θ, f (shift j θ - shift k θ)) = 𝔼 z, f z

variable {E : A → Prop} [DecidablePred E] {τ : Θ → A → Z} {b : A → Z}
  {tag : A → J} {shift : J → Θ → Z} {p : ℝ}

lemma move (a : Z) (g : Z → ℝ) : (𝔼 z, g (z+a)) = 𝔼 z, g z :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

def row (shift : J → Θ → Z) (f : Θ → Z → ℝ) (j : J) (x : Z) : ℝ :=
  𝔼 θ, f θ (x - shift j θ)

lemma row_center (shift : J → Θ → Z) {f : Θ → Z → ℝ}
    (cf : ∀ θ, (𝔼 z, f θ z) = 0) (j : J) : (𝔼 z, row shift f j z) = 0 := by
  unfold row
  rw [expect_comm]
  exact expect_eq_zero fun θ _ => by simpa only [sub_eq_add_neg] using (move (-shift j θ) (f θ)).trans (cf θ)

lemma row_test (shift : J → Θ → Z) (f : Θ → Z → ℝ) (j : J) (g : Z → ℝ) :
    (𝔼 θ, 𝔼 z, f θ z * g (z + shift j θ)) = 𝔼 z, row shift f j z * g z := by
  simp only [row,expect_mul]
  rw [expect_comm (f := fun z θ => f θ (z - shift j θ) * g z)]
  refine expect_congr rfl fun θ _ => ?_
  simpa only [add_sub_cancel_right] using
    move (shift j θ) (fun z => f θ (z - shift j θ) * g z)

lemma rows (w : Runs E τ b tag shift p) (f : Θ → Z → ℝ)
    (cf : ∀ θ, (𝔼 z, f θ z) = 0) :
    (∑ j, 𝔼 z, row shift f j z ^ 2) ≤ 𝔼 θ, 𝔼 z, f θ z ^ 2 := by
  classical
  let V (j : J) (t : Θ × Z) := row shift f j (t.2 + shift j t.1)
  have orth (j k : J) (ne : j ≠ k) : (𝔼 t, V j t * V k t) = 0 := by
    rw [UFans.eprod]
    have tr (θ : Θ) :
        (𝔼 z, V j (θ,z) * V k (θ,z)) =
        𝔼 z, row shift f j (z + (shift j θ - shift k θ)) * row shift f k z := by
      have r := move (shift k θ) (fun z =>
        row shift f j (z + (shift j θ - shift k θ)) * row shift f k z)
      simpa only [show ∀ z, z + shift k θ + (shift j θ - shift k θ) = z + shift j θ by
        intro; abel,V] using r
    simp only [tr]
    rw [expect_comm]
    refine expect_eq_zero fun z _ => ?_
    rw [← expect_mul, w.pair j k ne (fun u => row shift f j (z + u))]
    simp only [add_comm z,move,row_center _ cf,zero_mul]
  let W (t : Θ × Z) := ∑ j, V j t
  let F (t : Θ × Z) := f t.1 t.2
  have square : (𝔼 t, W t ^ 2) = ∑ j, 𝔼 z, row shift f j z ^ 2 := by
    simp only [W,sq,sum_mul,mul_sum,expect_sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj (fun k _ ne => orth k j ne),UFans.eprod]
    refine (expect_congr rfl fun θ _ => move (shift j θ)
      (fun z => row shift f j z * row shift f j z)).trans (Fintype.expect_const _)
  have dot : (𝔼 t, F t * W t) = ∑ j, 𝔼 z, row shift f j z ^ 2 := by
    simp only [W,F,V,mul_sum,expect_sum_comm,UFans.eprod,sq]
    exact sum_congr rfl fun j _ => row_test shift f j (row shift f j)
  have nn : 0 ≤ (𝔼 t, F t ^ 2) - 2 * (𝔼 t, F t * W t) + 𝔼 t, W t ^ 2 := by
    simp only [mul_expect,← expect_add_distrib,← expect_sub_distrib]
    exact expect_nonneg fun t _ => by nlinarith only [sq_nonneg (F t - W t)]
  rw [dot,square,UFans.eprod] at nn
  unfold F at nn
  linarith only [nn]


def part (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z) (f : Θ → Z → ℝ)
    (θ : Θ) (a : A) : ℝ := if E a then f θ (τ θ a) else 0

lemma part_mean (w : Runs E τ b tag shift p) (f : Θ → Z → ℝ) (θ : Θ) :
    (𝔼 a, part E τ f θ a) = p * Fintype.card J * (𝔼 z, f θ z) := by
  calc
    _ = p * ∑ j, 𝔼 z, f θ (z - shift j θ) := by
      refine Eq.trans ?_ (w.mass (fun j z => f θ (z - shift j θ)))
      refine expect_congr rfl fun a _ => ?_
      by_cases h : E a
      · simp [part,h,w.rule a h]
      simp [part,h]
    _ = _ := by
      have h (j : J) : (𝔼 z, f θ (z - shift j θ)) = 𝔼 z, f θ z := by
        simp only [sub_eq_add_neg,move]
      simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma part_bound (w : Runs E τ b tag shift p) (f : Θ → Z → ℝ)
    (cf : ∀ θ, (𝔼 z, f θ z) = 0) :
    Fintype.card J * (𝔼 a, (𝔼 θ, part E τ f θ a)^2) ≤ 𝔼 θ, 𝔼 a, part E τ f θ a ^ 2 := by
  have r : (𝔼 a, (𝔼 θ, part E τ f θ a)^2) = p * ∑ j, 𝔼 z, row shift f j z ^ 2 := by
    refine Eq.trans ?_ (w.mass (fun j z => row shift f j z ^ 2))
    refine expect_congr rfl fun a _ => ?_
    by_cases h : E a
    · simp only [part,h,if_true,w.rule a h,row]
    simp [part,h]
  have n (θ) : (𝔼 a, part E τ f θ a ^ 2) =
      p * Fintype.card J * (𝔼 z, f θ z ^ 2) := by
    refine Eq.trans ?_ (part_mean w (fun t z => f t z ^ 2) θ)
    exact expect_congr rfl fun a _ => by by_cases h : E a <;> simp [part,h]
  simp only [r,n,← mul_expect]
  rw [← mul_assoc,mul_comm _ p]
  exact mul_le_mul_of_nonneg_left (rows w f cf) (mul_nonneg w.pp.le (Nat.cast_nonneg _))

def feed (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z) (S : Finset ι)
    (θ : Θ) (x : ι → A) (y : ι → Z) : ι → Z :=
  fun i => if i ∈ S ∨ ¬ E (x i) then τ θ (x i) else y i

def test (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z)
    (F : Θ → (ι → Z) → ℝ) (S : Finset ι) (θ : Θ) (x : ι → A) : ℝ :=
  𝔼 y, F θ (feed E τ S θ x y)

variable (E τ) (F : Θ → (ι → Z) → ℝ)

lemma along {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → A) :
    ∃ f : Θ → Z → ℝ, ∀ θ a,
      test E τ F (insert i S) θ (Function.update x i a) = f θ (τ θ a) ∧
      test E τ F S θ (Function.update x i a) =
        if E a then 𝔼 z, f θ z else f θ (τ θ a) := by
  refine ⟨fun θ z => 𝔼 y, F θ (Function.update (feed E τ S θ x y) i z),?_⟩
  intro θ a
  constructor
  · refine expect_congr rfl fun y _ => ?_
    congr 1
    funext k
    by_cases h : k = i
    · subst k; simp [feed]
    simp [feed,h]
  by_cases ha : E a
  · rw [if_pos ha,expect_comm]
    unfold test
    rw [← UFans.avupd i (fun y => F θ (feed E τ S θ (Function.update x i a) y))]
    refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
    congr 1
    funext k
    by_cases h : k = i
    · subst k; simp [feed,hi,ha]
    simp [feed,h]
  rw [if_neg ha]
  refine expect_congr rfl fun y _ => ?_
  congr 1
  funext k
  by_cases h : k = i
  · subst k; simp [feed,ha]
  simp [feed,h]


def diff (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z)
    (F : Θ → (ι → Z) → ℝ) (S : Finset ι) (i : ι) (θ : Θ) (x : ι → A) :=
  test E τ F (insert i S) θ x - test E τ F S θ x

lemma diff_at {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → A) :
    ∃ f : Θ → Z → ℝ, (∀ θ, (𝔼 z, f θ z) = 0) ∧
      ∀ θ a, diff E τ F S i θ (Function.update x i a) = part E τ f θ a := by
  obtain ⟨g,hg⟩ := along E τ F hi x
  refine ⟨fun θ z => g θ z - 𝔼 t, g θ t,?_,?_⟩
  · intro θ
    rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  intro θ a
  rw [diff,(hg θ a).1,(hg θ a).2]
  by_cases h : E a <;> simp [part,h]

variable {E τ F}

lemma jump_bound (w : Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    (Fintype.card J:ℝ)*(𝔼 x, (𝔼 θ, diff E τ F S i θ x)^2) ≤
      𝔼 θ, 𝔼 x, diff E τ F S i θ x ^ 2 := by
  rw [expect_comm (f := fun θ x => diff E τ F S i θ x ^ 2)]
  rw [← UFans.avupd i (fun x => (𝔼 θ, diff E τ F S i θ x)^2),
    ← UFans.avupd i (fun x => 𝔼 θ, diff E τ F S i θ x ^ 2),mul_expect]
  refine expect_le_expect fun x _ => ?_
  obtain ⟨f,cf,hf⟩ := diff_at E τ F hi x
  simp only [hf]
  rw [expect_comm (f := fun a θ => part E τ f θ a ^ 2)]
  exact part_bound w f cf

lemma jump_ortho (w : Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ)
    {S T : Finset ι} {i : ι} (hi : i ∉ S) (ht : i ∉ T) (θ σ : Θ) :
    (𝔼 x, diff E τ F S i θ x * test E τ F T σ x) = 0 := by
  rw [← UFans.avupd i (fun x => diff E τ F S i θ x * test E τ F T σ x)]
  refine expect_eq_zero fun x _ => ?_
  obtain ⟨f,cf,hf⟩ := diff_at E τ F hi x
  obtain ⟨g,hg⟩ := along E τ F ht x
  calc
    _ = (𝔼 a, part E τ f θ a) * (𝔼 z, g σ z) := by
      rw [expect_mul]
      refine expect_congr rfl fun a _ => ?_
      rw [hf,(hg σ a).2]
      by_cases ha : E a <;> simp [ha,part]
    _ = 0 := by rw [part_mean w, cf, mul_zero, zero_mul]

def cost (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z)
    (F : Θ → (ι → Z) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 θ, 𝔼 x, test E τ F S θ x ^ 2

def lost (E : A → Prop) [DecidablePred E] (τ : Θ → A → Z)
    (F : Θ → (ι → Z) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 x, (𝔼 θ, (test E τ F S θ x - test E τ F ∅ θ x))^2

lemma add_energy {X : Type} [Fintype X] (f g : X → ℝ) (h : (𝔼 x, f x * g x) = 0) :
    (𝔼 x, (f x+g x)^2) = (𝔼 x, f x^2) + (𝔼 x, g x^2) := by
  have step (x) : (f x+g x)^2 = f x^2 + 2*(f x*g x) + g x^2 := by ring
  simp only [step,expect_add_distrib,← mul_expect,h,mul_zero,add_zero]


lemma add_cost (w : Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    cost E τ F (insert i S) =
      (𝔼 θ, 𝔼 x, diff E τ F S i θ x ^ 2) + cost E τ F S := by
  unfold cost
  rw [← expect_add_distrib]
  refine expect_congr rfl fun θ _ => ?_
  simpa only [diff,sub_add_cancel] using add_energy _ _ (jump_ortho w F hi hi θ θ)

lemma add_lost (w : Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    lost E τ F (insert i S) =
      (𝔼 x, (𝔼 θ, diff E τ F S i θ x)^2) + lost E τ F S := by
  let f (x : ι → A) := 𝔼 θ, diff E τ F S i θ x
  let g (x : ι → A) := 𝔼 θ, (test E τ F S θ x - test E τ F ∅ θ x)
  have h : (𝔼 x, f x*g x) = 0 := by
    have h' (θ σ : Θ) :
        (𝔼 x, diff E τ F S i θ x * (test E τ F S σ x - test E τ F ∅ σ x)) = 0 := by
      simp only [mul_sub,expect_sub_distrib,jump_ortho w F hi hi,
        jump_ortho w F hi (notMem_empty i),sub_zero]
    simp only [f,g,expect_mul,mul_expect]
    rw [expect_comm]
    refine expect_eq_zero fun θ _ => ?_
    rw [expect_comm]
    exact expect_eq_zero fun σ _ => h' σ θ
  have eq (x) : f x + g x = 𝔼 θ, (test E τ F (insert i S) θ x - test E τ F ∅ θ x) := by
    simp only [f,g,diff,expect_sub_distrib,sub_add_sub_cancel]
  simpa only [eq,lost] using add_energy f g h

lemma erase (w : Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ) (S : Finset ι) :
    (Fintype.card J:ℝ)*lost E τ F S + cost E τ F ∅ ≤ cost E τ F S := by
  induction S using Finset.induction_on with
  | empty => simp [lost]
  | @insert i S hi ih =>
    rw [add_cost w F hi,add_lost w F hi,mul_add,add_assoc]
    exact add_le_add (jump_bound w F hi) ih

end
end UErase

open scoped BigOperators

theorem ulam_shared_phase_erasure {ι A Z J Θ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype Z] [AddCommGroup Z] [Fintype J] [Fintype Θ] [Nonempty Θ]
    {E : A → Prop} [DecidablePred E] {τ : Θ → A → Z} {b : A → Z}
    {tag : A → J} {shift : J → Θ → Z} {p : ℝ}
    (w : UErase.Runs E τ b tag shift p) (F : Θ → (ι → Z) → ℝ) :
    let G := UErase.test E τ F ∅
    Fintype.card J * (𝔼 x, (𝔼 θ, (F θ (τ θ ∘ x) - G θ x))^2) +
      (𝔼 θ, 𝔼 x, G θ x ^ 2) ≤ 𝔼 θ, 𝔼 x, F θ (τ θ ∘ x)^2 := by
  have eq (θ) (x : ι → A) : UErase.test E τ F Finset.univ θ x = F θ (τ θ ∘ x) := by
    have a (y) : UErase.feed E τ Finset.univ θ x y = τ θ ∘ x := by
      funext i
      simp [UErase.feed]
    simp [UErase.test,a]
  simpa only [UErase.lost,UErase.cost,eq] using UErase.erase w F Finset.univ
