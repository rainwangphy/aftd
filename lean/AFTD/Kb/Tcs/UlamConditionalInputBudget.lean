import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_conditional_input_budget

Topic: combinatorics   Node: b7540890b20a

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices in OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/energy-3959.md. The formal argument uses positivity for the discarded terms directly.

At each label draw an independent uniform input letter and an auxiliary letter, with an output observation of this pair. Suppose M_i(v) is a lower bound on the squared distance from the input test v to every output test at site i. Let G be a sum of nonnegative terms seeing all outputs, each term also allowed access to the full record in a set of at most N sites. Let P be G averaged over the auxiliary letters. The sum over i of the mean M_i applied to the ith section of P is at most 2(1+N) times the squared norm of G.
-/

set_option maxHeartbeats 1200000
namespace ULatent
open Finset UFans
open scoped BigOperators
noncomputable section

variable {ι A D B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype D] [Nonempty D] [Fintype B]

def base (G : (ι → A) → (ι → D) → ℝ) (x : ι → A) := 𝔼 d, G x d

def slice (G : (ι → A) → (ι → D) → ℝ) (i : ι) (x : ι → A) (u : D) : ℝ :=
  𝔼 d, G x (Function.update d i u)

/-- At every site M bounds the squared distance from below for tests
measurable under the output observation R. -/
def Separates (M : ι → (A → ℝ) → ℝ) (R : ι → A → D → A → D → Prop) : Prop :=
  ∀ i (f : A → ℝ) (g : A → D → ℝ),
    (∀ a d b e, R i a d b e → g a d = g b e) →
    M i f ≤ 𝔼 a, 𝔼 d, (f a - g a d)^2

def budget (M : ι → (A → ℝ) → ℝ) (P : (ι → A) → ℝ) : ℝ :=
  ∑ i, 𝔼 x, M i (fun a => P (Function.update x i a))

def Exposed (R : ι → A → D → A → D → Prop) (T : Finset ι)
    (G : (ι → A) → (ι → D) → ℝ) : Prop :=
  ∀ i, i ∉ T → ∀ x d a u b v, R i a u b v →
    G (Function.update x i a) (Function.update d i u) =
      G (Function.update x i b) (Function.update d i v)

def bad (T : B → Finset ι) (G : B → (ι → A) → (ι → D) → ℝ)
    (i : ι) (x : ι → A) (d : ι → D) : ℝ :=
  ∑ b ∈ univ.filter (fun b => i ∈ T b), G b x d


omit [Fintype A] [Nonempty A] in
lemma residuals (G : (ι → A) → (ι → D) → ℝ) (x : ι → A) :
    (∑ i, 𝔼 u, (slice G i x u - base G x)^2) ≤ 𝔼 d, G x d ^ 2 := by
  have single (i : ι) (d : ι → D) :
      Coord (G x) {i} d = slice G i x (d i) - base G x := by
    have empty (y : ι → D) : mix ∅ d y = y := by
      funext k
      simp [mix]
    have one (y : ι → D) : mix {i} d y = Function.update y i (d i) := by
      funext k
      by_cases h : k = i
      · subst k
        simp [mix]
      simp [mix, h]
    have e : Coord (G x) {i} d = pin {i} (G x) d - pin ∅ (G x) d := by
      simpa using UFans.co_ins (i := i) (S := ∅) (by simp) (G x) d
    rw [e]
    simp only [pin, empty, one, slice, base]
  have avg (i : ι) : (𝔼 d, Coord (G x) {i} d ^ 2) =
      𝔼 u, (slice G i x u - base G x)^2 := by
    rw [← UFans.avupd i (fun d => Coord (G x) {i} d ^ 2)]
    simp only [single, Function.update_self, Fintype.expect_const]
  calc
    _ = ∑ S ∈ (univ : Finset ι).image (fun i => ({i} : Finset ι)),
        𝔼 d, Coord (G x) S d ^ 2 := by
      rw [sum_image Finset.singleton_injective.injOn]
      exact sum_congr rfl fun i _ => (avg i).symm
    _ ≤ ∑ S, 𝔼 d, Coord (G x) S d ^ 2 := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        expect_nonneg fun _ _ => sq_nonneg _
    _ = _ := UFans.parseval (G x)

omit [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] in
lemma bad_sum {N : ℕ} (T : B → Finset ι) (G : B → (ι → A) → (ι → D) → ℝ)
    (nt : ∀ b, (T b).card ≤ N) (pos : ∀ b x d, 0 ≤ G b x d) (x : ι → A) (d : ι → D) :
    (∑ i, bad T G i x d ^ 2) ≤ N * (∑ b, G b x d)^2 := by
  let C := ∑ b, G b x d
  have hc : 0 ≤ C := sum_nonneg fun b _ => pos b x d
  have bound (i : ι) : bad T G i x d ≤ C :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => pos b x d
  have tally : (∑ i, bad T G i x d) ≤ (N : ℝ) * C := by
    simp only [bad, sum_filter, C]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun b _ => ?_
    have e : univ.filter (fun i => i ∈ T b) = T b := by ext i; simp
    rw [← sum_filter, e, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (nt b)) (pos b x d)
  calc
    _ ≤ ∑ i, bad T G i x d * C := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (bound i) (sum_nonneg fun b _ => pos b x d)
    _ = (∑ i, bad T G i x d) * C := by rw [sum_mul]
    _ ≤ (N : ℝ) * C * C := mul_le_mul_of_nonneg_right tally hc
    _ = _ := by rw [mul_assoc, sq]

omit [Fintype A] [Nonempty A] [Nonempty D] in
lemma bad_live (R : ι → A → D → A → D → Prop) (T : B → Finset ι)
    (G : B → (ι → A) → (ι → D) → ℝ) (exp : ∀ b, Exposed R (T b) (G b))
    (i : ι) (x : ι → A) (a : A) (u : D) (b : A) (v : D) (h : R i a u b v) :
    let F := fun x d => ∑ z, G z x d
    slice F i (Function.update x i a) u - slice (bad T G i) i (Function.update x i a) u =
      slice F i (Function.update x i b) v - slice (bad T G i) i (Function.update x i b) v := by
  dsimp only [slice, bad]
  rw [← expect_sub_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun d _ => ?_
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : i ∈ T z
  · simp only [if_pos hz, sub_self]
  simp only [if_neg hz, sub_zero]
  exact exp z i hz x d a u b v h


lemma single_loss {M : ι → (A → ℝ) → ℝ} {R : ι → A → D → A → D → Prop}
    (sep : Separates M R) (T : B → Finset ι) (G : B → (ι → A) → (ι → D) → ℝ)
    (exp : ∀ b, Exposed R (T b) (G b)) (i : ι) :
    let F := fun x d => ∑ z, G z x d
    (𝔼 x, M i (fun a => base F (Function.update x i a))) ≤
      2 * (𝔼 x, 𝔼 u, (slice F i x u - base F x)^2) + 2 * (𝔼 x, 𝔼 d, bad T G i x d ^ 2) := by
  intro F
  let Q (x) (u) := slice F i x u - slice (bad T G i) i x u
  have st (x : ι → A) := sep i (fun a => base F (Function.update x i a))
    (fun a u => Q (Function.update x i a) u) (fun _ _ _ _ => bad_live R T G exp i x _ _ _ _)
  refine (expect_le_expect (s := univ) fun x _ => st x).trans ?_
  rw [avupd i (fun x => 𝔼 u, (base F x - Q x u)^2)]
  simp only [mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have j : (𝔼 u, slice (bad T G i) i x u ^ 2) ≤ 𝔼 d, bad T G i x d ^ 2 := by
    have aux := avupd i (fun d => bad T G i x d ^ 2)
    rw [expect_comm] at aux
    exact (expect_le_expect fun u _ => jensen (fun d => bad T G i x (Function.update d i u))).trans
      aux.le
  calc
    _ ≤ 𝔼 u, (2 * (slice F i x u - base F x)^2 + 2 * slice (bad T G i) i x u ^ 2) := by
      refine expect_le_expect fun u _ => ?_
      unfold Q
      nlinarith only [sq_nonneg (slice F i x u - base F x + slice (bad T G i) i x u)]
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left j (by norm_num))

lemma total_loss {M : ι → (A → ℝ) → ℝ} {R : ι → A → D → A → D → Prop}
    (sep : Separates M R) {N : ℕ} (T : B → Finset ι) (G : B → (ι → A) → (ι → D) → ℝ)
    (nt : ∀ b, (T b).card ≤ N) (pos : ∀ b x d, 0 ≤ G b x d)
    (exp : ∀ b, Exposed R (T b) (G b)) :
    budget M (base (fun x d => ∑ b, G b x d)) ≤
      2 * (1+(N:ℝ)) * (𝔼 x, 𝔼 d, (∑ b, G b x d)^2) := by
  let F := fun x d => ∑ b, G b x d
  refine (sum_le_sum fun i _ => single_loss sep T G exp i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm, ← expect_sum_comm
    (f := fun x i => 𝔼 d, bad T G i x d ^ 2)]
  have a := expect_le_expect (s := univ) fun x _ => residuals F x
  have b := expect_le_expect (s := univ) fun x _ => expect_le_expect (s := univ)
    fun d _ => bad_sum T G nt pos x d
  simp only [expect_sum_comm, ← mul_expect] at b
  rw [expect_sum_comm] at a
  simp only [expect_sum_comm,F] at *
  linarith only [a,b]

end
end ULatent

open scoped BigOperators

theorem ulam_conditional_input_budget {ι A D B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] [Fintype B]
    {M : ι → (A → ℝ) → ℝ} {R : ι → A → D → A → D → Prop}
    (sep : ULatent.Separates M R) {N : ℕ} (T : B → Finset ι) (G : B → (ι → A) → (ι → D) → ℝ)
    (nt : ∀ b, (T b).card ≤ N) (pos : ∀ b x d, 0 ≤ G b x d)
    (exp : ∀ b, ULatent.Exposed R (T b) (G b)) :
    ULatent.budget M (ULatent.base (fun x d => ∑ b, G b x d)) ≤
      2 * (1+(N:ℝ)) * (𝔼 x, 𝔼 d, (∑ b, G b x d)^2) := by
  exact ULatent.total_loss sep T G nt pos exp
