import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_local_resampling_walk

Topic: combinatorics   Node: ef983b52b7c2

Provenance: helper lemma. IN-3959, OP-4544. Toward ulam_three_bounded_cover via ulam_three_regular_slices. Finite product argument in state/campaigns/ulam_anticode_conjecture/resampling.md, replacing the pass of sweep.md. Uses the orthogonal decomposition of ulam_trace_fourth and ulam_cell_smoothing. Compare arXiv:2307.01356 for the related global hypercontractivity problem.

On a uniform finite product take nonempty blocks of at most d coordinates with [0,1]-valued weights depending only on the respective blocks. Let 0<t≤1. Assume the expected weights touching any coordinate sum to at most t². After fixing any nonempty set of coordinates, the conditional expected weights on blocks strictly containing that set must also sum to at most t². The positive generator L resamples one block with rate equal to the sum of its old and proposed weights. On a support S write M_S for the sum of weights of all blocks contained in S. For b≥0 with 2b times the number of blocks at most one and n a natural number, put g=(I−bL)^n f. This preserves the mean, contracts L² and preserves the unit interval. For any nonnegative integer r the sum over |S|≤r of the squared L² distances between the S component of g and (1−bM_S)^n times the S component of f is at most C(r,d)(nbt)² times the squared L² norm of f. Here C(r,d) = 8(3·2^(r+2d))²+2·16^r.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]


variable {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {d r : ℕ} {a t : ℝ}


variable {b : ℝ}

def update (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ)
    (f : (ι → A) → ℝ) (x : ι → A) := f x - b * gen B c f x

/-- The function after n applications of the same reversible transition. -/
def walk (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ)
    (f : (ι → A) → ℝ) : ℕ → (ι → A) → ℝ
  | 0 => f
  | n+1 => update B c b (walk B c b f n)

omit [Nonempty A] in
lemma update_mean (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (b : ℝ) (f : (ι → A) → ℝ) : (𝔼 x, update B c b f x) = 𝔼 x, f x := by
  have h : Clean ∅ (fun _ : ι → A => (1 : ℝ)) :=
    ⟨fun _ _ => rfl, fun i hi => False.elim (notMem_empty i hi)⟩
  have h0 (T : Finset ι) : (𝔼 x, gen_part c T f x) = 0 := by
    simpa using (gen_disjoint (T := T) (f := f) c h (by simp [touches]))
  change (𝔼 x, (f x - b * (∑ T ∈ B, gen_part c T f x))) = _
  simp only [expect_sub_distrib, ← mul_expect, expect_sum_comm, h0, sum_const_zero, mul_zero,
    sub_zero]

omit [Nonempty A] in
lemma walk_mean (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (b : ℝ) (f : (ι → A) → ℝ) (n : ℕ) : (𝔼 x, walk B c b f n x) = 𝔼 x, f x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [walk, update_mean] using (update_mean B c b (walk B c b f n)).trans ih

lemma update_const (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    {f : (ι → A) → ℝ} {m : ℝ} (hf : ∀ x, m ≤ f x) (x : ι → A) :
    m ≤ update B c b f x := by
  have hh : gen B c f x ≤ B.card * (2*(f x-m)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun T ht => ?_
    rw [← Fintype.expect_const (ι := ι → A) (2*(f x-m))]
    refine expect_le_expect fun y _ => ?_
    have c0 := (hc T ht).2.1
    apply mul_le_mul_of_nonneg_left (sub_le_sub_left (hf _) _) (add_nonneg (c0 _).1 (c0 _).1)
      |>.trans
    exact mul_le_mul_of_nonneg_right (by linarith only [(c0 x).2, (c0 (mix T y x)).2])
      (sub_nonneg.mpr (hf x))
  unfold update
  linarith only [mul_le_mul_of_nonneg_left hh hb, mul_le_mul_of_nonneg_right hb'
    (sub_nonneg.mpr (hf x))]

lemma walk_range (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    {f : (ι → A) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (x : ι → A) :
    0 ≤ walk B c b f n x ∧ walk B c b f n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [walk]
    refine ⟨update_const hc hb hb' (fun x => (ih x).1) x, ?_⟩
    have h := update_const hc hb hb' (f := fun z => - walk B c b f n z)
      (m := -1) (fun z => neg_le_neg (ih z).2) x
    have hn : update B c b (fun z => - walk B c b f n z) x =
        - update B c b (walk B c b f n) x := by
      simp only [update,gen,show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring, mul_neg, expect_neg_distrib, sum_neg_distrib]
    rw [hn] at h
    exact neg_le_neg_iff.mp h

lemma update_square (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    (f : (ι → A) → ℝ) (x : ι → A) :
    update B c b f x ^ 2 ≤ update B c b (fun y => f y ^ 2) x := by
  let m := update B c b f x
  have h := update_const hc hb hb' (f := fun y => f y ^ 2 - 2*m*f y)
    (m := -(m^2)) (fun y => by nlinarith only [sq_nonneg (m-f y)]) x
  have eq : update B c b (fun y => f y ^ 2 - 2*m*f y) x =
      update B c b (fun y => f y ^ 2) x - 2*m*update B c b f x := by
    unfold update gen
    simp only [mul_sub, Finset.expect_sub_distrib, Finset.sum_sub_distrib]
    simp only [show ∀ a x : ℝ, a * (2*m*x) = 2*m*(a*x) from fun a x => by ring, ← mul_expect, ← mul_sum]
    ring
  rw [eq] at h
  unfold m at h
  linarith

lemma walk_square (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    (f : (ι → A) → ℝ) (n : ℕ) :
    (𝔼 x, walk B c b f n x ^ 2) ≤ 𝔼 x, f x ^ 2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk]
    exact (expect_le_expect fun x _ => update_square hc hb hb' _ x).trans
      ((update_mean B c b _).le.trans ih)

omit [Nonempty A] in
lemma coord_update (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (b : ℝ) (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :
    Coord (update B c b f) S x = Coord f S x - b * Coord (gen B c f) S x := by
  unfold Coord pin update
  simp only [expect_sub_distrib, ← mul_expect, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype ι] [Fintype A] [Nonempty A] in
lemma factor (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    (S : Finset ι) (x : ι → A) :
    0 ≤ 1 - b * mask B c S x ∧ 1 - b * mask B c S x ≤ 1 := by
  have hp : 0 ≤ mask B c S x := sum_nonneg fun T ht =>
    ((hc T (mem_filter.mp ht).1).2.1 _).1
  have hu : mask B c S x ≤ B.card := by
    refine (sum_le_card_nsmul _ _ 1 (fun T ht => ((hc T (mem_filter.mp ht).1).2.1 x).2)).trans ?_
    simpa using (Nat.cast_le.mpr (card_filter_le B (fun T => T ⊆ S)) :
      ((B.filter (fun T => T ⊆ S)).card : ℝ) ≤ B.card)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hu hb, hb', mul_nonneg hb hp]
  exact sub_le_self _ (mul_nonneg hb hp)

def diff (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ)
    (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) (n : ℕ) :=
  Coord (walk B c b f n) S x - (1 - b * mask B c S x)^n * Coord f S x

omit [Nonempty A] in
lemma diff_step (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ)
    (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) (n : ℕ) :
    diff B c b f S x (n+1) =
    (1-b*mask B c S x)*diff B c b f S x n -
      b*(Coord (gen B c (walk B c b f n)) S x - mask B c S x * Coord (walk B c b f n) S x) := by
  unfold diff
  rw [walk, coord_update, pow_succ]
  ring


omit [Nonempty A] in
lemma diff_sq (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) (n : ℕ) :
    diff B c b f S x n ^ 2 ≤ (n:ℝ) * b^2 * ∑ j ∈ range n,
      (Coord (gen B c (walk B c b f j)) S x - mask B c S x * Coord (walk B c b f j) S x)^2 := by
  let a := 1-b*mask B c S x
  let y := fun j => Coord (gen B c (walk B c b f j)) S x -
    mask B c S x * Coord (walk B c b f j) S x
  have aux (m : ℕ) : diff B c b f S x m =
      ∑ j ∈ range m, -(b * (a^(m-1-j) * y j)) := by
    induction m with
    | zero => simp [diff, walk]
    | succ m ih =>
      rw [diff_step, ih, mul_sum, sum_range_succ]
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, one_mul, sub_eq_add_neg]
      congr 1
      apply sum_congr rfl
      intro j hj
      have lt := mem_range.mp hj
      rw [show m-j = m-1-j+1 by omega, pow_succ]
      unfold a
      ring
  have hs := factor hc hb hb' S x
  rw [aux n]
  calc
    _ ≤ ((range n).card:ℝ) * ∑ j ∈ range n, (-(b * (a^(n-1-j) * y j)))^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [card_range, mul_assoc, mul_sum (range n) _ (b^2)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      apply sum_le_sum
      intro j _
      rw [neg_sq, mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
        (pow_nonneg hs.1 _) (pow_le_one₀ hs.1 hs.2))


lemma walk_approx (hc : Local B c) (hl : Load B c d (t^2))
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    (r : ℕ) (f : (ι → A) → ℝ) (n : ℕ) :
    (∑ S ∈ layer ι r, 𝔼 x, diff B c b f S x n ^ 2) ≤
      ((n:ℝ)*b*t)^2 * price r d * (𝔼 x, f x ^ 2) := by
  refine le_trans (sum_le_sum fun S _ => expect_le_expect fun x _ => diff_sq hc hb hb' f S x n) ?_
  simp only [← mul_expect, expect_sum_comm, ← mul_sum]
  rw [sum_comm]
  have hp : 0 ≤ price r d := by unfold price; positivity
  have h (j : ℕ) (_ : j ∈ range n) := (ulam_local_resampling_generator hc hl ht ht' r (walk B c b f j)).trans
    (mul_le_mul_of_nonneg_left (walk_square hc hb hb' f j) (mul_nonneg hp (sq_nonneg t)))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity : 0 ≤ (n:ℝ)*b^2)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)


end
end UFilter

open scoped BigOperators

theorem ulam_local_resampling_walk {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {d : ℕ} {b t : ℝ}
    (hc : UFilter.Local B c) (hl : UFilter.Load B c d (t^2)) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (r : ℕ) (f : (ι → A) → ℝ) (n : ℕ) :
    let g := UFilter.walk B c b f n
    (𝔼 x, g x) = (𝔼 x, f x) ∧ (𝔼 x, g x ^ 2) ≤ (𝔼 x, f x ^ 2) ∧
    ((∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    (∑ S ∈ UFilter.layer ι r, 𝔼 x, (UFans.Coord g S x -
        (1-b*UFilter.mask B c S x)^n * UFans.Coord f S x)^2) ≤
      ((n:ℝ)*b*t)^2 * UFilter.price r d * (𝔼 x, f x ^ 2) := by
  exact ⟨UFilter.walk_mean _ _ _ _ _, UFilter.walk_square hc hb hb' f n,
    fun hf => UFilter.walk_range hc hb hb' hf n,
    UFilter.walk_approx hc hl ht ht' hb hb' r f n⟩
