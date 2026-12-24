import AFTD.Prelude

/-!
# condorcet_rank_branch_clock_tail

Topic: social_choice   Node: 0f1c84a794b1

Provenance: helper lemma. OP-4157, IN-2704. Independent tests of competing clocks on shared diagrams. See state/campaigns/condorcet_four_tools/branch_clock.md and AFTD tool condorcet_branch_clock.

Consider tags with a pair of colors and a count, on a ranked acyclic graph of outdegree at most four. Let E be a positive normalized linear expectation. On any edge x to y where both colors match, the count at x is at least the count at y plus one if the primary color occurs more than once among the children, capped at B. Suppose that against any nonnegative test on the earlier tags, the chance of a pair match on this edge is bounded by r divided by the degree, times the primary multiplicity if this required count is below B, and without that factor otherwise. For r nonnegative, the probability of a path of n edges of matching pairs starting at a specified vertex is at most 4^B times r^n.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
noncomputable section
namespace EchoPath

structure Tag where
  key : ℕ × ℕ
  count : ℕ
  deriving DecidableEq

variable {X Ω : Type}

def multiplicity (C : X → Finset X) (T : Ω → X → Tag) (x y : X) (ω : Ω) :=
  ((C x).filter fun z => (T ω z).key.1 = (T ω y).key.1).card

def level (C : X → Finset X) (T : Ω → X → Tag) (B : ℕ) (x y : X) (ω : Ω) :=
  min B ((T ω y).count + if 1 < multiplicity C T x y ω then 1 else 0)

def factor (C : X → Finset X) (T : Ω → X → Tag) (B : ℕ) (x y : X) (ω : Ω) : ℝ :=
  if level C T B x y ω = B then 1 else (multiplicity C T x y ω : ℝ)

def past (R : X → ℕ) (T : Ω → X → Tag) (x : X) (ω ν : Ω) :=
  ∀ z, R z < R x → T ω z = T ν z

def path (C : X → Finset X) (T : Ω → X → Tag) : ℕ → X → Ω → Prop
  | 0, _, _ => True
  | n+1, x, ω => ∃ y ∈ C x, (T ω x).key = (T ω y).key ∧ path C T n y ω

open scoped Classical in
def test (C : X → Finset X) (T : Ω → X → Tag) (B n : ℕ) (x y : X) (ω : Ω) : ℝ :=
  if path C T n y ω then (4:ℝ)^(B-level C T B x y ω) else 0

open scoped Classical in
def value (C : X → Finset X) (T : Ω → X → Tag) (B n : ℕ) (x : X) (ω : Ω) : ℝ :=
  if path C T n x ω then (4:ℝ)^(B-(T ω x).count) else 0

structure Valid (C : X → Finset X) (R : X → ℕ) (T : Ω → X → Tag) (B : ℕ) (r : ℝ)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) : Prop where
  norm : E (fun _ => 1) = 1
  mono : ∀ f g, (∀ ω, f ω ≤ g ω) → E f ≤ E g
  degree : ∀ x, (C x).card ≤ 4
  dag : ∀ x, ∀ y ∈ C x, R y < R x
  bump : ∀ x, ∀ y ∈ C x, ∀ ω, (T ω x).key = (T ω y).key →
    level C T B x y ω ≤ (T ω x).count
  copy : ∀ x, ∀ y ∈ C x, ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) →
    (∀ ω ν, past R T x ω ν → f ω = f ν) →
    E (fun ω => if (T ω x).key = (T ω y).key then f ω else 0) ≤
      (r / (C x).card) * E (fun ω => f ω * factor C T B x y ω)

variable {C : X → Finset X} {T : Ω → X → Tag} {R : X → ℕ} {B : ℕ} {r : ℝ}
    {E : (Ω → ℝ) →ₗ[ℝ] ℝ} (D : Valid C R T B r E)
include D

lemma meas {x y : X} (hy : R y < R x) {ω ν : Ω} (h : past R T x ω ν) (n : ℕ) :
    path C T n y ω ↔ path C T n y ν := by
  induction n generalizing y with
  | zero => simp [path]
  | succ n ih =>
    simp only [path,h y hy]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    have lv := lt_trans (D.dag y v hv) hy
    rw [h v lv,ih lv]

lemma test_meas {x y : X} (hy : y ∈ C x) (n : ℕ) (ω ν : Ω) (h : past R T x ω ν) :
    test C T B n x y ω = test C T B n x y ν := by
  have lt := D.dag x y hy
  have eq : multiplicity C T x y ω = multiplicity C T x y ν := by
    unfold multiplicity
    congr 1
    exact filter_congr (fun z hz => by rw [h z (D.dag x z hz),h y lt])
  simp only [test,level,eq,h y lt]
  have ep := meas D lt h n
  split_ifs <;> first | rfl | tauto

lemma price (x y : X) (n : ℕ) (ω : Ω) :
    test C T B n x y ω * factor C T B x y ω ≤ value C T B n y ω := by
  classical
  unfold test factor value
  by_cases a : path C T n y ω
  · simp only [if_pos a]
    split_ifs with b
    · rw [b,Nat.sub_self,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
    · have s : level C T B x y ω = (T ω y).count +
            if 1 < multiplicity C T x y ω then 1 else 0 := by
        unfold level at *
        omega
      by_cases k : 1 < multiplicity C T x y ω
      · have u : (multiplicity C T x y ω : ℝ) ≤ 4 := by
          exact_mod_cast (show multiplicity C T x y ω ≤ 4 from
            le_trans (card_filter_le _ _) (D.degree x))
        have e : B - (T ω y).count = (B - level C T B x y ω) + 1 := by
          have z : level C T B x y ω ≤ B := min_le_left _ _
          rw [if_pos k] at s
          omega
        rw [e,pow_succ]
        exact mul_le_mul_of_nonneg_left u (by positivity)
      · rw [if_neg k,add_zero] at s
        rw [s]
        exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast le_of_not_gt k)
  · simp [a]

lemma step (x : X) (n : ℕ) :
    E (value C T B (n+1) x) ≤
      ∑ y ∈ C x, E (fun ω => if (T ω x).key = (T ω y).key then test C T B n x y ω else 0) := by
  classical
  let F (y : X) (ω : Ω) := if (T ω x).key = (T ω y).key then test C T B n x y ω else 0
  change _ ≤ ∑ y ∈ C x, E (F y)
  rw [← map_sum]
  apply D.mono
  intro ω
  rw [Finset.sum_apply]
  have nonneg (y : X) (_ : y ∈ C x) : 0 ≤ F y ω := by
    unfold F test
    split_ifs <;> positivity
  unfold value
  split_ifs with w
  · rw [path] at w
    obtain ⟨y,hy,eq,p⟩ := w
    apply le_trans _ (single_le_sum nonneg hy)
    simp only [F,test,if_pos p,if_pos eq]
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.sub_le_sub_left (D.bump x y hy ω eq) B
  · exact sum_nonneg nonneg

lemma value_bound (hr : 0 ≤ r) (n : ℕ) (x : X) :
    E (value C T B n x) ≤ 4^B * r^n := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mul_one]
    calc
      _ ≤ E ((4:ℝ)^B • (fun _ : Ω => (1:ℝ))) := by
        apply D.mono
        intro ω
        simp only [value,Pi.smul_apply,smul_eq_mul,mul_one]
        rw [if_pos (show path C T 0 x ω by simp [path])]
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.sub_le _ _
      _ = _ := by rw [map_smul,D.norm,smul_eq_mul,mul_one]
  | succ n ih =>
    apply le_trans (step D x n)
    calc
      _ ≤ ∑ _y ∈ C x, r / ((C x).card:ℝ) * (4^B*r^n) := by
        refine sum_le_sum (fun y hy => ?_)
        have nonneg (ω : Ω) : 0 ≤ test C T B n x y ω := by
          unfold test
          split_ifs <;> positivity
        apply le_trans (D.copy x y hy _ nonneg (test_meas D hy n))
        exact mul_le_mul_of_nonneg_left
          ((D.mono _ _ (price D x y n)).trans (ih y)) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,pow_succ]
        by_cases h : (C x).card = 0
        · rw [h,Nat.cast_zero,zero_mul]
          positivity
        · have he : ((C x).card:ℝ) ≠ 0 := by exact_mod_cast h
          apply le_of_eq
          field_simp

end EchoPath

open scoped Classical

theorem condorcet_rank_branch_clock_tail {X Ω : Type}
    {C : X → Finset X} {T : Ω → X → EchoPath.Tag} {R : X → ℕ} {B : ℕ} {r : ℝ}
    {E : (Ω → ℝ) →ₗ[ℝ] ℝ} (D : EchoPath.Valid C R T B r E)
    (hr : 0 ≤ r) (n : ℕ) (x : X) :
    E (fun ω => if EchoPath.path C T n x ω then 1 else 0) ≤ 4^B * r^n := by
  classical
  apply le_trans _ (EchoPath.value_bound D hr n x)
  apply D.mono
  intro ω
  unfold EchoPath.value
  split_ifs
  · exact one_le_pow₀ (by norm_num)
  · exact le_rfl
