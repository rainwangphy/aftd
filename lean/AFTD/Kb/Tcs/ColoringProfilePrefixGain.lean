import AFTD.Prelude

/-!
# coloring_profile_prefix_gain

Topic: information   Node: 38bdae2ce6b5

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Expand the products at the old odds through first order. To change one prefix, the other rows give an antitone multiplier at least one. Compare it with its value at the end of the new prefix. This lets the unchanged weights pay the additive remainder even in the presence of all the other multipliers. Iterate on the rows.

Given nonnegative weights w on Fin n, let width(k) sum w on indices less than k. Each of t rows has old length k i, new length l i, and real parameters 0≤P i≤G i≤Q i and 0≤R i. Suppose G i times width(k i) plus R i is at most Q i times width(l i). In ColoringOffers, the total for lengths l and odds Q is at least offer w k P G R. The offer is the old total at P plus the sum of (G i−P i) times the old weighted prefix price with i omitted and the sum of the R i. Totals multiply the weight at a slot by one plus the corresponding odds for every prefix containing that slot.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringOffers
open Finset
noncomputable section

variable {n t : ℕ} {w : Fin n → ℝ} {k l : Fin t → ℕ}
    {P G Q R : Fin t → ℝ}

def bump (k : ℕ) (p : ℝ) (x : ℕ) : ℝ := if x < k then 1+p else 1

def width (w : Fin n → ℝ) (k : ℕ) := ∑ x, if x.val < k then w x else 0

def total (w : Fin n → ℝ) (k : Fin t → ℕ) (P : Fin t → ℝ) :=
  ∑ x, w x * ∏ i, bump (k i) (P i) x.val

def price (w : Fin n → ℝ) (k : Fin t → ℕ) (P : Fin t → ℝ) (i : Fin t) :=
  ∑ x, if x.val < k i then w x * ∏ a ∈ univ.erase i, bump (k a) (P a) x.val else 0

def offer (w : Fin n → ℝ) (k : Fin t → ℕ) (P : Fin t → ℝ)
    (G R : Fin t → ℝ) :=
  total w k P + ∑ i, ((G i - P i)*price w k P i + R i)

lemma base (k x : ℕ) {p : ℝ} (hp : 0 ≤ p) : 1 ≤ bump k p x := by
  unfold bump
  split <;> linarith

lemma falling (k : ℕ) {p : ℝ} (hp : 0 ≤ p) : Antitone (bump k p) := by
  intro x y xy
  unfold bump
  split_ifs <;> first | omega | linarith

lemma shift {k l : ℕ} {p q r : ℝ} (wn : ∀ x, 0 ≤ w x)
    (pn : 0 ≤ p) (pq : p ≤ q) (rn : 0 ≤ r)
    (cost : p*width w k + r ≤ q*width w l)
    (B : ℕ → ℝ) (unit : ∀ x, 1 ≤ B x) (anti : Antitone B) :
    (∑ x, w x * (B x.val * bump k p x.val)) + r ≤
    ∑ x, w x * (B x.val * bump l q x.val) := by
  have bound (x : Fin n) (_ : x ∈ univ) :
      B l * (q*(if x.val < l then w x else 0) - p*(if x.val < k then w x else 0)) ≤
      w x * (B x.val * bump l q x.val) - w x * (B x.val * bump k p x.val) := by
    have h := wn x
    unfold bump
    by_cases a : x.val < l
    · rw [if_pos a,if_pos a]
      have ge := mul_nonneg h (sub_nonneg.mpr (anti a.le))
      by_cases b : x.val < k
      · rw [if_pos b,if_pos b]
        linarith only [mul_nonneg ge (sub_nonneg.mpr pq)]
      rw [if_neg b,if_neg b]
      linarith only [mul_nonneg ge (pn.trans pq)]
    rw [if_neg a,if_neg a]
    by_cases b : x.val < k
    · rw [if_pos b,if_pos b]
      linarith only [mul_nonneg (mul_nonneg h pn) (sub_nonneg.mpr (anti (not_lt.mp a)))]
    rw [if_neg b,if_neg b]
    linarith only
  have hh := sum_le_sum bound
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at hh
  change B l * (q*width w l - p*width w k) ≤ _ at hh
  have q1 := (le_mul_of_one_le_left rn (unit l)).trans
    (mul_le_mul_of_nonneg_left (show r ≤ q*width w l - p*width w k by linarith)
      (zero_le_one.trans (unit l)))
  linarith only [q1.trans hh]

set_option maxHeartbeats 800000 in
lemma transport (wn : ∀ x, 0 ≤ w x) (gn : ∀ i, 0 ≤ G i) (gq : ∀ i, G i ≤ Q i)
    (rn : ∀ i, 0 ≤ R i) (cost : ∀ i, G i*width w (k i) + R i ≤ Q i*width w (l i))
    (S : Finset (Fin t)) (B : ℕ → ℝ) (unit : ∀ x, 1 ≤ B x) (anti : Antitone B) :
    (∑ x, w x * (B x.val * ∏ i ∈ S, bump (k i) (G i) x.val)) + ∑ i ∈ S, R i ≤
    ∑ x, w x * (B x.val * ∏ i ∈ S, bump (l i) (Q i) x.val) := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i S hi ih =>
    let F (x : ℕ) := B x * ∏ j ∈ S, bump (k j) (G j) x
    have uf (x) : 1 ≤ F x := one_le_mul_of_one_le_of_one_le (unit x)
      (one_le_prod fun j _ => base _ _ (gn j))
    have af : Antitone F := by
      intro x y h
      have p : (∏ j ∈ S, bump (k j) (G j) y) ≤ ∏ j ∈ S, bump (k j) (G j) x :=
        prod_le_prod (fun j _ => zero_le_one.trans (base _ _ (gn j)))
          (fun j _ => falling _ (gn j) h)
      exact mul_le_mul (anti h) p (zero_le_one.trans
        (one_le_prod fun j _ => base _ _ (gn j))) (zero_le_one.trans (unit _))
    let K (x : ℕ) := B x * bump (l i) (Q i) x
    have qn := (gn i).trans (gq i)
    have uk (x) : 1 ≤ K x := one_le_mul_of_one_le_of_one_le (unit x) (base _ _ qn)
    have ak : Antitone K := fun x y h => mul_le_mul (anti h) (falling _ qn h)
      (zero_le_one.trans (base _ _ qn)) (zero_le_one.trans (unit _))
    have a := shift wn (gn i) (gq i) (rn i) (cost i) F uf af
    have b := ih K uk ak
    simp only [prod_insert hi,sum_insert hi,← add_assoc]
    have first (x : ℕ) : B x * (bump (k i) (G i) x * ∏ j ∈ S, bump (k j) (G j) x) =
        F x * bump (k i) (G i) x := by dsimp [F]; ring
    have mid (x : ℕ) : F x * bump (l i) (Q i) x =
        K x * ∏ j ∈ S, bump (k j) (G j) x := by dsimp [F,K]; ring
    have last (x : ℕ) : B x * (bump (l i) (Q i) x * ∏ j ∈ S, bump (l j) (Q j) x) =
        K x * ∏ j ∈ S, bump (l j) (Q j) x := by dsimp [K]; ring
    simp only [first,last]
    simp only [mid] at a
    exact (add_le_add a le_rfl).trans b

lemma tangent (a b : Fin t → ℝ) (ap : ∀ i, 0 < a i) (ab : ∀ i, a i ≤ b i) :
    (∏ i, a i) + ∑ i, (b i - a i) * (∏ j ∈ univ.erase i, a j) ≤ ∏ i, b i := by
  let x (i) := (b i - a i) / a i
  have nn (i) : 0 ≤ x i := div_nonneg (sub_nonneg.mpr (ab i)) (ap i).le
  have z (S : Finset (Fin t)) : 1 + ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 + x i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,prod_insert hi]
      have n := sum_nonneg (s := S) fun j _ => nn j
      linarith only [ih,mul_nonneg n (nn i),mul_le_mul_of_nonneg_left ih (nn i)]
  have l := mul_le_mul_of_nonneg_right (z univ) (prod_pos (s := univ) fun i _ => ap i).le
  rw [add_mul,one_mul,sum_mul,← prod_mul_distrib] at l
  have p (i) (_ : i ∈ univ) : (1 + x i)*a i = b i := by
    unfold x
    rw [add_mul,one_mul,div_mul_cancel₀ _ (ap i).ne']
    ring
  have q (i) (_ : i ∈ univ) :
      x i * (∏ j, a j) = (b i - a i) * (∏ j ∈ univ.erase i, a j) := by
    unfold x
    rw [← mul_prod_erase univ a (mem_univ i),← mul_assoc,div_mul_cancel₀ _ (ap i).ne']
  rwa [sum_congr rfl q,prod_congr rfl p] at l

lemma basic (wn : ∀ x, 0 ≤ w x) (k : Fin t → ℕ) (pn : ∀ i, 0 ≤ P i)
    (pg : ∀ i, P i ≤ G i) :
    total w k P + ∑ i, (G i-P i)*price w k P i ≤ total w k G := by
  have point (x : Fin n) (_ : x ∈ univ) :
      w x * (∏ i, bump (k i) (P i) x.val) +
        ∑ i, (G i - P i)*(if x.val < k i then w x * ∏ a ∈ univ.erase i, bump (k a) (P a) x.val else 0)
        ≤ w x * ∏ i, bump (k i) (G i) x.val := by
    have r := tangent (fun i => bump (k i) (P i) x.val) (fun i => bump (k i) (G i) x.val)
      (fun i => zero_lt_one.trans_le (base _ _ (pn i))) (fun i => by
        unfold bump
        split
        · exact add_le_add le_rfl (pg i)
        · exact le_rfl)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r (wn x))
    rw [mul_add,mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    unfold bump
    by_cases h : x.val < k i <;> simp only [h, if_true, if_false] <;> exact le_of_eq (by ring)
  have all := sum_le_sum point
  rw [sum_add_distrib,sum_comm] at all
  unfold total price
  simp only [mul_sum]
  exact all

end
end ColoringOffers

open Finset ColoringOffers in
theorem coloring_profile_prefix_gain {n t : ℕ} {w : Fin n → ℝ} {k l : Fin t → ℕ}
    {P G Q R : Fin t → ℝ} (wn : ∀ x, 0 ≤ w x)
    (pn : ∀ i, 0 ≤ P i) (pg : ∀ i, P i ≤ G i) (gq : ∀ i, G i ≤ Q i)
    (rn : ∀ i, 0 ≤ R i) (cost : ∀ i, G i*width w (k i) + R i ≤ Q i*width w (l i)) :
    offer w k P G R ≤ total w l Q := by
  have a := basic wn k pn pg
  have b := transport wn (fun i => (pn i).trans (pg i)) gq rn cost univ (fun _ => 1)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl)
  simp only [one_mul] at b
  rw [offer,sum_add_distrib,← add_assoc]
  exact (add_le_add a le_rfl).trans b
