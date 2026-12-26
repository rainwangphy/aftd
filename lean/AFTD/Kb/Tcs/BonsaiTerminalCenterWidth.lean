import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalDirectionCenters

/-!
# bonsai_terminal_center_width

Topic: combinatorics   Node: b6e66586f306

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

Let W vanish at Y=1 and have nonzero terms only in total degrees N−L−1 through N−1. If every nonzero integer combination of its Y rows has the same mean X exponent of its support, the width in X is at most 2K whenever L≤K+b+1 and b(b+1)/2≤K.
-/

namespace BonsaiCentroid
open Finset Polynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {W : Table} {j i k r s u b K : ℕ}

lemma excess_bound {T : Finset ℕ} (f : ℕ → ℕ) (small : ∀ k ∈ T, f k ≤ b)
    (inj : ∀ i j, 0 < f i → f i = f j → i = j) :
    ∑ k ∈ T, f k ≤ b*(b+1)/2 := by
  let S := T.filter (fun k => 0 < f k)
  have same : ∑ k ∈ T, f k = ∑ k ∈ S, f k := by
    symm
    exact sum_subset (filter_subset _ _) (fun k hk h => by simp [S,hk] at h; omega)
  have sub : S.image f ⊆ range (b+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (small i (mem_filter.mp hi).1))
  rw [same]
  calc
    _ = ∑ i ∈ S.image f, i := (sum_image (f:=fun k => k)
        (fun i hi j _ e => inj i j (mem_filter.mp hi).2 e)).symm
    _ ≤ ∑ i ∈ range (b+1), i :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [sum_range_id, Nat.add_sub_cancel, mul_comm]

lemma near {S : Finset ℕ} (hj : j ∈ S) (budget : b*(b+1)/2 ≤ K)
    (close : ∀ k ∈ S, k ≤ j + K + b ∧ j ≤ k + K + b) :
    (∑ k ∈ S, k) ≤ S.card * (j+K) ∧
    S.card * j ≤ (∑ k ∈ S, k) + S.card * K := by
  let T := S.erase j
  have c : S.card = T.card + 1 := (card_erase_add_one hj).symm
  have a : (∑ k ∈ S, k) = j + ∑ k ∈ T, k := (add_sum_erase S _ hj).symm
  have high := (excess_bound (T:=T) (b:=b) (fun k => k-(j+K))
      (fun k hk => by have := (close k (mem_of_mem_erase hk)).1; omega)
      (by intros; omega)).trans budget
  have low := (excess_bound (T:=T) (b:=b) (fun k => j-(k+K))
      (fun k hk => by have := (close k (mem_of_mem_erase hk)).2; omega)
      (by intros; omega)).trans budget
  have h : (∑ k ∈ T, k) ≤ ∑ k ∈ T, (j+K+(k-(j+K))) :=
    sum_le_sum fun k _ => by omega
  have l : (∑ _k ∈ T, j) ≤ ∑ k ∈ T, (k+K+(j-(k+K))) :=
    sum_le_sum fun k _ => by omega
  simp only [Finset.sum_add_distrib,sum_const,smul_eq_mul] at h l
  rw [a,c,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul,mul_add]
  omega

def Band (W : Table) (N L : ℕ) : Prop :=
  ∀ ⦃i j⦄, col W i j ≠ 0 → N ≤ i+j+1+L ∧ i+j+1 ≤ N

lemma vertical (eq : W.eval 1 = 0) (h : col W i j ≠ 0) :
    ∃ l, l ≠ i ∧ col W l j ≠ 0 := by
  by_contra! bad
  have a := congrArg (fun p : Polynomial ℤ => p.coeff j) eq
  change (W.eval 1).coeff j = (0 : Polynomial ℤ).coeff j at a
  rw [eval_eq_sum, Polynomial.sum] at a
  simp only [one_pow,mul_one,finsetSum_coeff,coeff_zero] at a
  change ∑ b ∈ W.support, col W b j = 0 at a
  rw [sum_eq_single_of_mem i (member h) (fun l _ hli => bad _ hli)] at a
  exact h a

lemma spread {N L : ℕ} (band : Band W N L) (eq : W.eval 1 = 0)
    (h : col W r j ≠ 0) (hk : k ∈ dir W r j) :
    k+1 ≤ j+L ∧ j+1 ≤ k+L := by
  obtain ⟨l,ne,hl⟩ := vertical eq h
  have a := band h
  have b := band hl
  have c := band (shared h hk h)
  have d := band (shared h hk hl)
  omega

lemma offset {N L : ℕ} (t : tie W) (band : Band W N L) (eq : W.eval 1 = 0)
    (h : col W r j ≠ 0) (budget : b*(b+1)/2 ≤ K) (cut : L ≤ K+b+1) :
    (∑ k ∈ poles W, k) ≤ (poles W).card * (j+K) ∧
    (poles W).card * j ≤ (∑ k ∈ poles W, k) + (poles W).card * K := by
  have m := center t h
  have p := Finset.card_pos.mpr (show (dir W r j).Nonempty from ⟨j,belongs h⟩)
  have a := near (belongs h) budget (fun k hk => by have := spread band eq h hk; omega)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [← m, mul_left_comm (dir W r j).card (poles W).card]
    exact Nat.mul_le_mul_left _ a.1
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [mul_add,← m,mul_left_comm (dir W r j).card,mul_left_comm (dir W r j).card,
      ← mul_add]
    exact Nat.mul_le_mul_left _ a.2
end
end BonsaiCentroid

open BonsaiCentroid in
theorem bonsai_terminal_center_width (W : Polynomial (Polynomial ℤ)) (N L K b : ℕ)
    (band : Band W N L) (eq : W.eval 1 = 0)
    (budget : b*(b+1)/2 ≤ K) (cut : L ≤ K+b+1)
    (t : tie W) : ∀ j ∈ poles W, ∀ k ∈ poles W, j ≤ k + 2*K := by
  intro j hj k hk
  obtain ⟨r,hr⟩ := witness hj
  obtain ⟨s,hs⟩ := witness hk
  have a := (offset t band eq hr budget cut).2
  have c := (offset t band eq hs budget cut).1
  apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr ⟨j,hj⟩)
  rw [two_mul, mul_add, mul_add]
  rw [mul_add] at c
  omega
