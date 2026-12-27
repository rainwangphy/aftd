import AFTD.Prelude

/-!
# bonsai_spine_jet_injective

Topic: combinatorics   Node: baa8212af2ba

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. First nonzero variation of the ordered side expression along a path.

Let S be a nondecreasing sequence of natural numbers with a strict final increase at h, and K a sequence of integer polynomials such that each increment through h has degree at most the corresponding increment of S and K_i(1)=0 for 1≤i≤h. If the sum of X^(i+S_i)K_i for 1≤i≤h, with the terms i<h additionally multiplied by 1−X, vanishes, then every K_i with 1≤i≤h vanishes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiSideJet
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 500000

lemma degree_one : (1 - X : ℤ[X]).natDegree = 1 := by
  rw [← neg_sub X 1, natDegree_neg]
  simpa using natDegree_X_sub_C (1:ℤ)

lemma degree_pos {P : ℤ[X]} (hp : P ≠ 0) (hz : P.eval 1 = 0) :
    0 < P.natDegree := by
  by_contra! e
  have h := eq_C_of_natDegree_le_zero e
  rw [h, eval_C] at hz
  exact hp (h.trans (by rw [hz,map_zero]))

def part (h : ℕ) (S : ℕ → ℕ) (K : ℕ → ℤ[X]) (i : ℕ) :=
  X^(i+S i) * K i * (if i=h then 1 else 1-X)

lemma part_deg {h i : ℕ} {S : ℕ → ℕ} {K : ℕ → ℤ[X]} (ne : K i ≠ 0) :
    (part h S K i).natDegree =
      (K i).natDegree + (i+S i) + (if i=h then 0 else 1) := by
  have p : (X^(i+S i) * K i : ℤ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) ne
  have b : (1-X : ℤ[X]) ≠ 0 := by
    intro z
    have t := degree_one
    rw [z,natDegree_zero] at t
    omega
  unfold part
  by_cases e : i=h
  · rw [if_pos e, if_pos e, mul_one, add_zero, natDegree_X_pow_mul _ ne]
  rw [if_neg e, if_neg e, natDegree_mul p b, degree_one, natDegree_X_pow_mul _ ne]

lemma span {S : ℕ → ℕ} {K : ℕ → ℤ[X]} {r i : ℕ}
    (sm : Monotone S) (hi : i ≤ r)
    (bnd : ∀ j < r, (K (j+1) - K j).natDegree ≤ S (j+1)-S j) :
    (K i).natDegree ≤ max (K r).natDegree (S r - S i) := by
  induction r, hi using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ r ir ih =>
    have g := ih (fun j e => bnd j (by omega))
    have b := bnd r (by omega)
    have d : (K r).natDegree ≤ max (K (r+1)).natDegree (K (r+1) - K r).natDegree := by
      simpa only [sub_sub_cancel] using natDegree_sub_le (K (r+1)) (K (r+1) - K r)
    have wir := sm ir
    have rs : S r ≤ S (r+1) := sm (Nat.le_succ r)
    omega

end
end BonsaiSideJet

open Finset Polynomial BonsaiSideJet in
theorem bonsai_spine_jet_injective (h : ℕ) (S : ℕ → ℕ) (K : ℕ → ℤ[X])
    (sm : Monotone S) (last : S (h-1) < S h)
    (bnd : ∀ j < h, (K (j+1) - K j).natDegree ≤ S (j+1)-S j)
    (van : ∀ i ∈ Icc 1 h, (K i).eval 1 = 0)
    (eq : (∑ i ∈ Icc 1 h, X^(i+S i) * K i * (if i=h then 1 else 1-X)) = 0) :
    ∀ i ∈ Icc 1 h, K i = 0 := by
  classical
  intro u hu
  by_contra nu
  let F := (Icc 1 h).filter fun i => K i ≠ 0
  have g : F.Nonempty := ⟨u, mem_filter.mpr ⟨hu,nu⟩⟩
  let r := F.max' g
  have mem : r ∈ F := max'_mem _ _
  have ⟨hr,ne⟩ := mem_filter.mp mem
  have b := degree_pos ne (van r hr)
  have rh := (mem_Icc.mp hr).2
  let k := (part h S K r).natDegree
  have lin : (∑ i ∈ Icc 1 h, (part h S K i).coeff k) = 0 := by
    change (∑ i ∈ Icc 1 h, part h S K i) = 0 at eq
    rw [← finsetSum_coeff, eq, coeff_zero]
  have kb : (part h S K r).natDegree = (K r).natDegree + (r+S r) +
      (if r=h then 0 else 1) := part_deg ne
  have pos : (part h S K r) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at kb
    omega
  rw [sum_eq_single_of_mem r hr] at lin
  · exact (leadingCoeff_ne_zero.mpr pos) lin
  intro i hi ir
  by_cases z : K i = 0
  · simp [part,z]
  have f : i ∈ F := mem_filter.mpr ⟨hi,z⟩
  have lt : i < r := lt_of_le_of_ne (le_max' F i f) ir
  have d := span (K := K) sm lt.le (fun j hj => bnd j (by omega))
  apply coeff_eq_zero_of_natDegree_lt
  unfold k
  rw [part_deg z, kb]
  have g' := sm lt.le
  have q : r=h → S i < S r := by
    intro t
    rw [t]
    have := sm (show i ≤ h-1 by omega)
    omega
  split_ifs <;> omega
