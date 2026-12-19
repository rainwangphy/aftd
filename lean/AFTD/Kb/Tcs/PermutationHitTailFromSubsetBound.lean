import AFTD.Prelude

/-!
# permutation_hit_tail_from_subset_bound

Topic: graphs   Node: fc0555b770a5

Provenance: helper lemma. Helper for the lower bound in OP-4039, proposed here after the existence theorem in arXiv:2612.24444, Theorem 1.12.

Let A be a finite set of permutations of a finite type and D,T subsets of the type. Suppose that for each subset of size a at most |A| times p^a permutations in A map that subset into T. For p nonnegative and u positive, at most |A| times (1+u)^|D| times p^a divided by u^a permutations in A send at least a points of D into T.
-/

open Finset
namespace BisectionTail

variable {α : Type} [Fintype α] [DecidableEq α]
def event (A : Finset (Equiv.Perm α)) (D T : Finset α) (a : ℕ) :=
  A.filter fun σ => a ≤ (D.filter fun i => σ i ∈ T).card

lemma cover {A : Finset (Equiv.Perm α)} {D T : Finset α} {a : ℕ} :
    event A D T a ⊆ (D.powersetCard a).biUnion
      (fun S => A.filter fun σ => ∀ b ∈ S, σ b ∈ T) := by
  intro σ h
  obtain ⟨hσ,ha⟩ := mem_filter.mp h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq ha
  exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _),hs⟩,
    mem_filter.mpr ⟨hσ,fun b hb => (mem_filter.mp (hS hb)).2⟩⟩

end BisectionTail

open BisectionTail in
theorem permutation_hit_tail_from_subset_bound
    {α : Type} [Fintype α] [DecidableEq α] (A : Finset (Equiv.Perm α))
    (D T : Finset α) (a : ℕ) (p u : ℝ) (hp : 0 ≤ p) (hu : 0 < u)
    (h : ∀ S : Finset α, S.card = a →
      ((A.filter fun σ => ∀ b ∈ S, σ b ∈ T).card : ℝ) ≤ A.card * p^a) :
    ((event A D T a).card : ℝ) ≤ A.card * ((1+u)^D.card / u^a * p^a) := by
  let B := fun S : Finset α => A.filter fun σ => ∀ b ∈ S, σ b ∈ T
  have e : ((D.powersetCard a).card : ℝ) * u^a ≤ (1+u)^D.card := by
    rw [← prod_const (s := D) (1+u), Finset.prod_one_add (f:=fun _ : α => u) D]
    calc
      _ = ∑ _ ∈ D.powersetCard a, u^a := by simp
      _ = ∑ S ∈ D.powersetCard a, ∏ _ ∈ S, u := by
        apply sum_congr rfl
        intro S hS
        rw [prod_const,(mem_powersetCard.mp hS).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun S hS =>
        mem_powerset.mpr (mem_powersetCard.mp hS).1) (fun _ _ _ => by positivity)
  calc
    _ ≤ ((∑ S ∈ D.powersetCard a, (B S).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card cover).trans (card_biUnion_le)
    _ = ∑ S ∈ D.powersetCard a, ((B S).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ ∈ D.powersetCard a, A.card * p^a :=
      sum_le_sum fun S hS => h S (mem_powersetCard.mp hS).2
    _ = ((D.powersetCard a).card : ℝ) * (A.card * p^a) := by simp
    _ ≤ _ := by
      rw [mul_left_comm (A.card : ℝ)]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < u^a)).mpr e)
        (by positivity)
