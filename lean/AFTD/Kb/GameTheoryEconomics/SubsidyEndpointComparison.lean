import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoSlotExchange

/-!
# subsidy_endpoint_comparison

Topic: fair_division   Node: 27c4a4f3bf51

Provenance: helper lemma. OP-4525, IN-2974 and IN-3508. Endpoint substitution step in the two-short deletion approach, state/campaigns/subsidy2974/resume/RESULTS.md. Tests 83976 and 83928.

For distinct slots a,b of a real n by n assignment table w with slots indexed first, write W(u,v,π) for its assignment sum with the two slots replaced by u and v and the row at slot j given by permutation π(j). Take columns x,y,B,E with E at most y in every row. For any z equal to x or y, suppose each permutation for (z,B) can be matched or improved by some permutation for (z,E). Then each permutation for (x,B) can be matched or improved by some permutation for (x,y).
-/

set_option maxHeartbeats 1200000
open Finset

theorem subsidy_endpoint_comparison {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : Fin n → Fin n → ℝ) (x y B E : Fin n → ℝ) (he : ∀ i, E i ≤ y i) :
    let W := fun (u v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) =>
      (∑ j, if j = a ∨ j = b then 0 else w j (π j)) + u (π a) + v (π b)
    ∀ z : Fin n → ℝ, z = x ∨ z = y →
    (∀ π, ∃ ρ, W z B π ≤ W z E ρ) →
    ∀ π, ∃ ρ, W x B π ≤ W x y ρ := by
  classical
  intro W z hz h π
  have attain (u v : Fin n → ℝ) : ∃ ρ, ∀ τ, W u v τ ≤ W u v ρ := by
    obtain ⟨ρ,_,best⟩ := Finset.exists_max_image Finset.univ (W u v)
      ⟨Equiv.refl _,Finset.mem_univ _⟩
    exact ⟨ρ,fun τ => best _ (Finset.mem_univ _)⟩
  choose σ best using attain
  let H := fun u v => W u v (σ u v)
  have bound (u v : Fin n → ℝ) (τ) : W u v τ ≤ H u v := best u v τ
  have ex := subsidy_two_slot_exchange a b hab w H (fun u v => ⟨bound u v,σ u v,rfl⟩)
  have hzy : H z B ≤ H z y := by
    obtain ⟨ρ,hr⟩ := h (σ z B)
    exact hr.trans ((add_le_add_right (he (ρ b)) _).trans (bound z y ρ))
  refine ⟨σ x y,(bound x B π).trans ?_⟩
  change H x B ≤ H x y
  rcases hz with hx|hy
  · rwa [hx] at hzy
  · rw [hy] at hzy
    have one := ex x B y y
    have two := ex B y B B
    rw [max_self] at one two
    linarith only [one,two,hzy]
