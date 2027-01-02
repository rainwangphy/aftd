import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedNetwork
import AFTD.Kb.Tcs.DirectedFlow
import AFTD.Kb.Tcs.IntraSessionFeasible

/-!
# intra_session_feasible_convex

Topic: information   Node: 43dd9b6e12f4

Provenance: helper lemma. arXiv:2612.49229, Section II

For any unicast from S to T and multicast from M to D on a capacitated network net, if rate pairs (R₁, R₂) and (R₁', R₂') are feasible with intra-session coding, then for any non-negative weights α and β with α + β = 1, the convex combination (α * R₁ + β * R₁', α * R₂ + β * R₂') is also feasible with intra-session coding on net.
-/

open Finset

private lemma intra_session_feasible_convex_directed_flow
    {V : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R R' α β : ℝ) (f f' : V → V → ℝ)
    (hf : DirectedFlow s t R f) (hf' : DirectedFlow s t R' f')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    DirectedFlow s t (α * R + β * R') (fun u v => α * f u v + β * f' u v) := by
  rcases hf with ⟨hf_nonneg, hf_cons⟩
  rcases hf' with ⟨hf'_nonneg, hf'_cons⟩
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · dsimp
    have h1 := hf_nonneg u v
    have h2 := hf'_nonneg u v
    positivity
  · dsimp
    rw [sum_add_distrib, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    have h1 := hf_cons v
    have h2 := hf'_cons v
    have h_alg : (α * ∑ w, f v w + β * ∑ w, f' v w) - (α * ∑ u, f u v + β * ∑ u, f' u v) =
        α * (∑ w, f v w - ∑ u, f u v) + β * (∑ w, f' v w - ∑ u, f' u v) := by ring
    rw [h_alg, h1, h2]
    split_ifs <;> ring

/-- Convexity of the intra-session capacity region. -/
theorem intra_session_feasible_convex {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V)
    {R₁ R₂ R₁' R₂' α β : ℝ}
    (h₁ : IntraSessionFeasible net S T M D R₁ R₂)
    (h₂ : IntraSessionFeasible net S T M D R₁' R₂')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    IntraSessionFeasible net S T M D (α * R₁ + β * R₁') (α * R₂ + β * R₂') := by
  rcases h₁ with ⟨f₁, m₁, hf₁, hm₁, hg₁, hcap₁⟩
  rcases h₂ with ⟨f₂, m₂, hf₂, hm₂, hg₂, hcap₂⟩
  refine ⟨fun u v => α * f₁ u v + β * f₂ u v, fun u v => α * m₁ u v + β * m₂ u v, ?_, ?_, ?_, ?_⟩
  · exact intra_session_feasible_convex_directed_flow S T R₁ R₁' α β f₁ f₂ hf₁ hf₂ hα hβ
  · intro u v
    dsimp
    have h1 := hm₁ u v
    have h2 := hm₂ u v
    positivity
  · intro d hd
    rcases hg₁ d hd with ⟨g₁, hg₁, hg₁_le⟩
    rcases hg₂ d hd with ⟨g₂, hg₂, hg₂_le⟩
    refine ⟨fun u v => α * g₁ u v + β * g₂ u v, ?_, ?_⟩
    · exact intra_session_feasible_convex_directed_flow M d R₂ R₂' α β g₁ g₂ hg₁ hg₂ hα hβ
    · intro u v
      dsimp
      have h1 := hg₁_le u v
      have h2 := hg₂_le u v
      nlinarith
  · intro u v hadj
    dsimp
    have h1 := hcap₁ u v hadj
    have h2 := hcap₂ u v hadj
    calc α * f₁ u v + β * f₂ u v + (α * f₁ v u + β * f₂ v u) +
          (α * m₁ u v + β * m₂ u v) + (α * m₁ v u + β * m₂ v u)
      _ = α * (f₁ u v + f₁ v u + m₁ u v + m₁ v u) + β * (f₂ u v + f₂ v u + m₂ u v + m₂ v u) := by ring
      _ ≤ α * net.cap s(u, v) + β * net.cap s(u, v) := by
        have : α * (f₁ u v + f₁ v u + m₁ u v + m₁ v u) ≤ α * net.cap s(u, v) := by nlinarith
        have : β * (f₂ u v + f₂ v u + m₂ u v + m₂ v u) ≤ β * net.cap s(u, v) := by nlinarith
        linarith
      _ = (α + β) * net.cap s(u, v) := by ring
      _ = net.cap s(u, v) := by rw [hsum, one_mul]
