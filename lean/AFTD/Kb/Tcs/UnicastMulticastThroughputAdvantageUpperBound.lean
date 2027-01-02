import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedNetwork
import AFTD.Kb.Tcs.DirectedFlow
import AFTD.Kb.Tcs.IntraSessionFeasible

/-!
# unicast_multicast_throughput_advantage_upper_bound

Topic: information   Node: 0656dc49b0bc

Provenance: formalization of a published result. Source: arXiv:2612.49229, Theorem 3

In any undirected capacitated network net, for one unicast session from S to T and one multicast session from M to a non-empty finite set D of receivers, if for each receiver d in D there exist flows f of rate R₁ from S to T and h of rate R₂ from M to d such that for every edge uv (where net.G.Adj u v), the bidirectional sum f u v + f v u + h u v + h v u does not exceed the edge capacity net.cap s(u, v), and the rate pair (0, R₂) is feasible with intra-session coding, then the scaled rate pair (R₁ / (2 - 1 / (D.card : ℝ)), R₂ / (2 - 1 / (D.card : ℝ))) is feasible with intra-session coding on net.
-/

theorem unicast_multicast_throughput_advantage_upper_bound_directed_flow_add
    {V : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R₁ R₂ c₁ c₂ : ℝ) (f₁ f₂ : V → V → ℝ)
    (hf₁ : DirectedFlow s t R₁ f₁) (hf₂ : DirectedFlow s t R₂ f₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    DirectedFlow s t (c₁ * R₁ + c₂ * R₂) (fun u v => c₁ * f₁ u v + c₂ * f₂ u v) := by
  constructor
  · intro u v
    dsimp
    have := hf₁.1 u v
    have := hf₂.1 u v
    positivity
  · intro v
    dsimp
    have h1 := hf₁.2 v
    have h2 := hf₂.2 v
    have key : (∑ w, (c₁ * f₁ v w + c₂ * f₂ v w)) - (∑ u, (c₁ * f₁ u v + c₂ * f₂ u v)) =
        c₁ * (∑ w, f₁ v w - ∑ u, f₁ u v) + c₂ * (∑ w, f₂ v w - ∑ u, f₂ u v) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [key, h1, h2]
    split_ifs <;> ring

theorem unicast_multicast_throughput_advantage_upper_bound_directed_flow_smul
    {V : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R c : ℝ) (f : V → V → ℝ)
    (hf : DirectedFlow s t R f) (hc : 0 ≤ c) :
    DirectedFlow s t (c * R) (fun u v => c * f u v) := by
  constructor
  · intro u v
    dsimp
    have := hf.1 u v
    positivity
  · intro v
    dsimp
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    have h1 := hf.2 v
    rw [h1]
    split_ifs <;> ring

theorem unicast_multicast_throughput_advantage_upper_bound_directed_flow_finset_average
    {V : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R : ℝ) (D : Finset V) (hD : D.Nonempty) (f : V → V → V → ℝ)
    (hf : ∀ d ∈ D, DirectedFlow s t R (f d)) :
    DirectedFlow s t R (fun u v => (1 / (D.card : ℝ)) * ∑ d ∈ D, f d u v) := by
  have hcard_pos : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hD)
  constructor
  · intro u v
    dsimp
    have hsum : 0 ≤ ∑ d ∈ D, f d u v := by
      apply Finset.sum_nonneg
      intro d hd
      exact (hf d hd).1 u v
    positivity
  · intro v
    dsimp
    have h1 : (∑ w, (1 / (D.card : ℝ)) * ∑ d ∈ D, f d v w) =
        (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ w, f d v w := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h2 : (∑ u, (1 / (D.card : ℝ)) * ∑ d ∈ D, f d u v) =
        (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ u, f d u v := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    have h3 : ∀ d ∈ D, (∑ w, f d v w) - (∑ u, f d u v) = if v = s then R else if v = t then -R else 0 := by
      intro d hd
      exact (hf d hd).2 v
    rw [Finset.sum_congr rfl h3]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hne : (D.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    split_ifs
    · field_simp
    · field_simp
    · simp

theorem unicast_multicast_throughput_advantage_upper_bound_convex
    {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V)
    {R₁ R₂ R₁' R₂' α β : ℝ}
    (h₁ : IntraSessionFeasible net S T M D R₁ R₂)
    (h₂ : IntraSessionFeasible net S T M D R₁' R₂')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    IntraSessionFeasible net S T M D (α * R₁ + β * R₁') (α * R₂ + β * R₂') := by
  rcases h₁ with ⟨f₁, m₁, hf₁, hm₁_nn, hg₁, hcap₁⟩
  rcases h₂ with ⟨f₂, m₂, hf₂, hm₂_nn, hg₂, hcap₂⟩
  use fun u v => α * f₁ u v + β * f₂ u v
  use fun u v => α * m₁ u v + β * m₂ u v
  refine ⟨unicast_multicast_throughput_advantage_upper_bound_directed_flow_add S T R₁ R₁' α β f₁ f₂ hf₁ hf₂ hα hβ,
          ?_, ?_, ?_⟩
  · intro u v
    dsimp
    have := hm₁_nn u v
    have := hm₂_nn u v
    positivity
  · intro d hd
    rcases hg₁ d hd with ⟨g₁, hg₁_flow, hg₁_le⟩
    rcases hg₂ d hd with ⟨g₂, hg₂_flow, hg₂_le⟩
    refine ⟨fun u v => α * g₁ u v + β * g₂ u v,
            unicast_multicast_throughput_advantage_upper_bound_directed_flow_add M d R₂ R₂' α β g₁ g₂ hg₁_flow hg₂_flow hα hβ,
            ?_⟩
    intro u v
    dsimp
    have := hg₁_le u v
    have := hg₂_le u v
    nlinarith
  · intro u v hadj
    dsimp
    have hc₁ := hcap₁ u v hadj
    have hc₂ := hcap₂ u v hadj
    have hlin : α * f₁ u v + β * f₂ u v + (α * f₁ v u + β * f₂ v u) +
        (α * m₁ u v + β * m₂ u v) + (α * m₁ v u + β * m₂ v u) =
        α * (f₁ u v + f₁ v u + m₁ u v + m₁ v u) + β * (f₂ u v + f₂ v u + m₂ u v + m₂ v u) := by ring
    rw [hlin]
    have h_cap_comb : α * (f₁ u v + f₁ v u + m₁ u v + m₁ v u) + β * (f₂ u v + f₂ v u + m₂ u v + m₂ v u) ≤
        α * net.cap s(u, v) + β * net.cap s(u, v) := by
      nlinarith
    have h_cap_sum : α * net.cap s(u, v) + β * net.cap s(u, v) = net.cap s(u, v) := by
      calc α * net.cap s(u, v) + β * net.cap s(u, v) = (α + β) * net.cap s(u, v) := by ring
      _ = 1 * net.cap s(u, v) := by rw [hsum]
      _ = net.cap s(u, v) := by ring
    linarith

theorem unicast_multicast_throughput_advantage_upper_bound_pairwise_flows
    {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V) (hD : D.Nonempty)
    {R₁ R₂ : ℝ}
    (h_pair : ∀ d ∈ D, ∃ (f h : V → V → ℝ),
      DirectedFlow S T R₁ f ∧ DirectedFlow M d R₂ h ∧
      ∀ u v, net.G.Adj u v → f u v + f v u + h u v + h v u ≤ net.cap s(u, v)) :
    IntraSessionFeasible net S T M D R₁ (R₂ / (D.card : ℝ)) := by
  choose f h h_spec using h_pair
  let f' : V → V → V → ℝ := fun d => if hd : d ∈ D then f d hd else 0
  let h' : V → V → V → ℝ := fun d => if hd : d ∈ D then h d hd else 0
  have hf' : ∀ (d : V) (hd : d ∈ D), DirectedFlow S T R₁ (f' d) := by
    intro d hd
    dsimp [f']
    rw [dif_pos hd]
    exact (h_spec d hd).1
  have hh' : ∀ (d : V) (hd : d ∈ D), DirectedFlow M d R₂ (h' d) := by
    intro d hd
    dsimp [h']
    rw [dif_pos hd]
    exact (h_spec d hd).2.1
  have hcap' : ∀ (d : V) (hd : d ∈ D) (u v : V), net.G.Adj u v →
      f' d u v + f' d v u + h' d u v + h' d v u ≤ net.cap s(u, v) := by
    intro d hd u v hadj
    dsimp [f', h']
    rw [dif_pos hd, dif_pos hd]
    exact (h_spec d hd).2.2 u v hadj
  have hcard_pos : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hD)
  have hcard_nonneg : 0 ≤ 1 / (D.card : ℝ) := by positivity
  use fun u v => (1 / (D.card : ℝ)) * ∑ d ∈ D, f' d u v
  use fun u v => (1 / (D.card : ℝ)) * ∑ d ∈ D, h' d u v
  refine ⟨unicast_multicast_throughput_advantage_upper_bound_directed_flow_finset_average S T R₁ D hD f' hf',
          ?_, ?_, ?_⟩
  · intro u v
    dsimp
    have hsum : 0 ≤ ∑ d ∈ D, h' d u v := by
      apply Finset.sum_nonneg
      intro d hd
      exact (hh' d hd).1 u v
    positivity
  · intro d hd
    refine ⟨fun u v => (1 / (D.card : ℝ)) * h' d u v, ?_, ?_⟩
    · have h_smul := unicast_multicast_throughput_advantage_upper_bound_directed_flow_smul
        M d R₂ (1 / (D.card : ℝ)) (h' d) (hh' d hd) hcard_nonneg
      have heq : (1 / (D.card : ℝ)) * R₂ = R₂ / (D.card : ℝ) := by ring
      rw [heq] at h_smul
      exact h_smul
    · intro u v
      dsimp
      have hle : h' d u v ≤ ∑ j ∈ D, h' j u v := by
        apply Finset.single_le_sum (fun j hj => (hh' j hj).1 u v) hd
      nlinarith
  · intro u v hadj
    dsimp
    have hsum_lin : (1 / (D.card : ℝ)) * ∑ d ∈ D, f' d u v + (1 / (D.card : ℝ)) * ∑ d ∈ D, f' d v u +
        (1 / (D.card : ℝ)) * ∑ d ∈ D, h' d u v + (1 / (D.card : ℝ)) * ∑ d ∈ D, h' d v u =
        (1 / (D.card : ℝ)) * ∑ d ∈ D, (f' d u v + f' d v u + h' d u v + h' d v u) := by
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
    rw [hsum_lin]
    have hle_sum : (∑ d ∈ D, (f' d u v + f' d v u + h' d u v + h' d v u)) ≤
        ∑ d ∈ D, net.cap s(u, v) := by
      apply Finset.sum_le_sum
      intro d hd
      exact hcap' d hd u v hadj
    rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
    have hne : (D.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hstep : (1 / (D.card : ℝ)) * ((D.card : ℝ) * net.cap s(u, v)) = net.cap s(u, v) := by
      field_simp
    have := mul_le_mul_of_nonneg_left hle_sum hcard_nonneg
    linarith

/-- Upper bound of 2 - 1/k on the inter-session throughput advantage for one unicast and one multicast with k receivers (Theorem 3). -/
theorem unicast_multicast_throughput_advantage_upper_bound {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V) (hD : D.Nonempty)
    {R₁ R₂ : ℝ}
    (h_pair : ∀ d ∈ D, ∃ (f h : V → V → ℝ),
      DirectedFlow S T R₁ f ∧ DirectedFlow M d R₂ h ∧
      ∀ u v, net.G.Adj u v → f u v + f v u + h u v + h v u ≤ net.cap s(u, v))
    (h_multicast : IntraSessionFeasible net S T M D 0 R₂) :
    IntraSessionFeasible net S T M D
      (R₁ / (2 - 1 / (D.card : ℝ)))
      (R₂ / (2 - 1 / (D.card : ℝ))) := by
  have h_pair_feas := unicast_multicast_throughput_advantage_upper_bound_pairwise_flows
    net S T M D hD h_pair
  set k : ℝ := (D.card : ℝ)
  have hk_card : 1 ≤ D.card := Finset.card_pos.mpr hD
  have hk : 1 ≤ k := Nat.one_le_cast.mpr hk_card
  have hk_pos : 0 < k := by linarith
  have h_inv_le : 1 / k ≤ 1 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  have h_denom_pos : 0 < 2 - 1 / k := by linarith
  set α : ℝ := 1 / (2 - 1 / k)
  set β : ℝ := 1 - α
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by
    dsimp [β, α]
    have : 1 / (2 - 1 / k) ≤ 1 := by
      rw [div_le_iff₀ h_denom_pos]
      linarith
    linarith
  have hsum : α + β = 1 := by dsimp [β]; ring
  have h_comb := unicast_multicast_throughput_advantage_upper_bound_convex
    net S T M D h_pair_feas h_multicast hα hβ hsum
  have hR₁ : α * R₁ + β * 0 = R₁ / (2 - 1 / k) := by
    dsimp [α, β]
    ring
  have hR₂ : α * (R₂ / k) + β * R₂ = R₂ / (2 - 1 / k) := by
    dsimp [α, β]
    have h_denom_ne : 2 - 1 / k ≠ 0 := ne_of_gt h_denom_pos
    have h_denom2 : 2 * k - 1 ≠ 0 := by linarith
    have hk_ne : k ≠ 0 := ne_of_gt hk_pos
    field_simp
    ring
  rw [hR₁, hR₂] at h_comb
  exact h_comb
