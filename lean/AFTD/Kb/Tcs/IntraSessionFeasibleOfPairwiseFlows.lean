import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedNetwork
import AFTD.Kb.Tcs.DirectedFlow
import AFTD.Kb.Tcs.IntraSessionFeasible

/-!
# intra_session_feasible_of_pairwise_flows

Topic: information   Node: ee069f68b637

Provenance: helper lemma. arXiv:2612.49229, Section II

In any capacitated network net, given a non-empty finite receiver set D, if for each receiver d in D there exist flows of rates R₁ from S to T and R₂ from M to d that together respect edge capacities net.cap s(u, v) on all edges uv where net.G.Adj u v, then the rate pair (R₁, R₂ / (D.card : ℝ)) is feasible with intra-session coding on net.
-/

lemma intra_session_feasible_of_pairwise_flows_directedFlow_smul {V : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R : ℝ) (f : V → V → ℝ) (hf : DirectedFlow s t R f)
    (c : ℝ) (hc : 0 ≤ c) :
    DirectedFlow s t (c * R) (fun u v => c * f u v) := by
  constructor
  · intro u v
    exact mul_nonneg hc (hf.1 u v)
  · intro v
    have h_flow := hf.2 v
    simp_rw [← Finset.mul_sum, ← mul_sub, h_flow]
    split_ifs with h1 h2
    · rfl
    · ring
    · ring

lemma intra_session_feasible_of_pairwise_flows_directedFlow_sum {V ι : Type} [Fintype V] [DecidableEq V]
    (s t : V) (R : ℝ) (f : ι → V → V → ℝ) (S : Finset ι)
    (hf : ∀ i ∈ S, DirectedFlow s t R (f i)) :
    DirectedFlow s t (S.card * R) (fun u v => ∑ i ∈ S, f i u v) := by
  constructor
  · intro u v
    exact Finset.sum_nonneg (fun i hi => (hf i hi).1 u v)
  · intro v
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S)]
    rw [← Finset.sum_sub_distrib]
    have h_each : ∀ i ∈ S, (∑ y, f i v y) - (∑ x, f i x v) = if v = s then R else if v = t then -R else 0 :=
      fun i hi => (hf i hi).2 v
    rw [Finset.sum_congr rfl h_each]
    rw [Finset.sum_const]
    split_ifs with h1 h2
    · ring
    · ring
    · ring

/-- Averaging pairwise two-unicast flows yields an intra-session feasible rate pair with scaled multicast rate. -/
theorem intra_session_feasible_of_pairwise_flows {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V) (hD : D.Nonempty)
    {R₁ R₂ : ℝ}
    (h_pair : ∀ d ∈ D, ∃ (f h : V → V → ℝ),
      DirectedFlow S T R₁ f ∧ DirectedFlow M d R₂ h ∧
      ∀ u v, net.G.Adj u v → f u v + f v u + h u v + h v u ≤ net.cap s(u, v)) :
    IntraSessionFeasible net S T M D R₁ (R₂ / (D.card : ℝ)) := by
  have h_pair' : ∀ d : V, ∃ (f h : V → V → ℝ),
      d ∈ D → DirectedFlow S T R₁ f ∧ DirectedFlow M d R₂ h ∧
        ∀ u v, net.G.Adj u v → f u v + f v u + h u v + h v u ≤ net.cap s(u, v) := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨f, h, hf, hh, hcap⟩ := h_pair d hd
      exact ⟨f, h, fun _ => ⟨hf, hh, hcap⟩⟩
    · exact ⟨0, 0, fun hd' => (hd hd').elim⟩
  choose f_d h_d h_spec using h_pair'
  have hf : ∀ d ∈ D, DirectedFlow S T R₁ (f_d d) := fun d hd => (h_spec d hd).1
  have hh : ∀ d ∈ D, DirectedFlow M d R₂ (h_d d) := fun d hd => (h_spec d hd).2.1
  have hcap : ∀ d ∈ D, ∀ u v, net.G.Adj u v →
      f_d d u v + f_d d v u + h_d d u v + h_d d v u ≤ net.cap s(u, v) :=
    fun d hd => (h_spec d hd).2.2
  set N : ℝ := (D.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hD)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hc : 0 ≤ 1 / N := one_div_nonneg.mpr (le_of_lt hN_pos)
  let f : V → V → ℝ := fun u v => (1 / N) * ∑ d ∈ D, f_d d u v
  let m : V → V → ℝ := fun u v => (1 / N) * ∑ d ∈ D, h_d d u v
  refine ⟨f, m, ?_, ?_, ?_, ?_⟩
  · have h_sum := intra_session_feasible_of_pairwise_flows_directedFlow_sum S T R₁ f_d D hf
    have h_smul := intra_session_feasible_of_pairwise_flows_directedFlow_smul S T (N * R₁) (fun u v => ∑ d ∈ D, f_d d u v) h_sum (1 / N) hc
    have h_eq : (1 / N) * (N * R₁) = R₁ := by
      rw [← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
    rwa [h_eq] at h_smul
  · intro u v
    exact mul_nonneg hc (Finset.sum_nonneg fun d hd => (hh d hd).1 u v)
  · intro d hd
    refine ⟨fun u v => (1 / N) * h_d d u v, ?_, ?_⟩
    · have h_smul := intra_session_feasible_of_pairwise_flows_directedFlow_smul M d R₂ (h_d d) (hh d hd) (1 / N) hc
      rw [one_div_mul_eq_div] at h_smul
      exact h_smul
    · intro u v
      apply mul_le_mul_of_nonneg_left _ hc
      apply Finset.single_le_sum (fun i hi => (hh i hi).1 u v) hd
  · intro u v hadj
    have h_alg : f u v + f v u + m u v + m v u =
        (1 / N) * ∑ d ∈ D, (f_d d u v + f_d d v u + h_d d u v + h_d d v u) := by
      dsimp [f, m]
      rw [← mul_add, ← mul_add, ← mul_add]
      congr 1
      simp_rw [← Finset.sum_add_distrib]
    rw [h_alg]
    have h_le : ∑ d ∈ D, (f_d d u v + f_d d v u + h_d d u v + h_d d v u) ≤ ∑ d ∈ D, net.cap s(u, v) := by
      apply Finset.sum_le_sum
      intro d' hd'
      exact hcap d' hd' u v hadj
    rw [Finset.sum_const, nsmul_eq_mul] at h_le
    have h_bound := mul_le_mul_of_nonneg_left h_le hc
    refine le_trans h_bound ?_
    change (1 / N) * (N * net.cap s(u, v)) ≤ net.cap s(u, v)
    rw [← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
