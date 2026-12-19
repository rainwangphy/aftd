import AFTD.Prelude
import AFTD.Kb.Tcs.ExternalBisectionLogarithmicConstruction
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.Tcs.Op2378PetersenGraph

/-!
# cubic_external_bisection_frustration_logarithmic_lower

Topic: graphs   Node: 5044ef7bbfb6

Provenance: original. Related work: OP-4039, proposed here. Theorem 1.12 of arXiv:2612.24444 gives existence of an external bisection in this bridgeless class. The bound here concerns its unavoidable edge cost as a function of the unrestricted frustration budget and order limit.

There are a positive real c and a natural threshold N₀ such that for all natural N,r with N ≥ N₀, N ≥ 12, r ≥ 3 and 2r ≤ N, some natural n ≤ N and simple graph G on Fin n with decidable adjacency satisfy external_profile_graph G r and every Boolean labeling f satisfying is_external_bisection G f has boolean_edge_cost G f at least c r log(2N/r), with natural logarithm. Eligibility means connected, bridgeless, cubic, not isomorphic to the exceptional graph on ten vertices and with bipartite frustration at most r. An external bisection has equal class sizes and at most one neighbor of the same color at each vertex.
-/

set_option maxHeartbeats 2000000

theorem cubic_external_bisection_frustration_logarithmic_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N r : ℕ, N₀ ≤ N → 12 ≤ N → 3 ≤ r → 2 * r ≤ N →
      ∃ n : ℕ, n ≤ N ∧ ∃ (G : SimpleGraph (Fin n)) (D : DecidableRel G.Adj),
        @external_profile_graph n G D r ∧ ∀ f, is_external_bisection G f →
          c * r * Real.log (2 * (N : ℝ) / r) ≤ (@boolean_edge_cost _ _ _ G D f : ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (16*Real.exp 2000000)
  have hK' : 6 ≤ K := by
    have hh : (6:ℝ) ≤ K := by linarith [Real.add_one_le_exp 2000000]
    exact_mod_cast hh
  have h0 : (0:ℝ) < K := by positivity
  refine ⟨1/(4000000*K),by positivity,K,?_⟩
  intro N r hN h12 hr hrN
  let k := r / K + 1
  let m := N / 4
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have hm : N ≤ 8*m := by unfold m; omega
  have rk : 3*k ≤ r := by
    have hh := Nat.div_le_div_left hK' (by decide : 0 < 6) (a:=r)
    unfold k
    omega
  have sz : 2*m+2*k ≤ N := by unfold m; omega
  have lower : r ≤ K*k := by
    have hh := Nat.mod_add_div r K
    have hr' := Nat.mod_lt r (show 0 < K by omega)
    unfold k
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have upper : K*k ≤ 2*N := by
    unfold k
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm K]
    have := Nat.div_mul_le_self r K
    omega
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have mpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let x := Real.log ((m:ℝ)/k)
  have hx : 2000000 ≤ x := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply (le_div_iff₀ kpos).mpr
    have ub : (K:ℝ)*k ≤ 2*N := by exact_mod_cast upper
    have sm : (N:ℝ) ≤ 8*m := by exact_mod_cast hm
    linarith [mul_lt_mul_of_pos_right hK kpos]
  let L := k + ⌊(k:ℝ)*x/2000000⌋₊
  have hx0 : 0 < x := by linarith
  have hl : k ≤ L := Nat.le_add_right _ _
  have h₁ : (k:ℝ)*x/2000000 ≤ L := by
    have ht := Nat.lt_floor_add_one ((k:ℝ)*x/2000000)
    have kk : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold L
    rw [Nat.cast_add k ⌊(k:ℝ)*x/2000000⌋₊]; linarith
  have h₂ : (L:ℝ) ≤ (k:ℝ) + (k:ℝ)*x/2000000 := by
    unfold L
    rw [Nat.cast_add]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  have big : (k:ℝ) * Real.exp (1000000*((L:ℝ)/k)) ≤ m := by
    rw [mul_comm,← le_div_iff₀ kpos,← Real.le_log_iff_exp_le (by positivity)]
    change _ ≤ x
    field_simp
    nlinarith
  have comp : Real.log (2*(N:ℝ)/r) ≤ 2*x := by
    have h : 2*(N:ℝ)/r ≤ 16*((m:ℝ)/k) := by
      rw [← mul_div_assoc, div_le_div_iff₀ rpos kpos]
      have hk' : (k:ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      have sm : (N:ℝ) ≤ 8*m := by exact_mod_cast hm
      nlinarith
    have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    refine (Real.log_le_log (by positivity) h).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log 16 + x ≤ _
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  obtain ⟨G,d,⟨a,b,c,hg,fr⟩,forced⟩ := external_bisection_logarithmic_construction m k L hk hl big
  refine ⟨_,sz,G,d,⟨a,b,c,hg,fr.trans rk⟩,?_⟩
  intro f hf
  have small : (r:ℝ) ≤ K*(k:ℝ) := by exact_mod_cast lower
  refine le_trans ?_ (show (L:ℝ) ≤ (@boolean_edge_cost _ _ _ G d f : ℝ) by
    exact_mod_cast (forced f hf).le)
  refine le_trans ?_ h₁
  calc
    _ ≤ 1/(4000000*(K:ℝ))*r*(2*x) := mul_le_mul_of_nonneg_left comp (by positivity)
    _ ≤ 1/(4000000*(K:ℝ))*(K*k)*(2*x) := by gcongr
    _ = _ := by field_simp; ring
