import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedTwoEdgeConnected
import AFTD.Kb.Tcs.BidirectedIncidence

/-!
# bidirected_even_modulus_zero_mean_lifts_has_exception_budget

Topic: graphs   Node: d77bcf656064

Provenance: original. Related work: arXiv:2612.06685, Every flow-admissible signed graph has a nowhere-zero 8-flow

For natural numbers q and C, the property asserts that in every finite connected bridgeless bidirected multigraph G on (V, E) with signed incidence matrix D, every edge residue assignment f : E → {1, ..., q-1} such that D f is divisible by q at every vertex and ∑_e (s_e + t_e) f_e / 2 is divisible by q (where s_e, t_e are the end signs of e) admits q integer flows g_1, ..., g_q such that for each flow D g_i = 0, g_i(e) ≡ f(e) mod q, 1 ≤ |g_i(e)| ≤ 3q/2 - 1, and for each edge e, ∑_i g_i(e) = 0 and #{i : |g_i(e)| ≥ q} ≤ C.
-/

/-- Property that every compatible modular flow modulo an even integer q on a finite connected bridgeless bidirected multigraph admits q zero-mean integer lifts with magnitude at most 3q/2 - 1 and at most C exceptions of magnitude at least q per edge. -/
def bidirected_even_modulus_zero_mean_lifts_has_exception_budget (q : ℕ) (C : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [Nonempty V] [DecidableEq V]
    (G : BidirectedMultigraph V E) (_h_2ec : bidirected_two_edge_connected G)
    (f : E → ℤ)
    (_hf_range : ∀ e : E, 1 ≤ f e ∧ f e ≤ (q : ℤ) - 1)
    (_hf_div : ∀ v : V, (q : ℤ) ∣ ∑ e : E, bidirected_incidence G e v * f e)
    (_hf_bal : (q : ℤ) ∣ ∑ e : E, (G.srcDir e + G.tgtDir e) / 2 * f e),
    ∃ g : Fin q → E → ℤ,
      (∀ (i : Fin q) (v : V), ∑ e : E, bidirected_incidence G e v * g i e = 0) ∧
      (∀ (i : Fin q) (e : E), (q : ℤ) ∣ g i e - f e) ∧
      (∀ (i : Fin q) (e : E), 1 ≤ |g i e| ∧ |g i e| ≤ 3 * (q : ℤ) / 2 - 1) ∧
      (∀ e : E, (∑ i : Fin q, g i e = 0) ∧
        (Finset.univ.filter (fun i : Fin q => (q : ℤ) ≤ |g i e|)).card ≤ C)
