import AFTD.Prelude
import AFTD.Kb.Tcs.CutPotential
import AFTD.Kb.Tcs.CutPotentialIndependentSetShiftBound

/-!
# degree_bounds_from_cut_potential_maximization

Topic: graphs   Node: 82fcfee947e1

Provenance: formalization of a published result. Source: arXiv:2612.15724 Lemma 2.1

Let k, m be natural numbers with 2 ≤ k and 2 ≤ m, and let G be a finite simple graph on a finite vertex type V with card V = k * m and maxDegree at most k - 1. Let V₁, V₂ : Finset V be a partition of V into disjoint nonempty subsets whose union is Finset.univ, maximizing cut_potential G (m : ℤ) over all partitions of V into disjoint nonempty subsets whose union is Finset.univ. For each part W ∈ {V₁, V₂}, writing k_i = W.card / m, r_i = W.card % m, and Δ_i = (G.induce (W : Set V)).maxDegree: (A1) Δ_i ≤ k_i, and if 2 ≤ W.card and r_i ≤ m / 2, then Δ_i ≤ k_i - 1; (A2) any independent set U ⊆ W in G whose vertices all satisfy (G.neighborFinset v ∩ W).card = k_i has U.card ≤ r_i.
-/

private lemma dbcpm_swap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℤ) (A B : Finset V) :
    cut_potential G m A B = cut_potential G m B A := by
  unfold cut_potential
  have hcard : (G.interedges A B).card = (G.interedges B A).card := by
    rw [← Finset.card_map (Equiv.prodComm V V).toEmbedding]
    congr 1; ext ⟨a, b⟩
    simp [SimpleGraph.mem_interedges_iff, G.adj_comm, and_left_comm]
  rw [hcard]; ring

private lemma dbcpm_deg_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : (W : Set V)) :
    (G.induce (W : Set V)).degree v = (G.neighborFinset v.1 ∩ W).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (s := (W : Set V)) (G := G) v)
  rw [Finset.card_map, Finset.toFinset_coe] at h
  convert h using 2; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma dbcpm_single_le {N m d : ℕ} (hm : 0 < m)
    (h : (1 : ℤ) ≤ 2 * ((N : ℤ) - (m : ℤ) * (d : ℤ)) - (m : ℤ)) : d ≤ N / m := by
  rw [Nat.le_div_iff_mul_le hm]
  set P := (m : ℤ) * (d : ℤ)
  have hm1 : 1 ≤ (m : ℤ) := by omega
  have hPle : P ≤ (N : ℤ) := by omega
  have hcast : P = ((m * d : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast] at hPle
  exact_mod_cast (mul_comm m d ▸ hPle)

private lemma dbcpm_single_lt {N m d : ℕ} (hr : N % m ≤ m / 2)
    (h : (1 : ℤ) ≤ 2 * ((N : ℤ) - (m : ℤ) * (d : ℤ)) - (m : ℤ)) : d < N / m := by
  by_contra! hqd
  have hmul : m * (N / m) ≤ m * d := Nat.mul_le_mul_left m hqd
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have h2r : 2 * (N % m) ≤ m := by omega
  have hcast_N : (N : ℤ) = (m * (N / m) : ℤ) + (N % m : ℤ) := by exact_mod_cast hdecomp
  have hle : (m * (N / m) : ℤ) ≤ (m * d : ℤ) := by exact_mod_cast hmul
  omega

private lemma dbcpm_card_le_mod {N m u : ℕ} (hm : 0 < m)
    (h : (u : ℤ) ≤ 2 * ((N : ℤ) - (m : ℤ) * ((N / m : ℕ) : ℤ)) - (m : ℤ)) : u ≤ N % m := by
  have hdecomp : (N : ℤ) = (m * (N / m) : ℤ) + (N % m : ℤ) := by
    exact_mod_cast (Nat.div_add_mod N m).symm
  have hmul : (m * (N / m) : ℤ) = (m : ℤ) * ((N / m : ℕ) : ℤ) := by push_cast; rfl
  have hlt : ((N % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast Nat.mod_lt N hm
  omega

private lemma dbcpm_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (W : Finset V)
    (hshift : ∀ (U : Finset V) (d : ℕ), U ⊂ W → U.Nonempty → G.IsIndepSet (U : Set V) →
      (∀ v ∈ U, d ≤ (G.neighborFinset v ∩ W).card) →
      (U.card : ℤ) ≤ 2 * ((W.card : ℤ) - (m : ℤ) * (d : ℤ)) - (m : ℤ)) :
    ((G.induce (W : Set V)).maxDegree ≤ W.card / m ∧
     (2 ≤ W.card → W.card % m ≤ m / 2 → (G.induce (W : Set V)).maxDegree ≤ W.card / m - 1)) ∧
    (∀ U ⊆ W, G.IsIndepSet (U : Set V) →
      (∀ v ∈ U, (G.neighborFinset v ∩ W).card = W.card / m) → U.card ≤ W.card % m) := by
  classical
  have hm0 : 0 < m := by omega
  have hsing : ∀ (v : (W : Set V)) (d : ℕ), (G.neighborFinset v.1 ∩ W).card = d → 2 ≤ W.card →
      (1 : ℤ) ≤ 2 * ((W.card : ℤ) - (m : ℤ) * (d : ℤ)) - (m : ℤ) := by
    intro v d hd hc
    have hmem : v.1 ∈ W := v.2
    have hss : ({v.1} : Finset V) ⊂ W := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hmem, ?_⟩
      intro h
      have h2 : ({v.1} : Finset V).card = W.card := by rw [h]
      rw [Finset.card_singleton] at h2
      omega
    have hne : ({v.1} : Finset V).Nonempty := ⟨v.1, Finset.mem_singleton_self v.1⟩
    have hind : G.IsIndepSet (({v.1} : Finset V) : Set V) := by
      simp [SimpleGraph.IsIndepSet]
    have hdU : ∀ w ∈ ({v.1} : Finset V), d ≤ (G.neighborFinset w ∩ W).card := by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      rw [hd]
    have h := hshift ({v.1} : Finset V) d hss hne hind hdU
    rw [Finset.card_singleton, Nat.cast_one] at h
    exact h
  have hdeg_le : ∀ v : (W : Set V), (G.neighborFinset v.1 ∩ W).card ≤ W.card - 1 := by
    intro v
    have hss : G.neighborFinset v.1 ∩ W ⊂ W := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro h
      have hmem : v.1 ∈ G.neighborFinset v.1 ∩ W := by rw [h]; exact v.2
      exact G.notMem_neighborFinset_self v.1 (Finset.mem_inter.mp hmem).1
    have h1 := Finset.card_lt_card hss
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [dbcpm_deg_inter G W v]
    by_cases hc : 2 ≤ W.card
    · exact dbcpm_single_le hm0 (hsing v _ rfl hc)
    · have hq : W.card / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq]
      have := hdeg_le v
      omega
  · intro h2 hr
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [dbcpm_deg_inter G W v]
    have hlt := dbcpm_single_lt (m := m) (N := W.card)
      (d := (G.neighborFinset v.1 ∩ W).card) hr (hsing v _ rfl h2)
    omega
  · intro U hUW hindep hdegU
    by_cases hUe : U = W
    · subst hUe
      by_cases hne : U.Nonempty
      · obtain ⟨v, hv⟩ := hne
        have h0 : (G.neighborFinset v ∩ U).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          intro hw
          obtain ⟨w, hw'⟩ := hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw'
          exact hindep hv hw'.2 (G.ne_of_adj hw'.1) hw'.1
        have hq0 : U.card / m = 0 := by rw [← hdegU v hv, h0]
        have hltm : U.card < m := (Nat.div_eq_zero_iff_lt hm0).mp hq0
        rw [Nat.mod_eq_of_lt hltm]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp
    · have hss : U ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hUW, hUe⟩
      by_cases hne : U.Nonempty
      · have hdU : ∀ v ∈ U, W.card / m ≤ (G.neighborFinset v ∩ W).card := by
          intro v hv
          rw [hdegU v hv]
        exact dbcpm_card_le_mod hm0 (hshift U (W.card / m) hss hne hindep hdU)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp

/-- Degree bounds on parts of a cut-potential maximizing partition (arXiv:2612.15724 Lemma 2.1). -/
theorem degree_bounds_from_cut_potential_maximization
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hcard : Fintype.card V = k * m)
    (hdeg : G.maxDegree ≤ k - 1)
    (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hcover : V₁ ∪ V₂ = Finset.univ)
    (hne₁ : V₁.Nonempty) (hne₂ : V₂.Nonempty)
    (hmax : ∀ W₁ W₂ : Finset V, Disjoint W₁ W₂ → W₁ ∪ W₂ = Finset.univ → W₁.Nonempty → W₂.Nonempty →
      cut_potential G (m : ℤ) W₁ W₂ ≤ cut_potential G (m : ℤ) V₁ V₂) :
    ∀ W ∈ ({V₁, V₂} : Finset (Finset V)),
      let k_i := W.card / m
      let r_i := W.card % m
      let Δ_i := (G.induce (W : Set V)).maxDegree
      (Δ_i ≤ k_i ∧ (2 ≤ W.card → r_i ≤ m / 2 → Δ_i ≤ k_i - 1)) ∧
      (∀ U ⊆ W, G.IsIndepSet (U : Set V) → (∀ v ∈ U, (G.neighborFinset v ∩ W).card = k_i) → U.card ≤ r_i) := by
  intro W hW
  have hsw : cut_potential G (m : ℤ) V₁ V₂ = cut_potential G (m : ℤ) V₂ V₁ :=
    dbcpm_swap G (m : ℤ) V₁ V₂
  have hmax' : ∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → A.Nonempty →
      B.Nonempty → cut_potential G (m : ℤ) A B ≤ cut_potential G (m : ℤ) V₂ V₁ := by
    intro A B hd hc hn1 hn2
    have h := hmax B A hd.symm (by rw [Finset.union_comm]; exact hc) hn2 hn1
    rw [dbcpm_swap G (m : ℤ) B A, hsw] at h
    exact h
  have hshift : ∀ (U : Finset V) (d : ℕ), U ⊂ W → U.Nonempty → G.IsIndepSet (U : Set V) →
      (∀ v ∈ U, d ≤ (G.neighborFinset v ∩ W).card) →
      (U.card : ℤ) ≤ 2 * ((W.card : ℤ) - (m : ℤ) * (d : ℤ)) - (m : ℤ) := by
    intro U d hss hne hind hd
    rcases Finset.mem_insert.mp hW with h | h
    · rw [h] at hss hd ⊢
      exact cut_potential_independent_set_shift_bound G hk hm hcard hdeg V₁ V₂ hdisj hcover
        hne₁ hne₂ hmax U hss hne hind hd
    · rw [Finset.mem_singleton.mp h] at hss hd ⊢
      exact cut_potential_independent_set_shift_bound G hk hm hcard hdeg V₂ V₁
        hdisj.symm (by rw [Finset.union_comm]; exact hcover) hne₂ hne₁ hmax' U hss hne hind hd
  exact dbcpm_part G hm W hshift
