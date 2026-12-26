import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlphaK
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsKBoundedIndep

/-!
# fractional_k_independent_coloring_lemma

Topic: graphs   Node: 28c1576c65c0

Provenance: formalization of a published result. Source: arXiv:2612.41282, Section 2, Lemma

Let G be a finite simple graph and let k, m be natural numbers with m ≥ 1. If a : V → ℕ satisfies a v ≤ m for all v, and every vertex v with a v > 0 satisfies the degree condition ∑ u ∈ N(v), a u < (k + 1) * (m - a v + 1), then the k-independence number of G satisfies α_k(G) ≥ (1/m) * ∑ v, a v.
-/

private noncomputable def fractional_k_independent_coloring_lemma_coll
    {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Finset C) : ℤ :=
  ∑ w : V, ∑ u ∈ G.neighborFinset w, ((f w ∩ f u).card : ℤ)

private lemma fractional_k_independent_coloring_lemma_coll_update
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Finset C) (v : V) (S' : Finset C) :
    fractional_k_independent_coloring_lemma_coll G (Function.update f v S')
      - fractional_k_independent_coloring_lemma_coll G f
      = 2 * ∑ u ∈ G.neighborFinset v,
          (((S' ∩ f u).card : ℤ) - ((f v ∩ f u).card : ℤ)) := by
  classical
  let row : (V → Finset C) → V → ℤ := fun g w =>
    ∑ u ∈ G.neighborFinset w, ((g w ∩ g u).card : ℤ)
  have hcoll : ∀ g, fractional_k_independent_coloring_lemma_coll G g = ∑ w : V, row g w := by
    intro g; rfl
  rw [hcoll, hcoll]
  rw [← Finset.sum_sub_distrib]
  let f' : V → Finset C := Function.update f v S'
  have hrow_v : row f' v - row f v =
      ∑ u ∈ G.neighborFinset v, (((S' ∩ f u).card : ℤ) - ((f v ∩ f u).card : ℤ)) := by
    simp only [row, f']
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have huv : u ≠ v := by
      intro h; rw [h] at hu
      exact (SimpleGraph.notMem_neighborFinset_self G v) hu
    simp [huv]
  have hrow_neigh : ∀ w ∈ G.neighborFinset v,
      row f' w - row f w =
        ((f w ∩ S').card : ℤ) - ((f w ∩ f v).card : ℤ) := by
    intro w hw
    have hwv : w ≠ v := by
      intro h; rw [h] at hw
      exact (SimpleGraph.notMem_neighborFinset_self G v) hw
    have hvw : v ∈ G.neighborFinset w := by
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.adj_comm G v w).mp (by rwa [SimpleGraph.mem_neighborFinset] at hw)
    have hfv : f' w = f w := by simp [f', hwv]
    have hv' : f' v = S' := by simp [f']
    have hsplit' : row f' w =
        ((f w ∩ S').card : ℤ) + ∑ u ∈ (G.neighborFinset w).erase v,
          ((f' w ∩ f' u).card : ℤ) := by
      simp only [row]
      rw [← Finset.add_sum_erase (G.neighborFinset w) (fun u => ((f' w ∩ f' u).card : ℤ)) hvw]
      simp [hfv, hv']
    have hsplit : row f w =
        ((f w ∩ f v).card : ℤ) + ∑ u ∈ (G.neighborFinset w).erase v,
          ((f w ∩ f u).card : ℤ) := by
      simp only [row]
      rw [← Finset.add_sum_erase (G.neighborFinset w) (fun u => ((f w ∩ f u).card : ℤ)) hvw]
    rw [hsplit', hsplit]
    have herase : ∑ u ∈ (G.neighborFinset w).erase v,
          ((f' w ∩ f' u).card : ℤ)
        = ∑ u ∈ (G.neighborFinset w).erase v,
          ((f w ∩ f u).card : ℤ) := by
      apply Finset.sum_congr rfl
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hfu : f' u = f u := by simp [f', huv]
      simp [hfv, hfu]
    rw [herase]
    ring
  have hzero : ∀ w ∉ insert v (G.neighborFinset v), row f' w - row f w = 0 := by
    intro w hw
    have hwv : w ≠ v := by
      intro h
      apply hw
      rw [h]
      exact Finset.mem_insert_self v (G.neighborFinset v)
    have hwn : w ∉ G.neighborFinset v := by
      intro h; exact hw (Finset.mem_insert_of_mem h)
    have hnotadj : ¬ G.Adj w v := by
      intro h
      apply hwn
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.adj_comm G w v).mp h
    have hfw : f' w = f w := by simp [f', hwv]
    have hrow : row f' w = row f w := by
      simp only [row]
      apply Finset.sum_congr rfl
      intro u hu
      have huv : u ≠ v := by
        intro h; rw [h] at hu
        have : G.Adj w v := by
          rwa [SimpleGraph.mem_neighborFinset] at hu
        exact hnotadj this
      have hfu : f' u = f u := by simp [f', huv]
      simp [hfw, hfu]
    rw [hrow, sub_self]
  have hsum_support :
      ∑ w : V, (row f' w - row f w)
        = ∑ w ∈ insert v (G.neighborFinset v), (row f' w - row f w) := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp
    · intro w hw hnot
      exact hzero w hnot
  rw [hsum_support]
  have hvnotmem : v ∉ G.neighborFinset v := SimpleGraph.notMem_neighborFinset_self G v
  rw [Finset.sum_insert hvnotmem, hrow_v]
  have hsum_neigh :
      ∑ w ∈ G.neighborFinset v, (row f' w - row f w)
        = ∑ w ∈ G.neighborFinset v, (((f w ∩ S').card : ℤ) - ((f w ∩ f v).card : ℤ)) := by
    apply Finset.sum_congr rfl
    intro w hw
    exact hrow_neigh w hw
  rw [hsum_neigh]
  have hsymm :
      ∑ w ∈ G.neighborFinset v, (((f w ∩ S').card : ℤ) - ((f w ∩ f v).card : ℤ))
        = ∑ u ∈ G.neighborFinset v, (((S' ∩ f u).card : ℤ) - ((f v ∩ f u).card : ℤ)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.inter_comm (f u) S', Finset.inter_comm (f u) (f v)]
  rw [hsymm]
  ring

private lemma fractional_k_independent_coloring_lemma_sum_inter_card
    {V C : Type*} [DecidableEq C]
    (N : Finset V) (f : V → Finset C) (S : Finset C) :
    (∑ u ∈ N, ((S ∩ f u).card : ℤ))
      = ∑ c ∈ S, (((N.filter (fun u => c ∈ f u)).card : ℤ)) := by
  classical
  have h1 : ∀ u ∈ N, ((S ∩ f u).card : ℤ)
      = ∑ c ∈ S, (if c ∈ f u then (1 : ℤ) else 0) := by
    intro u hu
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter]
    simp
  calc
    (∑ u ∈ N, ((S ∩ f u).card : ℤ))
        = ∑ u ∈ N, ∑ c ∈ S, (if c ∈ f u then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro u hu
          exact h1 u hu
    _ = ∑ c ∈ S, ∑ u ∈ N, (if c ∈ f u then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ c ∈ S, (((N.filter (fun u => c ∈ f u)).card : ℤ)) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [← Finset.sum_boole (p := fun u => c ∈ f u) (s := N)]

private lemma fractional_k_independent_coloring_lemma_delta_color
    {V C : Type*} [DecidableEq C]
    (N : Finset V) (f : V → Finset C) (S : Finset C) {c c' : C}
    (hc : c ∈ S) (hc' : c' ∉ S) :
    (∑ u ∈ N, (((insert c' (S.erase c) ∩ f u).card : ℤ)
        - ((S ∩ f u).card : ℤ)))
      = (((N.filter (fun u => c' ∈ f u)).card : ℤ))
        - (((N.filter (fun u => c ∈ f u)).card : ℤ)) := by
  classical
  have hc'erase : c' ∉ S.erase c := by
    intro h; exact hc' (Finset.mem_of_mem_erase h)
  have hsumS' : (∑ u ∈ N, (((insert c' (S.erase c)) ∩ f u).card : ℤ))
      = ∑ x ∈ insert c' (S.erase c),
          (((N.filter (fun u => x ∈ f u)).card : ℤ)) := by
    exact fractional_k_independent_coloring_lemma_sum_inter_card N f (insert c' (S.erase c))
  have hsumS : (∑ u ∈ N, ((S ∩ f u).card : ℤ))
      = ∑ x ∈ S, (((N.filter (fun u => x ∈ f u)).card : ℤ)) := by
    exact fractional_k_independent_coloring_lemma_sum_inter_card N f S
  rw [Finset.sum_sub_distrib]
  rw [hsumS', hsumS]
  have hsplit : ∑ x ∈ insert c' (S.erase c),
        (((N.filter (fun u => x ∈ f u)).card : ℤ))
      = (((N.filter (fun u => c' ∈ f u)).card : ℤ))
        + ∑ x ∈ S.erase c, (((N.filter (fun u => x ∈ f u)).card : ℤ)) := by
    rw [Finset.sum_insert hc'erase]
  rw [hsplit]
  have herase : (((N.filter (fun u => c ∈ f u)).card : ℤ))
      + ∑ x ∈ S.erase c, (((N.filter (fun u => x ∈ f u)).card : ℤ))
      = ∑ x ∈ S, (((N.filter (fun u => x ∈ f u)).card : ℤ)) := by
    exact Finset.add_sum_erase S (fun x => (((N.filter (fun u => x ∈ f u)).card : ℤ))) hc
  rw [← herase]
  ring

/-- Fractional k-independent coloring lemma giving a lower bound on the k-independence number. -/
theorem fractional_k_independent_coloring_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (m : ℕ) (hm : 1 ≤ m)
    (a : V → ℕ) (ha_le : ∀ v, a v ≤ m)
    (h_deg : ∀ v, 0 < a v → ∑ u ∈ G.neighborFinset v, a u < (k + 1) * (m - a v + 1)) :
    (simple_graph_alpha_k G k : ℝ) ≥ (1 / (m : ℝ)) * ∑ v, (a v : ℝ) := by
  classical
  let Valid : Finset (V → Finset (Fin m)) :=
    Finset.univ.filter (fun f => ∀ v, (f v).card = a v)
  have hValid_nonempty : Valid.Nonempty := by
    have hsub : ∀ v, ∃ s : Finset (Fin m), s.card = a v := by
      intro v
      have hle : a v ≤ (Finset.univ : Finset (Fin m)).card := by
        simpa using ha_le v
      obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hle
      exact ⟨s, hsc⟩
    choose f hf using hsub
    refine ⟨f, ?_⟩
    simp [Valid, hf]
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ :=
    Finset.exists_min_image Valid
      (fun f => fractional_k_independent_coloring_lemma_coll G f) hValid_nonempty
  have hf₀_valid : ∀ v, (f₀ v).card = a v := by
    have := hf₀_mem
    simpa [Valid] using this
  have hgood : ∀ v c, c ∈ f₀ v →
      ((G.neighborFinset v).filter (fun u => c ∈ f₀ u)).card ≤ k := by
    intro v c hc
    by_contra hbad
    have hTgt : k < ((G.neighborFinset v).filter (fun u => c ∈ f₀ u)).card :=
      Nat.lt_of_not_ge hbad
    have hpos : 0 < a v := by
      rw [← hf₀_valid v]
      exact Finset.card_pos.mpr ⟨c, hc⟩
    let N : Finset V := G.neighborFinset v
    let S : Finset (Fin m) := f₀ v
    let T : Fin m → ℤ := fun x => (((N.filter (fun u => x ∈ f₀ u)).card : ℕ) : ℤ)
    have hdegN : ∑ u ∈ N, a u < (k + 1) * (m - a v + 1) := by
      simpa [N] using h_deg v hpos
    have hsumT : ∑ x : Fin m, T x = ∑ u ∈ N, (a u : ℤ) := by
      have h := fractional_k_independent_coloring_lemma_sum_inter_card N f₀
        (Finset.univ : Finset (Fin m))
      have hleft : (∑ u ∈ N, (((Finset.univ : Finset (Fin m)) ∩ f₀ u).card : ℤ))
          = ∑ u ∈ N, (a u : ℤ) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.univ_inter, hf₀_valid u]
      have hright : (∑ x ∈ (Finset.univ : Finset (Fin m)), T x)
          = ∑ x : Fin m, T x := rfl
      rw [hright] at h
      exact h.symm.trans hleft
    have hsum_lt : ∑ x : Fin m, T x < (((k + 1) * (m - a v + 1) : ℕ) : ℤ) := by
      rw [hsumT]
      exact_mod_cast hdegN
    have hTc_ge : (((k + 1 : ℕ) : ℤ)) ≤ T c := by
      have hle : k + 1 ≤ ((G.neighborFinset v).filter (fun u => c ∈ f₀ u)).card :=
        Nat.succ_le_of_lt hTgt
      simpa [T, N] using (show (((k + 1 : ℕ) : ℤ)) ≤
        ((((G.neighborFinset v).filter (fun u => c ∈ f₀ u)).card : ℕ) : ℤ) by
          exact_mod_cast hle)
    have hS_card : S.card = a v := by simpa [S] using hf₀_valid v
    by_cases hmax : a v = m
    · have hTc_le : T c ≤ ∑ u ∈ N, (a u : ℤ) := by
        have hTform : T c = ∑ u ∈ N, (if c ∈ f₀ u then (1 : ℤ) else 0) := by
          have hboole := Finset.sum_boole (R := ℤ) (p := fun u => c ∈ f₀ u) (s := N)
          simp only [T]
          exact hboole.symm
        rw [hTform]
        apply Finset.sum_le_sum
        intro u hu
        by_cases hcu : c ∈ f₀ u
        · rw [if_pos hcu]
          have hcardpos : 0 < (f₀ u).card := Finset.card_pos.mpr ⟨c, hcu⟩
          rw [hf₀_valid u] at hcardpos
          exact_mod_cast (show 1 ≤ a u from Nat.succ_le_of_lt hcardpos)
        · rw [if_neg hcu]
          simp
      have hbound : (((k + 1) * (m - a v + 1) : ℕ) : ℤ) = (k + 1 : ℤ) := by
        simp [hmax]
      linarith
    · have ha_lt_m : a v < m := lt_of_le_of_ne (ha_le v) hmax
      have hssub : S ⊂ (Finset.univ : Finset (Fin m)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ S, ?_⟩
        intro hSuniv
        have hcarduniv : S.card = m := by
          rw [hSuniv]
          simpa using (Finset.card_univ : (Finset.univ : Finset (Fin m)).card = m)
        omega
      have hnatB : m - a v + 1 = (m - a v) + 1 := by omega
      have hB_eq : (((k + 1) * (m - a v + 1) : ℕ) : ℤ)
          = ((k + 1 : ℕ) : ℤ) * ((m - a v : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) := by
        rw [hnatB, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      have herase_sum : T c + ∑ x ∈ (Finset.univ : Finset (Fin m)).erase c, T x
          = ∑ x : Fin m, T x := by
        exact Finset.add_sum_erase (Finset.univ : Finset (Fin m)) T (Finset.mem_univ c)
      have hupper_erase : ∑ x ∈ (Finset.univ : Finset (Fin m)).erase c, T x
          < ((k + 1 : ℕ) : ℤ) * ((m - a v : ℕ) : ℤ) := by
        linarith
      let Cands : Finset (Fin m) := (Finset.univ : Finset (Fin m)) \ S
      have hCands_subset : Cands ⊆ (Finset.univ : Finset (Fin m)).erase c := by
        intro x hx
        rw [Finset.mem_erase]
        rw [Finset.mem_sdiff] at hx
        refine ⟨?_, Finset.mem_univ x⟩
        intro hxc
        apply hx.2
        rw [hxc]
        exact hc
      have hupper_cands : ∑ x ∈ Cands, T x
          ≤ ∑ x ∈ (Finset.univ : Finset (Fin m)).erase c, T x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hCands_subset
        intro x hx hxnot
        positivity
      have hupper_cands_lt : ∑ x ∈ Cands, T x
          < ((k + 1 : ℕ) : ℤ) * ((m - a v : ℕ) : ℤ) :=
        lt_of_le_of_lt hupper_cands hupper_erase
      have hCands_card : Cands.card = m - a v := by
        simp [Cands, Finset.card_sdiff, S, hf₀_valid v]
      have hexists : ∃ c' ∈ Cands, T c' < T c := by
        by_contra hno
        have hge : ∀ x ∈ Cands, ((k + 1 : ℕ) : ℤ) ≤ T x := by
          intro x hx
          have hle : T c ≤ T x := by
            exact not_lt.mp (fun hlt => hno ⟨x, hx, hlt⟩)
          linarith
        have hlower : ((Cands.card : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ)
            ≤ ∑ x ∈ Cands, T x := by
          calc
            ((Cands.card : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ)
                = ∑ x ∈ Cands, ((k + 1 : ℕ) : ℤ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ Cands, T x := by
                  apply Finset.sum_le_sum
                  intro x hx
                  exact hge x hx
        rw [hCands_card] at hlower
        linarith
      obtain ⟨c', hc'Cands, hTlt⟩ := hexists
      have hc'not : c' ∉ S := by
        have := hc'Cands
        rw [Finset.mem_sdiff] at this
        exact this.2
      let S' : Finset (Fin m) := insert c' (S.erase c)
      have hc'erase : c' ∉ S.erase c := by
        intro h; exact hc'not (Finset.mem_of_mem_erase h)
      have hS'_card : S'.card = S.card := by
        simp only [S']
        rw [Finset.card_insert_of_notMem hc'erase, Finset.card_erase_add_one hc]
      let f' : V → Finset (Fin m) := Function.update f₀ v S'
      have hvalid_f' : f' ∈ Valid := by
        simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u
        by_cases huv : u = v
        · have hupd : f' u = S' := by simp [f', huv]
          rw [hupd, hS'_card, huv]
          exact hS_card
        · simp [f', huv, hf₀_valid u]
      have hmin := hf₀_min f' hvalid_f'
      have hdelta_coll := fractional_k_independent_coloring_lemma_coll_update G f₀ v S'
      have hdelta_color := fractional_k_independent_coloring_lemma_delta_color
        N f₀ S hc hc'not
      have hlocal : (∑ u ∈ N, (((S' ∩ f₀ u).card : ℤ)
          - ((f₀ v ∩ f₀ u).card : ℤ))) = T c' - T c := by
        simpa [S, T, S'] using hdelta_color
      have hdiff_lt : fractional_k_independent_coloring_lemma_coll G f'
          - fractional_k_independent_coloring_lemma_coll G f₀ < 0 := by
        calc
          fractional_k_independent_coloring_lemma_coll G f'
              - fractional_k_independent_coloring_lemma_coll G f₀
              = 2 * ∑ u ∈ G.neighborFinset v,
                  (((S' ∩ f₀ u).card : ℤ) - ((f₀ v ∩ f₀ u).card : ℤ)) := by
                    simpa [f'] using hdelta_coll
          _ = 2 * (T c' - T c) := by rw [hlocal]
          _ < 0 := by linarith
      linarith
  let Scol : Fin m → Finset V := fun c => Finset.univ.filter (fun v => c ∈ f₀ v)
  have hScol_indep : ∀ c : Fin m, simple_graph_is_k_bounded_indep G k (Scol c) := by
    intro c
    intro v hv
    have hcv : c ∈ f₀ v := by
      have := hv
      simp [Scol] at this
      exact this
    have hfilter_eq : G.neighborFinset v ∩ Scol c
        = (G.neighborFinset v).filter (fun u => c ∈ f₀ u) := by
      ext u
      simp [Scol]
    rw [hfilter_eq]
    exact hgood v c hcv
  have hsum_colors : ∑ c : Fin m, (Scol c).card = ∑ v : V, a v := by
    calc
      ∑ c : Fin m, (Scol c).card
          = ∑ c : Fin m, ∑ v : V, (if c ∈ f₀ v then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro c hc
            have hb := (Finset.sum_boole (R := ℕ) (p := fun v => c ∈ f₀ v)
              (s := (Finset.univ : Finset V))).symm
            simpa [Scol] using hb
      _ = ∑ v : V, ∑ c : Fin m, (if c ∈ f₀ v then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ v : V, (f₀ v).card := by
            apply Finset.sum_congr rfl
            intro v hv
            have hb := (Finset.sum_boole (R := ℕ) (p := fun c => c ∈ f₀ v)
              (s := (Finset.univ : Finset (Fin m)))).symm
            simpa using hb
      _ = ∑ v : V, a v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hf₀_valid v
  have huniv_nonempty : (Finset.univ : Finset (Fin m)).Nonempty := by
    refine ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨cstar, hcstar_mem, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun c => (Scol c).card) huniv_nonempty
  have htotal_le : ∑ v : V, a v ≤ m * (Scol cstar).card := by
    rw [← hsum_colors]
    have hsum_le : ∑ c : Fin m, (Scol c).card ≤ ∑ c : Fin m, (Scol cstar).card := by
      apply Finset.sum_le_sum
      intro c hc
      exact hcmax c (Finset.mem_univ c)
    have hconst : ∑ c : Fin m, (Scol cstar).card = m * (Scol cstar).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp
    rwa [hconst] at hsum_le
  have hle_alpha : (Scol cstar).card ≤ simple_graph_alpha_k G k := by
    let A : Set ℕ := {n | ∃ T : Finset V, simple_graph_is_k_bounded_indep G k T ∧ T.card = n}
    have hA_bdd : BddAbove A := by
      refine ⟨(Finset.univ : Finset V).card, ?_⟩
      rintro n ⟨T, hT, rfl⟩
      exact Finset.card_le_univ T
    have hmem : (Scol cstar).card ∈ A := ⟨Scol cstar, hScol_indep cstar, rfl⟩
    dsimp [simple_graph_alpha_k]
    exact le_csSup hA_bdd hmem
  have hle_alpha_real : ((Scol cstar).card : ℝ) ≤ (simple_graph_alpha_k G k : ℝ) := by
    exact_mod_cast hle_alpha
  have htotal_le_real : (∑ v : V, (a v : ℝ)) ≤ (m : ℝ) * ((Scol cstar).card : ℝ) := by
    exact_mod_cast htotal_le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have havg_le : (1 / (m : ℝ)) * ∑ v : V, (a v : ℝ) ≤ ((Scol cstar).card : ℝ) := by
    calc
      (1 / (m : ℝ)) * ∑ v : V, (a v : ℝ)
          ≤ (1 / (m : ℝ)) * ((m : ℝ) * ((Scol cstar).card : ℝ)) := by
            exact mul_le_mul_of_nonneg_left htotal_le_real hinv_nonneg
      _ = ((Scol cstar).card : ℝ) := by
            field_simp [ne_of_gt hmR]
  exact le_trans havg_le hle_alpha_real
