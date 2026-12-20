import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalPiCovers
import AFTD.Kb.Tcs.MinimalPiCoversEmpty

/-!
# hypergraph_minimal_pi_covers_le_choose_mul_pow

Topic: combinatorics   Node: cdf370f33e38

Provenance: helper lemma. arXiv:2612.27071

For any $k$-uniform hypergraph $\mathcal{F}$ and $p \le k$, the number of minimal $(p,i)$-covers satisfies $|\mathcal{C}_{p,i}(\mathcal{F})| \le \binom{k}{p} k^i$.
-/

open Finset in
noncomputable def hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p : ℕ) (e₀ : Finset V) (S : Finset V) : Finset V :=
  if h : ∃ f ∈ F, (S ∩ f).card < p then Classical.choose h else e₀

open Finset in
lemma hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge_mem
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p : ℕ) {e₀ : Finset V} (he₀ : e₀ ∈ F)
    (S : Finset V) : hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge F p e₀ S ∈ F := by
  classical
  dsimp [hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact he₀

open Finset in
lemma hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge_spec
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p : ℕ) (e₀ : Finset V)
    (S : Finset V) (h : ∃ f ∈ F, (S ∩ f).card < p) :
    (S ∩ hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge F p e₀ S).card < p := by
  classical
  dsimp [hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge]
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

open Finset in
noncomputable def hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs
    {V : Type*} [DecidableEq V] (G : Finset V → Finset V) (A : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | i + 1 => (hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i).biUnion
      (fun l => (G (A ∪ l.toFinset)).image (fun x => l ++ [x]))

open Finset in
lemma hypergraph_minimal_pi_covers_le_choose_mul_pow_card_valid_seqs_le
    {V : Type*} [DecidableEq V] (G : Finset V → Finset V) (A : Finset V) (k : ℕ)
    (hG : ∀ S, (G S).card ≤ k) (i : ℕ) :
    (hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i).card ≤ k ^ i := by
  induction' i with i ih
  · simp [hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs]
  · rw [hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs, pow_succ]
    apply le_trans (card_biUnion_le)
    have : ∑ l ∈ hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i,
             ((G (A ∪ l.toFinset)).image (fun x => l ++ [x])).card ≤
           ∑ l ∈ hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i, k := by
      apply sum_le_sum
      intro l _
      apply le_trans (card_image_le)
      exact hG (A ∪ l.toFinset)
    apply le_trans this
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right k ih

open Finset in
lemma hypergraph_minimal_pi_covers_le_choose_mul_pow_exists_seq
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (p i : ℕ) {e₀ : Finset V} (he₀ : e₀ ∈ F)
    {C : Finset V} (hC : C ∈ minimal_pi_covers F p i)
    {A : Finset V} (hAC : A ⊆ C) (hAcard : A.card = p) :
    ∀ m ≤ i, ∃ l ∈ hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs
      (hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge F p e₀) A m,
      A ∪ l.toFinset ⊆ C ∧ (A ∪ l.toFinset).card = p + m := by
  classical
  rw [minimal_pi_covers, mem_filter] at hC
  rcases hC with ⟨_, hCcard, hCcover, hCmin⟩
  intro m hm
  induction' m with m ih
  · refine ⟨[], by simp [hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs], ?_, ?_⟩
    · simpa using hAC
    · simpa using hAcard
  · rcases ih (by omega) with ⟨l, hl, hsub, hcard⟩
    have hlt : (A ∪ l.toFinset).card < C.card := by
      rw [hcard, hCcard]
      omega
    have hss : (A ∪ l.toFinset) ⊂ C :=
      hsub.ssubset_of_ne (by intro heq; rw [heq] at hlt; omega)
    rcases hCmin (A ∪ l.toFinset) hss with ⟨f, hfF, hf_lt⟩
    have hex : ∃ f ∈ F, ((A ∪ l.toFinset) ∩ f).card < p := ⟨f, hfF, hf_lt⟩
    set G_edge := hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge F p e₀ (A ∪ l.toFinset)
    have hG_mem : G_edge ∈ F :=
      hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge_mem F p he₀ (A ∪ l.toFinset)
    have hG_lt : ((A ∪ l.toFinset) ∩ G_edge).card < p :=
      hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge_spec F p e₀ (A ∪ l.toFinset) hex
    have hC_cov_G : p ≤ (C ∩ G_edge).card := hCcover G_edge hG_mem
    have hlt_inter : ((A ∪ l.toFinset) ∩ G_edge).card < (C ∩ G_edge).card := by omega
    have hsub_inter : (A ∪ l.toFinset) ∩ G_edge ⊆ C ∩ G_edge := inter_subset_inter_right hsub
    have hss_inter : (A ∪ l.toFinset) ∩ G_edge ⊂ C ∩ G_edge :=
      hsub_inter.ssubset_of_ne (by intro heq; rw [heq] at hlt_inter; omega)
    rcases exists_of_ssubset hss_inter with ⟨x, hxCG, hxSG⟩
    rw [mem_inter] at hxCG
    have hxG : x ∈ G_edge := hxCG.2
    have hxC : x ∈ C := hxCG.1
    have hxS : x ∉ A ∪ l.toFinset := fun h => hxSG (mem_inter.mpr ⟨h, hxG⟩)
    refine ⟨l ++ [x], ?_, ?_, ?_⟩
    · rw [hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs, mem_biUnion]
      refine ⟨l, hl, ?_⟩
      rw [mem_image]
      exact ⟨x, hxG, rfl⟩
    · have : A ∪ (l ++ [x]).toFinset = (A ∪ l.toFinset) ∪ {x} := by simp
      rw [this, union_subset_iff]
      exact ⟨hsub, singleton_subset_iff.mpr hxC⟩
    · have : A ∪ (l ++ [x]).toFinset = (A ∪ l.toFinset) ∪ {x} := by simp
      rw [this, card_union_of_disjoint (disjoint_singleton_right.mpr hxS), card_singleton, hcard]
      omega

/-- The number of minimal (p,i)-covers of a k-uniform hypergraph is at most Nat.choose k p * k^i. -/
theorem hypergraph_minimal_pi_covers_le_choose_mul_pow
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (k p i : ℕ)
    (hk : p ≤ k) (hunif : ∀ f ∈ F, f.card = k) :
    (minimal_pi_covers F p i).card ≤ Nat.choose k p * k ^ i := by
  classical
  open Finset in
  rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · rcases eq_or_ne (p + i) 0 with h0 | h0
    · have hp : p = 0 := by omega
      have hi : i = 0 := by omega
      subst hp hi
      have hle : minimal_pi_covers (∅ : Finset (Finset V)) 0 0 ⊆
          ((∅ : Finset (Finset V)).biUnion id).powerset := by
        intro C hC
        rw [minimal_pi_covers, mem_filter] at hC
        exact hC.1
      simp only [biUnion_empty, powerset_empty] at hle
      have hcard := card_le_card hle
      simp only [card_singleton] at hcard
      simp only [Nat.choose_zero_right, pow_zero, mul_one]
      exact hcard
    · rw [minimal_pi_covers_empty p i (Nat.pos_of_ne_zero h0)]
      simp
  · set G := hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge F p e₀
    set U := (e₀.powersetCard p).biUnion (fun A =>
      (hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i).image (fun l => A ∪ l.toFinset))
    have h_sub : minimal_pi_covers F p i ⊆ U := by
      intro C hC
      have hC' := hC
      rw [minimal_pi_covers, mem_filter] at hC'
      rcases hC' with ⟨_, hCcard, hCcover, _⟩
      have hpe₀ : p ≤ (C ∩ e₀).card := hCcover e₀ he₀
      rcases le_card_iff_exists_subset_card.mp hpe₀ with ⟨A, hAsub, hAcard⟩
      have hAe₀ : A ⊆ e₀ := hAsub.trans (inter_subset_right)
      have hAC : A ⊆ C := hAsub.trans (inter_subset_left)
      have hAmem : A ∈ e₀.powersetCard p := by
        rw [mem_powersetCard]
        exact ⟨hAe₀, hAcard⟩
      rcases hypergraph_minimal_pi_covers_le_choose_mul_pow_exists_seq
        F p i he₀ hC hAC hAcard i le_rfl with ⟨l, hl, hsub, hcard⟩
      have hseq : A ∪ l.toFinset = C := by
        apply eq_of_subset_of_card_le hsub
        rw [hcard, hCcard]
      rw [mem_biUnion]
      refine ⟨A, hAmem, ?_⟩
      rw [mem_image]
      refine ⟨l, hl, hseq⟩
    have hcard_le := card_le_card h_sub
    apply le_trans hcard_le
    apply le_trans (card_biUnion_le)
    have hG_card : ∀ S, (G S).card ≤ k := by
      intro S
      have hmem := hypergraph_minimal_pi_covers_le_choose_mul_pow_witness_edge_mem F p he₀ S
      rw [hunif (G S) hmem]
    have hsum_le : ∑ A ∈ e₀.powersetCard p,
        ((hypergraph_minimal_pi_covers_le_choose_mul_pow_valid_seqs G A i).image (fun l => A ∪ l.toFinset)).card ≤
        ∑ A ∈ e₀.powersetCard p, k ^ i := by
      apply sum_le_sum
      intro A _
      apply le_trans (card_image_le)
      exact hypergraph_minimal_pi_covers_le_choose_mul_pow_card_valid_seqs_le G A k hG_card i
    apply le_trans hsum_le
    rw [sum_const, smul_eq_mul]
    rw [card_powersetCard, hunif e₀ he₀]
