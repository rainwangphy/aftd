import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphOutDegreeSubsetLe
import AFTD.Kb.Tcs.DigraphOutDegreeSumDisjointParts
import AFTD.Kb.Tcs.DigraphOutDegree
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.DigraphOutDegreeLastPartGe

/-!
# digraph_extension_disjoint_high_out_degree_partition

Topic: graphs   Node: e0062bca4d0b

Provenance: formalization of a published result. Source: arXiv:2612.24977 Lemma 3 -- A linear bound for a digraph splitting problem of Alon

Let D be a finite loopless directed graph on vertex set V, and let d be a family of positive integers indexed by Fin r with r > 0 such that the minimum out-degree of D is at least 1 + ∑_{i} (d i - 1). If U is a family of pairwise disjoint nonempty subsets of V such that each induced subdigraph D[U i] has minimum out-degree at least d i, then there exists a partition of V into pairwise disjoint subsets V_parts i such that U i ⊆ V_parts i and each induced subdigraph D[V_parts i] has minimum out-degree at least d i for each i.
-/

open Classical

def digraph_extension_disjoint_high_out_degree_partition_isValidTuple {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (d : Fin (k + 1) → ℕ) (U : Fin (k + 1) → Finset V)
    (W : Fin k → Finset V) : Prop :=
  (∀ i : Fin k, U i.castSucc ⊆ W i) ∧
  (∀ i j : Fin k, i ≠ j → Disjoint (W i) (W j)) ∧
  (∀ i : Fin k, Disjoint (W i) (U (Fin.last k))) ∧
  (∀ i : Fin k, ∀ u ∈ W i, d i.castSucc ≤ ((W i).filter (D.Adj u)).card)

lemma digraph_extension_disjoint_high_out_degree_partition_isValidTuple_base {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (d : Fin (k + 1) → ℕ) (U : Fin (k + 1) → Finset V)
    (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hU_deg : ∀ i, ∀ u ∈ U i, d i ≤ ((U i).filter (D.Adj u)).card) :
    digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U (fun i => U i.castSucc) := by
  refine ⟨fun i => subset_rfl, ?_, ?_, ?_⟩
  · intro i j hij
    exact hU_disj i.castSucc j.castSucc (by intro h; exact hij (Fin.castSucc_inj.mp h))
  · intro i
    exact hU_disj i.castSucc (Fin.last k) (ne_of_lt (Fin.castSucc_lt_last i))
  · intro i u hu
    exact hU_deg i.castSucc u hu

lemma digraph_extension_disjoint_high_out_degree_partition_isValidTuple_insert {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (d : Fin (k + 1) → ℕ) (U : Fin (k + 1) → Finset V)
    (W : Fin k → Finset V) (hW : digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U W)
    (j0 : Fin k) (v : V)
    (hv_not_mem : ∀ i : Fin k, v ∉ W i)
    (hv_not_last : v ∉ U (Fin.last k))
    (hv_deg : d j0.castSucc ≤ ((W j0).filter (D.Adj v)).card) :
    digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U (fun i => if i = j0 then insert v (W j0) else W i) := by
  obtain ⟨hU, hdisj, hlast, hdeg⟩ := hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · subst i; exact (hU j0).trans (Finset.subset_insert v (W j0))
    · exact hU i
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · subst i; subst j; exact (hij rfl).elim
    · subst i
      rw [Finset.disjoint_insert_left]
      exact ⟨hv_not_mem j, hdisj j0 j hij⟩
    · subst j
      rw [Finset.disjoint_insert_right]
      exact ⟨hv_not_mem i, hdisj i j0 hij⟩
    · exact hdisj i j hij
  · intro i
    dsimp only
    split_ifs with hi
    · subst i
      rw [Finset.disjoint_insert_left]
      exact ⟨hv_not_last, hlast j0⟩
    · exact hlast i
  · intro i u hu
    dsimp only at hu ⊢
    split_ifs at hu ⊢ with hi
    · subst i
      have hsub : W j0 ⊆ insert v (W j0) := Finset.subset_insert v (W j0)
      rw [Finset.mem_insert] at hu
      by_cases hvu : u = v
      · subst u
        exact le_trans hv_deg (digraph_out_degree_subset_le D hsub v)
      · have : u ∈ W j0 := Or.resolve_left hu hvu
        exact le_trans (hdeg j0 u this) (digraph_out_degree_subset_le D hsub u)
    · exact hdeg i u hu

lemma digraph_extension_disjoint_high_out_degree_partition_sum_insert_card {k : ℕ} {V : Type*} [DecidableEq V]
    (W : Fin k → Finset V) (j0 : Fin k) (v : V) (hv : v ∉ W j0) :
    ∑ i : Fin k, ((if i = j0 then insert v (W j0) else W i) : Finset V).card =
      (∑ i : Fin k, (W i).card) + 1 := by
  have h1 : ∑ i : Fin k, ((if i = j0 then insert v (W j0) else W i) : Finset V).card =
      ((if j0 = j0 then insert v (W j0) else W j0) : Finset V).card +
      ∑ i ∈ Finset.univ.erase j0, ((if i = j0 then insert v (W j0) else W i) : Finset V).card := by
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)).symm
  have h2 : ∑ i : Fin k, (W i).card =
      (W j0).card + ∑ i ∈ Finset.univ.erase j0, (W i).card := by
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)).symm
  rw [h1, h2]
  have hsame : ∀ i ∈ Finset.univ.erase j0,
      ((if i = j0 then insert v (W j0) else W i) : Finset V).card = (W i).card := by
    intro i hi
    have : i ≠ j0 := Finset.ne_of_mem_erase hi
    simp [this]
  rw [Finset.sum_congr rfl hsame]
  simp only [if_true]
  rw [Finset.card_insert_of_notMem hv]
  omega

lemma digraph_extension_disjoint_high_out_degree_partition_out_degree_sum
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {m : ℕ} (V_parts : Fin m → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (V_parts i) (V_parts j))
    (hcover : Finset.univ.biUnion V_parts = Finset.univ)
    (v : V) :
    digraph_out_degree D v = ∑ i, ((V_parts i).filter (D.Adj v)).card := by
  dsimp [digraph_out_degree]
  rw [← hcover]
  rw [Finset.filter_biUnion]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj i j hij)

lemma digraph_extension_disjoint_high_out_degree_partition_V_parts_disjoint {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin k → Finset V)
    (hW_disj : ∀ i j : Fin k, i ≠ j → Disjoint (W i) (W j)) :
    let V_parts : Fin (k + 1) → Finset V :=
      Fin.lastCases (Finset.univ \ Finset.univ.biUnion W) W
    ∀ i j : Fin (k + 1), i ≠ j → Disjoint (V_parts i) (V_parts j) := by
  intro V_parts i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j' =>
      dsimp [V_parts]
      rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Finset.disjoint_left]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      intro hxj
      have : x ∈ Finset.univ.biUnion W := Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', hxj⟩
      exact hx.2 this
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      dsimp [V_parts]
      rw [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [Finset.disjoint_left]
      intro x hxi
      rw [Finset.mem_sdiff]
      intro ⟨_, hx_not⟩
      have : x ∈ Finset.univ.biUnion W := Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hxi⟩
      exact hx_not this
    | cast j' =>
      dsimp [V_parts]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      have hne : i' ≠ j' := by
        intro heq
        subst heq
        exact hij rfl
      exact hW_disj i' j' hne

lemma digraph_extension_disjoint_high_out_degree_partition_V_parts_biUnion {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin k → Finset V) :
    let V_parts : Fin (k + 1) → Finset V :=
      Fin.lastCases (Finset.univ \ Finset.univ.biUnion W) W
    Finset.univ.biUnion V_parts = Finset.univ := by
  intro V_parts
  ext x
  simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, true_and]
  by_cases hx : x ∈ Finset.univ.biUnion W
  · rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨i, -, hi⟩
    refine ⟨i.castSucc, ?_⟩
    dsimp [V_parts]
    rw [Fin.lastCases_castSucc]
    exact hi
  · refine ⟨Fin.last k, ?_⟩
    dsimp [V_parts]
    rw [Fin.lastCases_last]
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, hx⟩

lemma digraph_extension_disjoint_high_out_degree_partition_V_parts_subset_U {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (U : Fin (k + 1) → Finset V)
    (W : Fin k → Finset V)
    (hUW : ∀ i : Fin k, U i.castSucc ⊆ W i)
    (hU_last : ∀ i : Fin k, Disjoint (W i) (U (Fin.last k))) :
    let V_parts : Fin (k + 1) → Finset V :=
      Fin.lastCases (Finset.univ \ Finset.univ.biUnion W) W
    ∀ i : Fin (k + 1), U i ⊆ V_parts i := by
  intro V_parts i
  induction i using Fin.lastCases with
  | last =>
    dsimp [V_parts]
    rw [Fin.lastCases_last]
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, -, hj⟩
    have := (Finset.disjoint_left.mp (hU_last j)) hj
    exact this hx
  | cast i' =>
    dsimp [V_parts]
    rw [Fin.lastCases_castSucc]
    exact hUW i'

/-- Extension of pairwise disjoint high out-degree vertex sets to a partition with the same minimum out-degree constraints. -/
theorem digraph_extension_disjoint_high_out_degree_partition
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (hloop : ∀ v : V, ¬ D.Adj v v)
    (r : ℕ) (hr : 0 < r)
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hdeg : ∀ v : V, 1 + ∑ i, (d i - 1) ≤ digraph_out_degree D v)
    (U : Fin r → Finset V)
    (hU_nonempty : ∀ i, (U i).Nonempty)
    (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hU_deg : ∀ i, ∀ u ∈ U i, d i ≤ ((U i).filter (D.Adj u)).card) :
    ∃ V_parts : Fin r → Finset V,
      (∀ i j, i ≠ j → Disjoint (V_parts i) (V_parts j)) ∧
      Finset.univ.biUnion V_parts = Finset.univ ∧
      (∀ i, U i ⊆ V_parts i) ∧
      (∀ i, ∀ v ∈ V_parts i, d i ≤ ((V_parts i).filter (D.Adj v)).card) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hr)
  have hbase : digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U (fun i => U i.castSucc) :=
    digraph_extension_disjoint_high_out_degree_partition_isValidTuple_base D k d U hU_disj hU_deg
  have hnonempty : (Finset.univ.filter (digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U)).Nonempty :=
    ⟨fun i => U i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase⟩⟩
  obtain ⟨W, hW_mem, hW_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter (digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U))
      (fun W => ∑ i, (W i).card) hnonempty
  rw [Finset.mem_filter] at hW_mem
  have hW_valid : digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U W := hW_mem.2
  let V_parts : Fin (k + 1) → Finset V :=
    Fin.lastCases (Finset.univ \ Finset.univ.biUnion W) W
  refine ⟨V_parts, ?_, ?_, ?_, ?_⟩
  · exact digraph_extension_disjoint_high_out_degree_partition_V_parts_disjoint W hW_valid.2.1
  · exact digraph_extension_disjoint_high_out_degree_partition_V_parts_biUnion W
  · exact digraph_extension_disjoint_high_out_degree_partition_V_parts_subset_U U W hW_valid.1 hW_valid.2.2.1
  · intro i v hv
    induction i using Fin.lastCases with
    | cast i' =>
      dsimp [V_parts] at hv ⊢
      rw [Fin.lastCases_castSucc] at hv ⊢
      exact hW_valid.2.2.2 i' v hv
    | last =>
      dsimp [V_parts] at hv ⊢
      rw [Fin.lastCases_last] at hv ⊢
      by_cases hvu : v ∈ U (Fin.last k)
      · have hsub : U (Fin.last k) ⊆ Finset.univ \ Finset.univ.biUnion W := by
          intro x hx
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ x, ?_⟩
          rw [Finset.mem_biUnion]
          rintro ⟨j, -, hj⟩
          exact (Finset.disjoint_left.mp (hW_valid.2.2.1 j)) hj hx
        exact le_trans (hU_deg (Fin.last k) v hvu)
          (digraph_out_degree_subset_le D hsub v)
      · have hv_not_W : ∀ j : Fin k, v ∉ W j := by
          intro j hj
          rw [Finset.mem_sdiff] at hv
          exact hv.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
        have hdeg_le : ∀ j : Fin k, ((W j).filter (D.Adj v)).card ≤ d j.castSucc - 1 := by
          intro j
          by_contra! hgt
          have hgt' : d j.castSucc ≤ ((W j).filter (D.Adj v)).card := by
            have := hd j.castSucc
            omega
          have hW'valid := digraph_extension_disjoint_high_out_degree_partition_isValidTuple_insert D k d U W hW_valid j v hv_not_W hvu hgt'
          have hW'card := digraph_extension_disjoint_high_out_degree_partition_sum_insert_card W j v (hv_not_W j)
          have hW'_mem : (fun i => if i = j then insert v (W j) else W i) ∈
              Finset.univ.filter (digraph_extension_disjoint_high_out_degree_partition_isValidTuple D k d U) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'valid⟩
          have hW'_le := hW_max _ hW'_mem
          omega
        have hdisj := digraph_extension_disjoint_high_out_degree_partition_V_parts_disjoint W hW_valid.2.1
        have hcover := digraph_extension_disjoint_high_out_degree_partition_V_parts_biUnion W
        have hsum_eq : digraph_out_degree D v =
            (∑ j : Fin k, ((W j).filter (D.Adj v)).card) +
            ((Finset.univ \ Finset.univ.biUnion W).filter (D.Adj v)).card := by
          have hsum := digraph_extension_disjoint_high_out_degree_partition_out_degree_sum D V_parts hdisj hcover v
          rw [hsum]
          rw [Fin.sum_univ_castSucc]
          congr 1
          · apply Finset.sum_congr rfl
            intro j _
            dsimp [V_parts]
            rw [Fin.lastCases_castSucc]
          · dsimp [V_parts]
            rw [Fin.lastCases_last]
        exact digraph_out_degree_last_part_ge (digraph_out_degree D v) d hd (hdeg v)
          (fun j => ((W j).filter (D.Adj v)).card)
          (((Finset.univ \ Finset.univ.biUnion W).filter (D.Adj v)).card)
          hdeg_le
          (le_of_eq hsum_eq)
