import AFTD.Prelude
import AFTD.Kb.Tcs.HeapBranchPathGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# heap_branch_path_graph_is_tree

Topic: graphs   Node: 33f23db3e09a

Provenance: helper lemma. Sanity lemma for heap_branch_path_graph, the encoding used to state OP-3543: the list members are trees. First step towards showing that list members lie in the class (diameter D, maximum degree Δ).

For natural numbers D, b, s and site, size : Fin s → ℕ with site i ≤ D for every i : Fin s, the graph heap_branch_path_graph D b site size is a tree (SimpleGraph.IsTree).
-/

theorem in1936_parent_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (root : V) (par : V → V) (rk : V → ℕ)
    (hrk : ∀ v, v ≠ root → rk (par v) < rk v)
    (hadj : ∀ v w, G.Adj v w ↔ (v ≠ root ∧ par v = w) ∨ (w ≠ root ∧ par w = v)) : G.IsTree := by
  classical
  have hreach : ∀ n v, rk v = n → G.Reachable v root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h : v = root
      · subst h; exact SimpleGraph.Reachable.refl _
      · have hadj' : G.Adj v (par v) := (hadj v (par v)).mpr (Or.inl ⟨h, rfl⟩)
        exact hadj'.reachable.trans (ih (rk (par v)) (hv ▸ hrk v h) (par v) rfl)
  have hconn : G.Connected := by
    have : Nonempty V := ⟨root⟩
    exact ⟨fun u v => (hreach _ u rfl).trans (hreach _ v rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let f : {v : V // v ≠ root} → G.edgeSet := fun v => ⟨s(v.1, par v.1), (hadj _ _).mpr (Or.inl ⟨v.2, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      have h' : s(v, par v) = s(w, par w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have a := hrk v hv
        have b := hrk w hw
        rw [h2] at a; rw [← h1] at b; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases (hadj a b).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨a, h1⟩, Subtype.ext (by simp [f, h2])⟩
        · exact ⟨⟨b, h1⟩, Subtype.ext (by simp [f, h2, Sym2.eq_swap])⟩
  have hc : Fintype.card {v : V // v ≠ root} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v => v = root), Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc]
  omega

/-- A path with heap-numbered branches hung at path vertices is a tree. -/
theorem heap_branch_path_graph_is_tree (D b : ℕ) {s : ℕ} (site size : Fin s → ℕ) (hsite : ∀ i : Fin s, site i ≤ D) : (heap_branch_path_graph D b site size).IsTree := by
  classical
  let par : (Fin (D + 1) ⊕ ((i : Fin s) × Fin (size i))) → (Fin (D + 1) ⊕ ((i : Fin s) × Fin (size i))) := fun x =>
    match x with
    | Sum.inl j => Sum.inl ⟨j.val - 1, by have := j.isLt; omega⟩
    | Sum.inr ⟨i, m⟩ => if h : m.val = 0 then Sum.inl ⟨site i, Nat.lt_succ_of_le (hsite i)⟩
        else Sum.inr ⟨i, ⟨(m.val - 1) / b, lt_of_le_of_lt (Nat.div_le_self _ _) (by have := m.isLt; omega)⟩⟩
  let rk : (Fin (D + 1) ⊕ ((i : Fin s) × Fin (size i))) → ℕ := fun x =>
    match x with
    | Sum.inl j => j.val
    | Sum.inr p => D + 1 + p.2.val
  have par0 : ∀ (i : Fin s) (m : Fin (size i)), m.val = 0 → par (Sum.inr ⟨i, m⟩) = Sum.inl ⟨site i, Nat.lt_succ_of_le (hsite i)⟩ := by
    intro i m h
    simp [par, h]
  have par1 : ∀ (i : Fin s) (m : Fin (size i)), m.val ≠ 0 → ∃ q, par (Sum.inr ⟨i, m⟩) = Sum.inr q := by
    intro i m h
    simp [par, h]
  refine in1936_parent_tree _ (Sum.inl 0) par rk ?_ ?_
  · rintro (j | ⟨i, m⟩) hne
    · have hj : j.val ≠ 0 := fun h => hne (congrArg Sum.inl (Fin.ext h))
      show j.val - 1 < j.val
      omega
    · by_cases h : m.val = 0
      · have e : par (Sum.inr ⟨i, m⟩) = Sum.inl ⟨site i, Nat.lt_succ_of_le (hsite i)⟩ := by simp [par, h]
        rw [e]
        show site i < D + 1 + m.val
        have := hsite i
        omega
      · have e : par (Sum.inr ⟨i, m⟩) = Sum.inr ⟨i, ⟨(m.val - 1) / b, lt_of_le_of_lt (Nat.div_le_self _ _) (by have := m.isLt; omega)⟩⟩ := by simp [par, h]
        rw [e]
        show D + 1 + (m.val - 1) / b < D + 1 + m.val
        have := Nat.div_le_self (m.val - 1) b
        omega
  · rintro (j | ⟨i, m⟩) (k | ⟨i', m'⟩)
    · simp only [heap_branch_path_graph, SimpleGraph.fromRel_adj, par, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero]
      omega
    · unfold heap_branch_path_graph
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨-, (⟨h1, h2⟩ | hF)⟩
        · exact Or.inr ⟨Sum.inr_ne_inl, (par0 i' m' h2).trans (congrArg Sum.inl (Fin.ext h1))⟩
        · exact hF.elim
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact absurd h Sum.inl_ne_inr
        · refine ⟨Sum.inl_ne_inr, Or.inl ?_⟩
          by_cases h0 : m'.val = 0
          · rw [par0 i' m' h0] at h
            exact ⟨congrArg Fin.val (Sum.inl.inj h), h0⟩
          · obtain ⟨q, hq⟩ := par1 i' m' h0
            rw [hq] at h
            exact absurd h Sum.inr_ne_inl
    · unfold heap_branch_path_graph
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨-, (hF | ⟨h1, h2⟩)⟩
        · exact hF.elim
        · exact Or.inl ⟨Sum.inr_ne_inl, (par0 i m h2).trans (congrArg Sum.inl (Fin.ext h1))⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · refine ⟨Sum.inr_ne_inl, Or.inr ?_⟩
          by_cases h0 : m.val = 0
          · rw [par0 i m h0] at h
            exact ⟨congrArg Fin.val (Sum.inl.inj h), h0⟩
          · obtain ⟨q, hq⟩ := par1 i m h0
            rw [hq] at h
            exact absurd h Sum.inr_ne_inl
        · exact absurd h Sum.inl_ne_inr
    · by_cases hi : i = i'
      · subst hi
        obtain ⟨q, hq⟩ : ∃ q, (m.val - 1) / b = q := ⟨_, rfl⟩
        obtain ⟨q', hq'⟩ : ∃ q', (m'.val - 1) / b = q' := ⟨_, rfl⟩
        have d1 : q ≤ m.val - 1 := hq ▸ Nat.div_le_self _ _
        have d2 : q' ≤ m'.val - 1 := hq' ▸ Nat.div_le_self _ _
        by_cases h : m.val = 0 <;> by_cases h' : m'.val = 0 <;>
          simp [heap_branch_path_graph, SimpleGraph.fromRel_adj, par, h, h', Fin.ext_iff, hq, hq'] <;> omega
      · have hi' : ¬ i' = i := fun e => hi e.symm
        by_cases h : m.val = 0 <;> by_cases h' : m'.val = 0 <;>
          simp [heap_branch_path_graph, SimpleGraph.fromRel_adj, par, h, h', hi, hi']
