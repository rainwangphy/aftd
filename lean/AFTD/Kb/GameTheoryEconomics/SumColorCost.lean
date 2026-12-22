import AFTD.Prelude

/-!
# sumColorCost

Topic: combinatorial_games   Node: 924f695e3903

Provenance: formalization of a published result. Source: arXiv:2612.32287 Proposition 1.1

The sum-color cost s(G) of a finite simple graph G is the value of the slow-coloring game under optimal play by Lister and Painter, defined recursively by s(G) = max_{∅ ≠ M ⊆ V(G)} (|M| + min_{∅ ≠ I ⊆ M indep} s(G - I)), with s(∅) = 0.
-/

/-- The sum-color cost of a finite simple graph is the minimax value of the slow-coloring game. -/
noncomputable def sumColorCost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  let rec aux (n : ℕ) (s : Finset V) (hs : s.card ≤ n) : ℕ :=
    match n with
    | 0 => 0
    | n + 1 =>
      if s = ∅ then 0
      else
        sSup (Set.range fun (M : {M : Finset V // M ⊆ s ∧ M.Nonempty}) =>
          M.1.card + sInf (Set.range fun (I : {I : Finset V // I ⊆ M.1 ∧ I.Nonempty ∧ G.IsIndepSet (I : Set V)}) =>
            have h_sub : (s \ I.1).card ≤ n := by
              have h_ssub : s \ I.1 ⊂ s := Finset.sdiff_ssubset (I.2.1.trans M.2.1) I.2.2.1
              have h_lt : (s \ I.1).card < s.card := Finset.card_lt_card h_ssub
              omega
            aux n (s \ I.1) h_sub))
  aux (Fintype.card V) Finset.univ le_rfl
