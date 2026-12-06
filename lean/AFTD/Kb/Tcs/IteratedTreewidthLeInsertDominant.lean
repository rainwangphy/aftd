import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# iterated_treewidth_le_insert_dominant

Topic: graphs   Node: 978088ff010a

Provenance: formalization of a published result. Source: arXiv:2612.04784 Lemma 2.4 -- Iterated Treewidth

Adding a vertex v that is adjacent to all vertices of S preserves iterated treewidth: if iterated_treewidth_le G k S holds, then iterated_treewidth_le G k (insert v S) holds.
-/

lemma iterated_treewidth_le_insert_dominant_pairwise {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : V) (hdom : ∀ u ∈ S, G.Adj u v) (hS : (S : Set V).Pairwise G.Adj) :
    ((insert v S : Finset V) : Set V).Pairwise G.Adj := by
  intro x hx y hy hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · contradiction
    · exact (hdom y hy).symm
  · rcases hy with rfl | hy
    · exact hdom x hx
    · exact hS hx hy hxy

/-- Adding a dominant vertex preserves iterated treewidth (Lemma 2.4). -/
theorem iterated_treewidth_le_insert_dominant {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (S : Finset V) (v : V) (hdom : ∀ u ∈ S, G.Adj u v) (hS : iterated_treewidth_le G k S) :
    iterated_treewidth_le G k (insert v S) := by
  revert S v
  induction k with
  | zero =>
    intro S v hdom hS
    exact iterated_treewidth_le_insert_dominant_pairwise G S v hdom hS
  | succ k ih =>
    intro S v hdom hS
    unfold iterated_treewidth_le at hS ⊢
    rcases hS with h_clique | ⟨N, T, bag, hT, hsub, hedge, hvert, hconn, hbags⟩
    · exact Or.inl (iterated_treewidth_le_insert_dominant_pairwise G S v hdom h_clique)
    · right
      refine ⟨N, T, fun t => insert v (bag t), hT,
        fun t => Finset.insert_subset_insert v (hsub t), ?_, ?_, ?_, ?_⟩
      · intro u hu w hw hadj
        rw [Finset.mem_insert] at hu hw
        rcases hu with hu | hu
        · subst u
          rcases hw with hw | hw
          · subst w
            exact (hadj.ne rfl).elim
          · obtain ⟨t, ht⟩ := hvert w hw
            exact ⟨t, Finset.mem_insert_self v (bag t), Finset.mem_insert_of_mem ht⟩
        · rcases hw with hw | hw
          · subst w
            obtain ⟨t, ht⟩ := hvert u hu
            exact ⟨t, Finset.mem_insert_of_mem ht, Finset.mem_insert_self v (bag t)⟩
          · obtain ⟨t, ht1, ht2⟩ := hedge u hu w hw hadj
            exact ⟨t, Finset.mem_insert_of_mem ht1, Finset.mem_insert_of_mem ht2⟩
      · intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with hu | hu
        · subst u
          have : Nonempty (Fin N) := hT.connected.nonempty
          obtain ⟨t⟩ := this
          exact ⟨t, Finset.mem_insert_self v (bag t)⟩
        · obtain ⟨t, ht⟩ := hvert u hu
          exact ⟨t, Finset.mem_insert_of_mem ht⟩
      · intro u hu
        by_cases huv : u = v
        · subst u
          have hset : {t : Fin N | v ∈ insert v (bag t)} = Set.univ := by
            ext t
            simp
          rw [hset]
          exact (SimpleGraph.induceUnivIso T).connected_iff.mpr hT.connected
        · have hset : {t : Fin N | u ∈ insert v (bag t)} = {t : Fin N | u ∈ bag t} := by
            ext t
            simp [huv]
          rw [hset]
          rw [Finset.mem_insert] at hu
          rcases hu with hu | hu
          · exact (huv hu).elim
          · exact hconn u hu
      · intro t
        apply ih (bag t) v (fun u hu => hdom u (hsub t hu)) (hbags t)
