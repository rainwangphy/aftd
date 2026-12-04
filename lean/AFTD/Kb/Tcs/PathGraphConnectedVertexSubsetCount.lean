import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.PathIntervalInducedConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FinOrderedIntervalPairCount
import AFTD.Kb.Physics.InstDecidableRelPathGraph

/-!
# path_graph_connected_vertex_subset_count

Topic: graphs   Node: 34cc8a9fc7a1

Provenance: helper lemma. Path and cycle connected-set counts for the bead decomposition toward arXiv:2612.00029, Conjecture 1.

A path of order n≥1 has n(n+1)/2 nonempty connected induced vertex sets.
-/

private theorem aftd_bead_path_total_walk_crossing {n : ℕ} {S : Set (Fin n)}
    {u v : S} (w : ((SimpleGraph.pathGraph n).induce S).Walk u v) :
    ∀ t : Fin n, u.val.val ≤ t.val → t.val ≤ v.val → t ∈ S := by
  induction w with
  | @nil v =>
    intro t hlo hhi
    have heq : t = v.val := Fin.ext (by omega)
    rw [heq]
    exact v.property
  | @cons u v w huv p ih =>
    intro t hlo hhi
    by_cases heq : u.val = t
    · rw [←heq]
      exact u.property
    · have hne : u.val.val ≠ t.val := by
        intro hh
        exact heq (Fin.ext hh)
      have huv' : u.val.val+1=v.val.val ∨ v.val.val+1=u.val.val :=
        SimpleGraph.pathGraph_adj.mp huv
      apply ih t ?_ hhi
      omega

theorem path_graph_connected_vertex_subset_count (n : ℕ) (hn : 1 ≤ n) :
    connected_vertex_subset_count (SimpleGraph.pathGraph n) = n*(n+1)/2 := by
  classical
  let C : Finset (Finset (Fin n)) := Finset.univ.filter (fun S =>
    ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))).Connected)
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1≤p.2)
  let I : Fin n × Fin n → Finset (Fin n) := fun p => Finset.univ.filter (fun v => p.1≤v ∧ v≤p.2)
  have hcard : C.card = P.card := by
    apply Finset.card_bij'
      (fun (S : Finset (Fin n)) (hS : S∈C) =>
        let hconn := (Finset.mem_filter.mp hS).2
        let z := Classical.choice hconn.nonempty
        let hne : S.Nonempty := ⟨z.val,z.property⟩
        (S.min' hne,S.max' hne))
      (fun p _ => I p)
    case hi =>
      intro S hS
      simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
      apply le_trans (Finset.min'_le S _ (Finset.max'_mem S _))
      exact le_refl _
    case hj =>
      intro p hp
      simp only [P,Finset.mem_filter,Finset.mem_univ,true_and] at hp
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
      have hI : ((I p : Finset (Fin n)) : Set (Fin n)) = {v : Fin n | p.1≤v ∧ v≤p.2} := by
        ext v
        simp [I]
      rw [hI]
      exact path_interval_induced_connected n p.1 p.2 hp
    case left_inv =>
      intro S hS
      have hconn := (Finset.mem_filter.mp hS).2
      let z := Classical.choice hconn.nonempty
      have hne : S.Nonempty := ⟨z.val,z.property⟩
      let lo := S.min' hne
      let hi := S.max' hne
      have hlo : lo∈S := Finset.min'_mem S hne
      have hhi : hi∈S := Finset.max'_mem S hne
      change I (lo,hi) = S
      apply Finset.Subset.antisymm
      · intro v hv
        simp only [I,Finset.mem_filter,Finset.mem_univ,true_and] at hv
        have hw : ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))).Reachable
            ⟨lo,hlo⟩ ⟨hi,hhi⟩ := hconn _ _
        obtain ⟨w⟩ := hw
        apply aftd_bead_path_total_walk_crossing w v
        · exact hv.1
        · exact hv.2
      · intro v hv
        simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨Finset.min'_le S v hv,Finset.le_max' S v hv⟩
    case right_inv =>
      intro p hp
      simp only [P,Finset.mem_filter,Finset.mem_univ,true_and] at hp
      have hlo : p.1 ∈ I p := by simp [I,hp]
      have hhi : p.2 ∈ I p := by simp [I,hp]
      have hne : (I p).Nonempty := ⟨p.1,hlo⟩
      apply Prod.ext
      · apply le_antisymm
        · exact Finset.min'_le (I p) p.1 hlo
        · have hh := Finset.min'_mem (I p) hne
          simp only [I,Finset.mem_filter,Finset.mem_univ,true_and] at hh
          exact hh.1
      · apply le_antisymm
        · have hh := Finset.max'_mem (I p) hne
          simp only [I,Finset.mem_filter,Finset.mem_univ,true_and] at hh
          exact hh.2
        · exact Finset.le_max' (I p) p.2 hhi
  have hcounts : connected_vertex_subset_count (SimpleGraph.pathGraph n) = C.card := by
    unfold connected_vertex_subset_count
    apply congrArg Finset.card
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    connected_vertex_subset_count (SimpleGraph.pathGraph n) = C.card := hcounts
    _ = P.card := hcard
    _ = n*(n+1)/2 := fin_ordered_interval_pair_count n
