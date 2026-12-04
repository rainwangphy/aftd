import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Physics.InstDecidableRelPathGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# path_graph_endpoint_connected_vertex_subset_count

Topic: graphs   Node: 25d31b82fa02

Provenance: helper lemma. Path and cycle connected-set counts for the bead decomposition toward arXiv:2612.00029, Conjecture 1.

A path of order n≥1 has exactly n connected induced sets containing its first endpoint.
-/

private theorem path_walk_crossing_any {n : ℕ} {S : Set (Fin n)}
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

/-- An initial interval of a finite path induces a connected graph. -/
private theorem path_initial_interval_connected (n : ℕ) (hn : 1 ≤ n) (t : Fin n) :
    ((SimpleGraph.pathGraph n).induce {v : Fin n | v ≤ t}).Connected := by
  let root : {v : Fin n // v ≤ t} := ⟨⟨0,by omega⟩,by change 0 ≤ t.val; omega⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,?_⟩
  have reach : ∀ i : ℕ, (hi : i<n) → (ht : i≤t.val) →
      ((SimpleGraph.pathGraph n).induce {v : Fin n | v≤t}).Reachable root ⟨⟨i,hi⟩,ht⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi ht
      exact SimpleGraph.Reachable.refl root
    | succ i ih =>
      intro hi ht
      have hprev : i<n := by omega
      have hprev' : i≤t.val := by omega
      have hw := ih hprev hprev'
      apply hw.trans
      apply SimpleGraph.Adj.reachable
      apply SimpleGraph.pathGraph_adj.mpr
      exact Or.inl rfl
  intro v
  exact reach v.val.val v.val.isLt v.property

theorem path_graph_endpoint_connected_vertex_subset_count (n : ℕ) (hn : 1 ≤ n) :
    connected_vertex_subset_count_through (SimpleGraph.pathGraph n) ⟨0,by omega⟩ = n := by
  classical
  let root : Fin n := ⟨0,by omega⟩
  let C : Finset (Finset (Fin n)) := Finset.univ.filter (fun S =>
    root∈S ∧ ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))).Connected)
  let I : Fin n → Finset (Fin n) := fun t => Finset.univ.filter (fun v => v≤t)
  have hcard : C.card = (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_bij'
      (fun S hS => S.max' (by
        have hh := (Finset.mem_filter.mp hS).2.1
        exact ⟨root,hh⟩))
      (fun t _ => I t)
    case hi =>
      intro S hS
      simp
    case hj =>
      intro t ht
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
        change 0 ≤ t.val
        omega
      · have hI : ((I t : Finset (Fin n)) : Set (Fin n)) = {v : Fin n | v≤t} := by
          ext v
          simp [I]
        rw [hI]
        exact path_initial_interval_connected n hn t
    case left_inv =>
      intro S hS
      have hh := (Finset.mem_filter.mp hS).2
      have hzero : root∈S := hh.1
      have hconn := hh.2
      let mx : Fin n := S.max' ⟨root,hzero⟩
      have hm : mx∈S := Finset.max'_mem S ⟨root,hzero⟩
      change I mx = S
      apply Finset.Subset.antisymm
      · intro v hv
        simp only [I,Finset.mem_filter,Finset.mem_univ,true_and] at hv
        have hw : ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))).Reachable
            ⟨root,hzero⟩ ⟨mx,hm⟩ := hconn _ _
        obtain ⟨w⟩ := hw
        apply path_walk_crossing_any w v
        · change 0 ≤ v.val
          omega
        · exact hv
      · intro v hv
        simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
        exact Finset.le_max' S v hv
    case right_inv =>
      intro t ht
      apply le_antisymm
      · have hm := Finset.max'_mem (I t) (by exact ⟨t,by simp [I]⟩)
        simpa [I] using hm
      · apply Finset.le_max'
        simp [I]
  have hcounts : connected_vertex_subset_count_through (SimpleGraph.pathGraph n) root = C.card := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    connected_vertex_subset_count_through (SimpleGraph.pathGraph n) ⟨0,by omega⟩ = C.card := hcounts
    _ = (Finset.univ : Finset (Fin n)).card := hcard
    _ = n := by simp
