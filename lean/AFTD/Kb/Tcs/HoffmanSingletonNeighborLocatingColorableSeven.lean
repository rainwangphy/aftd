import AFTD.Prelude
import AFTD.Kb.Tcs.HoffmanSingletonGraph
import AFTD.Kb.Tcs.HasNeighborLocatingColoring
import AFTD.Kb.Tcs.Vertices

/-!
# hoffman_singleton_neighbor_locating_colorable_seven

Topic: graphs   Node: 132dc6be1564

Provenance: formalization of a published result. Source: arXiv:2612.25442, Proposition 4 and Table 1

The Hoffman-Singleton graph admits a neighbor-locating coloring with 7 colors.
-/

/-- Point color in the seven-coloring of the Hoffman-Singleton graph. -/
def hoffman_singleton_neighbor_locating_colorable_seven_point_color :
    ZMod 5 × ZMod 5 → Fin 7
  | (x, y) =>
    match x.val, y.val with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 0
    | 0, 3 => 4
    | 0, 4 => 0
    | 1, 0 => 5
    | 1, 1 => 0
    | 1, 2 => 1
    | 1, 3 => 4
    | 1, 4 => 2
    | 2, 0 => 2
    | 2, 1 => 1
    | 2, 2 => 0
    | 2, 3 => 6
    | 2, 4 => 4
    | 3, 0 => 4
    | 3, 1 => 1
    | 3, 2 => 3
    | 3, 3 => 5
    | 3, 4 => 6
    | 4, 0 => 6
    | 4, 1 => 0
    | 4, 2 => 6
    | 4, 3 => 0
    | 4, 4 => 2
    | _, _ => 0

/-- Line color in the seven-coloring of the Hoffman-Singleton graph. -/
def hoffman_singleton_neighbor_locating_colorable_seven_line_color :
    ZMod 5 × ZMod 5 → Fin 7
  | (m, b) =>
    match m.val, b.val with
    | 0, 0 => 0
    | 0, 1 => 5
    | 0, 2 => 5
    | 0, 3 => 3
    | 0, 4 => 1
    | 1, 0 => 3
    | 1, 1 => 0
    | 1, 2 => 1
    | 1, 3 => 5
    | 1, 4 => 2
    | 2, 0 => 6
    | 2, 1 => 6
    | 2, 2 => 4
    | 2, 3 => 1
    | 2, 4 => 5
    | 3, 0 => 5
    | 3, 1 => 5
    | 3, 2 => 3
    | 3, 3 => 2
    | 3, 4 => 6
    | 4, 0 => 4
    | 4, 1 => 0
    | 4, 2 => 1
    | 4, 3 => 3
    | 4, 4 => 3
    | _, _ => 0

/-- The seven-coloring on all vertices of the Hoffman-Singleton graph. -/
def hoffman_singleton_neighbor_locating_colorable_seven_color :
    ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) → Fin 7
  | Sum.inl p => hoffman_singleton_neighbor_locating_colorable_seven_point_color p
  | Sum.inr l => hoffman_singleton_neighbor_locating_colorable_seven_line_color l

/-- Boolean mirror of adjacency in the Hoffman-Singleton graph. -/
def hoffman_singleton_neighbor_locating_colorable_seven_adj_bool :
    ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) →
      ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) → Bool
  | Sum.inl (x, y), Sum.inl (x', y') =>
      decide (x = x' ∧ y' = y + 1) || decide (x = x' ∧ y = y' + 1)
  | Sum.inr (m, b), Sum.inr (m', b') =>
      decide (m = m' ∧ b' = b + 2) || decide (m = m' ∧ b = b' + 2)
  | Sum.inl (x, y), Sum.inr (m, b) => decide (y = m * x + b)
  | Sum.inr (m, b), Sum.inl (x, y) => decide (y = m * x + b)

/-- Adjacency on two points matches the Boolean mirror. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_point_point :
    ∀ x y x' y' : ZMod 5,
      hoffman_singleton_graph.Adj (Sum.inl (x, y)) (Sum.inl (x', y')) ↔
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
          (Sum.inl (x, y)) (Sum.inl (x', y')) = true := by
  unfold hoffman_singleton_graph SimpleGraph.fromRel
    hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
  decide

/-- Adjacency on two lines matches the Boolean mirror. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_line_line :
    ∀ m b m' b' : ZMod 5,
      hoffman_singleton_graph.Adj (Sum.inr (m, b)) (Sum.inr (m', b')) ↔
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
          (Sum.inr (m, b)) (Sum.inr (m', b')) = true := by
  unfold hoffman_singleton_graph SimpleGraph.fromRel
    hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
  decide

/-- Adjacency from a point to a line matches the Boolean mirror. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_point_line :
    ∀ x y m b : ZMod 5,
      hoffman_singleton_graph.Adj (Sum.inl (x, y)) (Sum.inr (m, b)) ↔
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
          (Sum.inl (x, y)) (Sum.inr (m, b)) = true := by
  unfold hoffman_singleton_graph SimpleGraph.fromRel
    hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
  decide

/-- Adjacency from a line to a point matches the Boolean mirror. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_line_point :
    ∀ m b x y : ZMod 5,
      hoffman_singleton_graph.Adj (Sum.inr (m, b)) (Sum.inl (x, y)) ↔
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
          (Sum.inr (m, b)) (Sum.inl (x, y)) = true := by
  unfold hoffman_singleton_graph SimpleGraph.fromRel
    hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
  decide

/-- Graph adjacency is equivalent to the Boolean adjacency mirror. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_adj_iff
    (u v : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))) :
    hoffman_singleton_graph.Adj u v ↔
      hoffman_singleton_neighbor_locating_colorable_seven_adj_bool u v = true := by
  rcases u with p | l <;> rcases v with q | l'
  · rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_point_point
      x y x' y'
  · rcases p with ⟨x, y⟩
    rcases l' with ⟨m, b⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_point_line
      x y m b
  · rcases l with ⟨m, b⟩
    rcases q with ⟨x, y⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_line_point
      m b x y
  · rcases l with ⟨m, b⟩
    rcases l' with ⟨m', b'⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_adj_iff_line_line
      m b m' b'

/-- The coloring is proper. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_proper :
    ∀ u v : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
      hoffman_singleton_neighbor_locating_colorable_seven_adj_bool u v = true →
        hoffman_singleton_neighbor_locating_colorable_seven_color u ≠
          hoffman_singleton_neighbor_locating_colorable_seven_color v := by
  decide

/-- The explicit proper seven-coloring as a graph coloring. -/
def hoffman_singleton_neighbor_locating_colorable_seven_coloring :
    SimpleGraph.Coloring hoffman_singleton_graph (Fin 7) where
  toFun := hoffman_singleton_neighbor_locating_colorable_seven_color
  map_rel' := by
    intro u v huv
    exact hoffman_singleton_neighbor_locating_colorable_seven_proper u v
      ((hoffman_singleton_neighbor_locating_colorable_seven_adj_iff u v).mp huv)

/-- Equality of neighbor color images is equivalent to equality of neighbor color sets. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_image_eq_iff
    (u v : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))) :
    hoffman_singleton_neighbor_locating_colorable_seven_color ''
        hoffman_singleton_graph.neighborSet u =
      hoffman_singleton_neighbor_locating_colorable_seven_color ''
        hoffman_singleton_graph.neighborSet v ↔
    ∀ c : Fin 7,
      (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool u w = true ∧
          hoffman_singleton_neighbor_locating_colorable_seven_color w = c) ↔
      (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
        hoffman_singleton_neighbor_locating_colorable_seven_adj_bool v w = true ∧
          hoffman_singleton_neighbor_locating_colorable_seven_color w = c) := by
  rw [Set.ext_iff]
  constructor
  · intro h c
    specialize h c
    rw [Set.mem_image, Set.mem_image] at h
    simpa [SimpleGraph.mem_neighborSet,
      hoffman_singleton_neighbor_locating_colorable_seven_adj_iff] using h
  · intro h c
    rw [Set.mem_image, Set.mem_image]
    simpa [SimpleGraph.mem_neighborSet,
      hoffman_singleton_neighbor_locating_colorable_seven_adj_iff] using h c

/-- Neighbor-locating property for two points. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_nl_point_point :
    ∀ x y x' y' : ZMod 5,
      hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inl (x, y)) =
        hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inl (x', y')) →
      (∀ c : Fin 7,
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inl (x, y)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c) ↔
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inl (x', y')) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c)) →
      (Sum.inl (x, y) : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))) =
        Sum.inl (x', y') := by
  decide

/-- Neighbor-locating property for two lines. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_nl_line_line :
    ∀ m b m' b' : ZMod 5,
      hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inr (m, b)) =
        hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inr (m', b')) →
      (∀ c : Fin 7,
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inr (m, b)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c) ↔
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inr (m', b')) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c)) →
      (Sum.inr (m, b) : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))) =
        Sum.inr (m', b') := by
  decide

/-- Neighbor-locating property forbids matching sets between a point and a line. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_nl_point_line :
    ∀ x y m b : ZMod 5,
      hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inl (x, y)) =
        hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inr (m, b)) →
      (∀ c : Fin 7,
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inl (x, y)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c) ↔
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inr (m, b)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c)) →
      False := by
  decide

/-- Neighbor-locating property forbids matching sets between a line and a point. -/
lemma hoffman_singleton_neighbor_locating_colorable_seven_nl_line_point :
    ∀ m b x y : ZMod 5,
      hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inr (m, b)) =
        hoffman_singleton_neighbor_locating_colorable_seven_color (Sum.inl (x, y)) →
      (∀ c : Fin 7,
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inr (m, b)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c) ↔
        (∃ w : ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
          hoffman_singleton_neighbor_locating_colorable_seven_adj_bool
              (Sum.inl (x, y)) w = true ∧
            hoffman_singleton_neighbor_locating_colorable_seven_color w = c)) →
      False := by
  decide

/-- The Hoffman-Singleton graph admits a neighbor-locating 7-coloring (Table 1 of arXiv:2612.25442). -/
theorem hoffman_singleton_neighbor_locating_colorable_seven :
  has_neighbor_locating_coloring hoffman_singleton_graph 7 := by
  refine ⟨hoffman_singleton_neighbor_locating_colorable_seven_coloring, ?_⟩
  intro u v hcol hset
  change hoffman_singleton_neighbor_locating_colorable_seven_color u =
    hoffman_singleton_neighbor_locating_colorable_seven_color v at hcol
  change hoffman_singleton_neighbor_locating_colorable_seven_color ''
      hoffman_singleton_graph.neighborSet u =
    hoffman_singleton_neighbor_locating_colorable_seven_color ''
      hoffman_singleton_graph.neighborSet v at hset
  have hsets :=
    (hoffman_singleton_neighbor_locating_colorable_seven_image_eq_iff u v).mp hset
  rcases u with p | l <;> rcases v with q | l'
  · rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_nl_point_point
      x y x' y' hcol hsets
  · rcases p with ⟨x, y⟩
    rcases l' with ⟨m, b⟩
    exact False.elim
      (hoffman_singleton_neighbor_locating_colorable_seven_nl_point_line
        x y m b hcol hsets)
  · rcases l with ⟨m, b⟩
    rcases q with ⟨x, y⟩
    exact False.elim
      (hoffman_singleton_neighbor_locating_colorable_seven_nl_line_point
        m b x y hcol hsets)
  · rcases l with ⟨m, b⟩
    rcases l' with ⟨m', b'⟩
    exact hoffman_singleton_neighbor_locating_colorable_seven_nl_line_line
      m b m' b' hcol hsets
