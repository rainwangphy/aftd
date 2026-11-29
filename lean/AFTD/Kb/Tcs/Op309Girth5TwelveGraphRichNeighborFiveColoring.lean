import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth5TwelveGraph
import AFTD.Kb.Tcs.SimpleGraphIsRichNeighborColoring
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.MaxDegreeLeTwoExistsRichNeighborFiveColoring
import AFTD.Kb.Tcs.Vertices

/-!
# op309_girth5_twelve_graph_rich_neighbor_five_coloring

Topic: graphs   Node: 98f61705dca7

Provenance: helper lemma. OP-309; girth-five fixed-P3 obstruction, experiments 41671, 41673, 41674, 41678 and 41684.

The displayed graph nevertheless admits a rich-neighbor five-edge-coloring.
-/

-- Computable decidability of the adjacency relation, so that kernel `decide` calls reduce.
instance op309_girth5_twelve_graph_rich_neighbor_five_coloring_decidableAdj :
    DecidableRel op309_girth5_twelve_graph.Adj :=
  fun a b => by unfold op309_girth5_twelve_graph; infer_instance

-- Colour table for the eighteen edges, keyed by the unordered pair of endpoints.
def op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair (a b : Nat) : Fin 5 :=
  match min a b, max a b with
  | 0, 5 => 0
  | 0, 7 => 4
  | 0, 8 => 1
  | 1, 6 => 1
  | 1, 7 => 2
  | 1, 11 => 0
  | 2, 6 => 0
  | 2, 8 => 3
  | 2, 10 => 4
  | 3, 7 => 3
  | 3, 9 => 1
  | 3, 10 => 2
  | 4, 8 => 2
  | 4, 9 => 0
  | 4, 11 => 3
  | 5, 10 => 3
  | 5, 11 => 2
  | 6, 9 => 4
  | _, _ => 0

-- The colour table is symmetric in its two arguments.
theorem op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair_comm (a b : Nat) :
    op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair a b =
      op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair b a := by
  unfold op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair
  rw [min_comm a b, max_comm a b]

-- The colour table as a function on unordered pairs of vertices.
def op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_sym2 : Sym2 (Fin 12) → Fin 5 :=
  Sym2.lift
    ⟨fun a b => op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair a.val b.val,
     fun a b => op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_pair_comm a.val b.val⟩

-- The resulting proper five-edge-colouring of the twelve-vertex graph.
def op309_girth5_twelve_graph_rich_neighbor_five_coloring_coloring :
    op309_girth5_twelve_graph.lineGraph.Coloring (Fin 5) where
  toFun e := op309_girth5_twelve_graph_rich_neighbor_five_coloring_col_sym2 e.val
  map_rel' := by decide

theorem op309_girth5_twelve_graph_rich_neighbor_five_coloring :
  ∃ c : op309_girth5_twelve_graph.lineGraph.Coloring (Fin 5),
    simple_graph_is_rich_neighbor_coloring op309_girth5_twelve_graph c := by
  refine ⟨op309_girth5_twelve_graph_rich_neighbor_five_coloring_coloring, ?_⟩
  intro e _
  unfold simple_graph_edge_is_rich
  fin_cases e <;> decide
