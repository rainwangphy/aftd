import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.V

/-!
# cut_multiroot_core_with_terminal_paths

Topic: graphs   Node: ac600e018c77

Provenance: helper lemma. Structural branch reduction for arXiv:2612.00029, Conjecture 1, sections 8.3–8.4.

A rooted graph built by gluing an arbitrary rooted exterior along a bridge path at one core vertex and a list of terminal gadgets along bridge paths at specified core vertices.
-/

namespace TerminalCore1491
open CycleCut1491.Word
structure Branch (k : ℕ) where
  site : Fin k
  size : ℕ
  len : ℕ
  hsize : 2 ≤ size
structure State (k : ℕ) where
  rooted : RootedGraph
  embed : Fin k → rooted.V
noncomputable def start {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) : State k :=
  ⟨{V := Fin k, graph := G, root := u}, id⟩
noncomputable def graft {k : ℕ} (D : State k) (v : Fin k) (A : RootedGraph) : State k where
  rooted := {V := D.rooted.V ⊕ {w : A.V // w ≠ A.root}
             graph := graph_glue_at_root D.rooted.graph A.graph (D.embed v) A.root
             root := Sum.inl D.rooted.root}
  embed := fun x => Sum.inl (D.embed x)
noncomputable abbrev along (A : RootedGraph) (len : ℕ) := (List.replicate len bridge).foldl extend A
noncomputable def branches {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) : List (Branch k) → State k
  | [] => start G u
  | p :: ps => graft (branches G u ps) p.site (along (first p.size p.hsize) p.len)
noncomputable def original {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) : RootedGraph := (graft (branches G u ps) u (along A len)).rooted

def bigger {k : ℕ} (ps : List (Branch k)) := k+(ps.map (fun p => p.size-2)).sum
def span {k : ℕ} (len : ℕ) (ps : List (Branch k)) := len+(ps.map Branch.len).sum+ps.length
end TerminalCore1491

noncomputable def cut_multiroot_core_with_terminal_paths {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k)) (A : CycleCut1491.Word.RootedGraph) (len : ℕ) : CycleCut1491.Word.RootedGraph := TerminalCore1491.original G u ps A len
