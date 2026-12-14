import AFTD.Prelude

/-!
# project_except

Topic: graphs   Node: 70d160c60adb

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 2

Given a vertex v : V, an explicit default color default_color : C, and a coloring c : V → C, project_except v default_color c is the coloring mapping each vertex u : V to default_color if u = v and to c u otherwise.
-/

/-- Project a coloring by resetting vertex v to an explicit default color. -/
def project_except {V C : Type*} [DecidableEq V] (v : V) (default_color : C) (c : V → C) : V → C := fun u => if u = v then default_color else c u
