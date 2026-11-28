import AFTD.Prelude

/-!
# op874_equal_external_color_different_gaps_example

Topic: graphs   Node: a546d22779b8

Provenance: helper lemma. Fixed-state obstruction to unconditional square insertion in OP-874; experiment 43677 and the local-state criterion in arXiv:2610.41950.

For the displayed six-vertex nine-edge endpoint system, the displayed external and hidden assignments use all six colors at every vertex and have disjoint exposed pairs at every edge. Edges 0 and 7 both have external color 3, while the unions of their two endpoint exposed pairs are respectively {0,1,4,5} and {0,1,2,4}; their unused interface colors therefore differ.
-/

theorem op874_equal_external_color_different_gaps_example :
  let L : Fin 9 → Fin 6 := ![0,0,0,1,1,2,3,3,4]
  let R : Fin 9 → Fin 6 := ![1,2,5,2,3,4,4,5,5]
  let C : Fin 9 → Fin 6 := ![3,2,5,0,2,1,5,3,4]
  let H : Fin 6 → Fin 9 → Fin 6 := ![![1,4,0,0,0,0,0,0,0],![4,0,0,5,1,0,0,0,0],![0,3,0,4,0,5,0,0,0],![0,0,0,0,4,0,0,1,0],![0,0,0,0,0,3,2,0,0],![0,0,1,0,0,0,0,0,2]]
  let inc := fun v : Fin 6 => fun e : Fin 9 => L e = v ∨ R e = v
  let ports := fun v : Fin 6 => (Finset.univ : Finset (Fin 9)).filter (inc v)
  let exposed := fun v : Fin 6 => fun e : Fin 9 =>
    ((ports v).erase e).image (H v)
  (∀ v, ((ports v).image C ∪ (ports v).image (H v)).card = 6) ∧
  (∀ e, Disjoint (exposed (L e) e) (exposed (R e) e)) ∧
  C 0 = 3 ∧ C 7 = 3 ∧
  exposed (L 0) 0 ∪ exposed (R 0) 0 = {0,1,4,5} ∧
  exposed (L 7) 7 ∪ exposed (R 7) 7 = {0,1,2,4} := by
  dsimp only
  decide
