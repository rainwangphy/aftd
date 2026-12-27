import AFTD.Prelude

/-!
# op3412_tick

Topic: combinatorics   Node: 98c56ed60a70

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

A directed event (x,y) on lists of paths stored as length, signed charge and vertex set at each endpoint. An old path at x gains one unit of charge, one at y loses a unit, and each path at x also sends an extended copy to y with its original charge.
-/

def op3412_tick {n : ℕ} (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (e : Fin n × Fin n) (v : Fin n) : List (ℕ × ℤ × Finset (Fin n)) :=
  if v = e.1 then (P v).map (fun p => (p.1, p.2.1 + 1, p.2.2))
  else if v = e.2 then
    (P v).map (fun p => (p.1, p.2.1 - 1, p.2.2)) ++
    (P e.1).map (fun p => (p.1 + 1, p.2.1, insert v p.2.2))
  else P v
