import AFTD.Prelude

/-!
# balanced_pair_serial_obstruction

Topic: fair_division   Node: 5cd49a2f2118

Provenance: helper lemma. IN-3145, OP-3985, arXiv:2612.29275 §7 and Appendix B. Further limitation of the optimal triangle argument in balanced_pair_tight_obstruction. Experiments 87402, 87405, 87406. See packets.md.

For three observers and item types A,B,C in counts 4,3,2 give ordered lists of scores on AA,AB,AC,BB,BC,CC equal to (2,3,1,4,0,5), (2,3,0,4,5,1) and (2,3,1,5,0,4). Feasible choices assign one pair per observer respecting the counts. For each chosen pair the observer’s floor is the largest attainable minimum pair score on a triple containing that pair, allowing any third item in the entire multiset distinct from the two items. Each of the six priority orders has a feasible comparison choice given by rival. The choice AB,BC,AB is feasible and all spares are safe. But every feasible choice lexicographically maximizing the floors under any of the six priority orders leaves two spare items of one type such that some observer values every pair on extending some assigned pair by that type strictly above its own assigned pair.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Priority3145

abbrev Choice := Fin 3 → Fin 6
def cap : Fin 3 → ℕ := ![4,3,2]
def fstT : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
def sndT : Fin 6 → Fin 3 := ![0,1,2,1,2,2]
def code : Fin 3 → Fin 3 → Fin 6 := ![![0,1,2],![1,3,4],![2,4,5]]
def v : Fin 3 → Fin 6 → ℕ := ![![2,3,1,4,0,5],![2,3,0,4,5,1],![2,3,1,5,0,4]]
def qty (x : Fin 6) (d : Fin 3) : ℕ :=
  (if fstT x = d then 1 else 0) + (if sndT x = d then 1 else 0)
def used (C : Choice) (d : Fin 3) := qty (C 0) d + qty (C 1) d + qty (C 2) d
abbrev valid (C : Choice) := ∀ d, used C d ≤ cap d
def tri (i : Fin 3) (x : Fin 6) (d : Fin 3) :=
  min (v i x) (min (v i (code (fstT x) d)) (v i (code (sndT x) d)))
def floorValue (i : Fin 3) (x : Fin 6) :=
  max (tri i x 0) (max (tri i x 1) (if x = 5 then 0 else tri i x 2))
def row (C : Choice) (i : Fin 3) := floorValue i (C i)
def order : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def rival : Fin 6 → Choice :=
  ![![3,4,0],![3,0,1],![3,4,0],![0,4,3],![1,0,3],![0,4,3]]
abbrev wins (C D : Choice) (p : Fin 6) :=
  row D (order p 0) < row C (order p 0) ∨
  (row D (order p 0) = row C (order p 0) ∧
    (row D (order p 1) < row C (order p 1) ∨
    (row D (order p 1) = row C (order p 1) ∧ row D (order p 2) < row C (order p 2))))
abbrev twice (C : Choice) :=
  ∃ d, used C d + 2 ≤ cap d ∧ ∃ i j, v i (C i) < tri i (C j) d

lemma table : ∀ a b c : Fin 6, valid ![a,b,c] →
    (∃ p, ¬wins (rival p) ![a,b,c] p) → twice ![a,b,c] := by decide +kernel
lemma rows (C : Choice) : ![C 0,C 1,C 2] = C := by
  funext i
  fin_cases i <;> rfl
end Priority3145
open Priority3145

theorem balanced_pair_serial_obstruction :
    (∀ p, valid (rival p)) ∧
    (valid ![1,4,1] ∧ ∀ d, used ![1,4,1] d < cap d →
      ∀ i j, tri i (![1,4,1] j) d ≤ v i (![1,4,1] i)) ∧
    ∀ C : Choice, valid C → ∀ p, (∀ D : Choice, valid D → ¬wins D C p) → twice C := by
  have h : ∀ p, valid (rival p) := by decide +kernel
  refine ⟨h,by decide +kernel,fun C ok p best => ?_⟩
  have t := table (C 0) (C 1) (C 2)
  rw [rows C] at t
  exact t ok ⟨p,best _ (h p)⟩
