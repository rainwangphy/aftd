import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLinkIncompatible

/-!
# ef1_four_path_obstruction

Topic: fair_division   Node: c097e01c712d

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Local obstruction to a path version of the popular label argument of ef1_four_label_symmetries.

For each of the three pairings of four slots there exist two rank tables used twice each for fixed bases and three moving items. The EF1 matching test using only moving-item deletions fails on all 64 completions. Yet in the midpoint subdivision of the octahedron with axes (0,1), (1,2), (2,3), the count of triangles labeled 0,1,2 is odd for every assignment of six corner colors. At a midpoint the first pair wins a split exactly when the two favorites are partners.
-/

namespace EfPath
open EfLink
abbrev Pair := ℕ × ℕ

/-- Two copies of each of the two tables. Only the first three items vary.
The fourth coordinate is always 4, the unused destination. -/
def fails (w : Pair) (p : Pos) : Bool :=
  let s := support w.1 p
  let t := support w.2 p
  size s < 2 || size t < 2 || size (s ||| t) < 4

def allFail (w : Pair) : Bool :=
  slots.all fun a => slots.all fun b => slots.all fun c => fails w (a,b,c,4)

/-- On a two-against-two split take the first pair's favorite exactly for
partners. The three possible perfect matchings have xor masks 1, 2, 3. -/
def label (w : Pair) (j : ℕ) (p : Pos) : ℕ :=
  let s := winner w.1 p
  let t := winner w.2 p
  if s ^^^ t = j then s else t

def hit (a b c : ℕ) : ℕ :=
  if a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0

/-- One central triangle for each of the eight faces. -/
def middle (L : Pos → ℕ) : ℕ :=
  ([0,1].map fun a => ([1,2].map fun b => ([2,3].map fun c =>
    hit (L (a,b,4,4)) (L (a,4,c,4)) (L (4,b,c,4))).sum).sum).sum

/-- The four triangles incident to a vertex. -/
def fan (q : Fin 4) (a b c d : ℕ) : ℕ :=
  hit q.val a c + hit q.val a d + hit q.val b c + hit q.val b d

def xFan (L : Pos → ℕ) (a : ℕ) (q : Fin 4) :=
  fan q (L (a,1,4,4)) (L (a,2,4,4)) (L (a,4,2,4)) (L (a,4,3,4))
def yFan (L : Pos → ℕ) (b : ℕ) (q : Fin 4) :=
  fan q (L (0,b,4,4)) (L (1,b,4,4)) (L (4,b,2,4)) (L (4,b,3,4))
def zFan (L : Pos → ℕ) (c : ℕ) (q : Fin 4) :=
  fan q (L (0,4,c,4)) (L (1,4,c,4)) (L (4,1,c,4)) (L (4,2,c,4))

def parity (L : Pos → ℕ) (q : Fin 6 → Fin 4) :=
  (middle L + xFan L 0 (q 0) + xFan L 1 (q 1) + yFan L 1 (q 2) +
    yFan L 2 (q 3) + zFan L 2 (q 4) + zFan L 3 (q 5)) % 2

lemma odd (L : Pos → ℕ)
    (core : middle L % 2 = 1)
    (h : ∀ t : Fin 4, xFan L 0 t % 2 = 0 ∧ xFan L 1 t % 2 = 0 ∧
      yFan L 1 t % 2 = 0 ∧ yFan L 2 t % 2 = 0 ∧ zFan L 2 t % 2 = 0 ∧ zFan L 3 t % 2 = 0)
    (q : Fin 6 → Fin 4) : parity L q = 1 := by
  have a := (h (q 0)).1
  have b := (h (q 1)).2.1
  have c := (h (q 2)).2.2.1
  have d := (h (q 3)).2.2.2.1
  have e := (h (q 4)).2.2.2.2.1
  have f := (h (q 5)).2.2.2.2.2
  unfold parity
  omega

def tables1 : Pair := (855187781652986842911705813277916667705376728648990091035926948623254360918424873288963537626285205, 35494496503100229657628251808682963233679284675193999037251273890413494722800829453746331185390874)

set_option maxHeartbeats 3000000 in
lemma obstruction1 :
    ∃ w : Pair, allFail w = true ∧ ∀ q : Fin 6 → Fin 4, parity (label w 1) q = 1 := by
  refine ⟨tables1, by decide +kernel, odd _ (by decide +kernel) ?_⟩
  intro t
  fin_cases t <;> decide +kernel

def tables2 : Pair := (35361033939222241412625611130040334914012698535486831795113240296145516046586928369328846812300631, 35352699193670723679414960885789092862784836227271228871407562621712676973728328425870331797919702)

set_option maxHeartbeats 3000000 in
lemma obstruction2 :
    ∃ w : Pair, allFail w = true ∧ ∀ q : Fin 6 → Fin 4, parity (label w 2) q = 1 := by
  refine ⟨tables2, by decide +kernel, odd _ (by decide +kernel) ?_⟩
  intro t
  fin_cases t <;> decide +kernel

def tables3 : Pair := (35377685351133663674073109203335968019464754121329618837251339948128444149727940252206896919443416, 35294303293856989894651192682130621559063662064288240391604788222590329339152555458966107097478806)

set_option maxHeartbeats 3000000 in
lemma obstruction3 :
    ∃ w : Pair, allFail w = true ∧ ∀ q : Fin 6 → Fin 4, parity (label w 3) q = 1 := by
  refine ⟨tables3, by decide +kernel, odd _ (by decide +kernel) ?_⟩
  intro t
  fin_cases t <;> decide +kernel

end EfPath

open EfPath in
theorem ef1_four_path_obstruction (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 3) :
    ∃ w : Pair, allFail w = true ∧ ∀ q : Fin 6 → Fin 4, parity (label w j) q = 1 := by
  interval_cases j
  · exact obstruction1
  · exact obstruction2
  exact obstruction3
