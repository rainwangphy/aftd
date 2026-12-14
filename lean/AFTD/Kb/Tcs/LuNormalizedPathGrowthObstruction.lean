import AFTD.Prelude
import AFTD.Kb.Tcs.V

/-!
# lu_normalized_path_growth_obstruction

Topic: graphs   Node: 1b97a596651a

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

For the coefficient recurrence LUFive.scan over residues modulo five, normalizing the initial weight to one, at h=31 the counts for three and five additional weights are 11 and 5 respectively. The first is therefore not bounded above by the second for all h≥4.
-/

namespace LUFive

/-- Ascending coefficients in t, reduced modulo five. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

def bump (a : Row) : Row := (0,a.1,a.2.1,a.2.2.1)

def minus (a : Row) (c : ℕ) (b : Row) : Row :=
  ((a.1+25-c*b.1)%5, (a.2.1+25-c*b.2.1)%5,
    (a.2.2.1+25-c*b.2.2.1)%5, (a.2.2.2+25-c*b.2.2.2)%5)

/-- Continuant after removal of its compulsory X factor in odd degree.
    Used here on at most six edges, so four coefficients suffice. -/
def poly (w : List ℕ) : Row :=
  let e : Row := (1,0,0,0)
  (w.foldl (fun (s : Bool × Row × Row) c =>
    (!s.1, minus (if s.1 then bump s.2.1 else s.2.1) c s.2.2, s.2.1))
    (true,e,e)).2.1

/-- t^i modulo the monic polynomial D of degree two or three. -/
def power (D : Row) : ℕ → Row
  | 0 => (1,0,0,0)
  | i+1 =>
    let a := power D i
    minus (bump a) (if D.2.2.2 == 1 then a.2.2.1 else a.2.1) D

def scaled (a : Row) (c : ℕ) : Row :=
  (a.1*c%5,a.2.1*c%5,a.2.2.1*c%5,a.2.2.2*c%5)

/-- Number of nonzero multipliers of L(0)R−R(0)L equal to the
    remainder of t^h modulo tD. This tests the boundary conditions on a path. -/
def matchesPath (h : ℕ) (w : List ℕ) : ℕ :=
  let L := poly w.tail
  let R := poly w.dropLast
  let V := minus (scaled R L.1) R.1 L
  let T := bump (power (poly w) (h-1))
  ([1,2,3,4].filter fun a => scaled V a == T).length

/-- Enumerate r further nonzero weights after the given prefix. -/
def scan (h : ℕ) : ℕ → List ℕ → ℕ
  | 0,w => matchesPath h w
  | r+1,w => scan h r (w++[1]) + scan h r (w++[2]) + scan h r (w++[3]) + scan h r (w++[4])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma small : scan 31 3 [1] = 11 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma large1 : scan 31 4 [1,1] = 2 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma large2 : scan 31 4 [1,2] = 2 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma large3 : scan 31 4 [1,3] = 1 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma large4 : scan 31 4 [1,4] = 0 := by decide +kernel
lemma splitScan (h r : ℕ) : scan h (r+1) [1] =
    scan h r [1,1]+scan h r [1,2]+scan h r [1,3]+scan h r [1,4] := by
  simp only [scan,List.cons_append,List.nil_append]
end LUFive

open LUFive in
set_option maxHeartbeats 1800000 in
theorem lu_normalized_path_growth_obstruction :
    scan 31 3 [1] = 11 ∧ scan 31 5 [1] = 5 ∧
    ¬ (∀ h : ℕ, 4 ≤ h → scan h 3 [1] ≤ scan h 5 [1]) := by
  have g : scan 31 5 [1]=5 := by
    rw [splitScan 31 4]
    rw [large1,large2,large3,large4]
  refine ⟨small,g,fun h => ?_⟩
  have he := h 31 (by decide)
  rw [small,g] at he
  exact absurd he (by decide)
