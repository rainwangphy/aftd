import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankTwoDownwardObstruction

/-!
# condorcet_rank_three_downward_obstruction

Topic: social_choice   Node: d65569084a00

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/saturated_diagonals.md.

On ten ordered ranks consider two shared uniform inputs and two private uniforms, all independent. Apply a gate to the maximum. Twice more, take the maximum of four copies independent given the shared maximum and apply another gate. There exist three downward gates with integer mark counts that each produce a uniform output, fill every possible diagonal entry to its capacity and copy with probability greater than .501. For the two shared ranks and two conditionally independent final outputs the probability that the maximum is below rank six plus four tenths is strictly below one half.
-/

open Down23
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500

namespace Down10

def direct : Table := fun x i =>
  if x < i then span 2 i else if i=x then (i+1)^2 else 0

def hits (D P : Table) (x j : ℕ) := total (fun i => D x i * total (P i) j) 10
def next (D P : Table) : Table := fun x i =>
  hits D P x (i+1)^4-hits D P x i^4
def row (D : Table) (i : ℕ) := total (fun x => span 2 x * D x i) 10
def col (D P : Table) (j : ℕ) := total (fun i => row D i * P i j) 10
def diag (D P : Table) := total (fun i => row D i * P i i) 10
def ceilingCount (D P : Table) := total (fun x => span 2 x * hits D P x 6 ^ 2) 6

def Legal (H E : ℕ) (D P : Table) : Prop :=
  0 < E ∧ 501*100*H*E < 1000*diag D P ∧
    ∀ i<10, total (P i) 10=E ∧ col D P i=10*H*E ∧
      row D i*P i i=min (row D i) (10*H)*E ∧ ∀ j<10, i<j → P i j=0

def test (H E : ℕ) (D P : Table) :=
  check (fun i => decide (total (P i) 10=E ∧ col D P i=10*H*E ∧
    row D i*P i i=min (row D i) (10*H)*E) &&
    check (fun j => decide (i<j → P i j=0)) 10) 10

lemma legal {H E : ℕ} {D P : Table} (h : 0 < E ∧ 501*100*H*E < 1000*diag D P)
    (t : test H E D P=true) : Legal H E D P := by
  refine ⟨h.1,h.2,fun i hi => ?_⟩
  unfold test at t
  have a := valid t i hi
  rw [Bool.and_eq_true] at a
  have r := of_decide_eq_true a.1
  exact ⟨r.1,r.2.1,r.2.2,fun j hj => of_decide_eq_true (valid a.2 j hj)⟩

def stay (H : ℕ) (D : Table) (i : ℕ) := min (row D i) (10*H)
def supply (H : ℕ) (D : Table) (i : ℕ) := row D i - stay H D i
def need (H : ℕ) (D : Table) (i : ℕ) := 10*H-stay H D (9-i)
def joint (H : ℕ) (D : Table) : Table := fun i j =>
  (if i=j then stay H D i else 0) +
  (min (total (supply H D) (i+1)) (total (need H D) (10-j)) -
   max (total (supply H D) i) (total (need H D) (9-j)))
def marks (D : Table) := multiple (row D) 10
def build (H : ℕ) (D : Table) : Table := fun i j =>
  joint H D i j * (marks D / row D i)
def E := marks direct
def P := build 100 direct
def B := next direct P
def H := (100*E)^4
def G := marks B
def Q := build H B
def C := next B Q
def J := (H*G)^4
def L := marks C
def R := build J C

lemma first : Legal 100 E direct P := legal (by decide +kernel) (by decide +kernel)
lemma second : Legal H G B Q := legal (by decide +kernel) (by decide +kernel)
lemma third : Legal J L C R := legal (by decide +kernel) (by decide +kernel)
lemma bound : 2*(ceilingCount C R + 40*(J*L)^2) < 100*(J*L)^2 := by decide +kernel
end Down10

theorem condorcet_rank_three_downward_obstruction :
    ∃ (F G L : ℕ) (P Q R : Down23.Table),
      let B := Down10.next Down10.direct P
      let C := Down10.next B Q
      let H := (100*F)^4
      let J := (H*G)^4
      Down10.Legal 100 F Down10.direct P ∧ Down10.Legal H G B Q ∧
      Down10.Legal J L C R ∧
      2*(Down10.ceilingCount C R + 40*(J*L)^2) < 100*(J*L)^2 := by
  exact ⟨Down10.E,Down10.G,Down10.L,Down10.P,Down10.Q,Down10.R,
    Down10.first,Down10.second,Down10.third,Down10.bound⟩
