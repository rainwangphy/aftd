import AFTD.Prelude

/-!
# condorcet_rank_two_downward_obstruction

Topic: social_choice   Node: 08d0378739db

Provenance: helper lemma. OP-4157, IN-2610. Testing the rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/direct_profiles.md.

There are two 23-bin downward transition tables with integer mark counts giving uniform outputs in the following experiment. Start with two shared independent uniform ranks. Apply the first table to their maximum with two more independent uniform ranks. Apply the second table to the maximum of four such outputs independent given the shared ranks. Its diagonal accounts for over half the assignments. For the committee consisting of the shared ranks and two copies of this last output independent given the shared ranks, the probability that its maximum is below 14 plus 9/23 is strictly below one half. The claim uses exact counts, with no lower bound required on the first diagonal.
-/

open Finset
set_option maxHeartbeats 3300000
set_option maxRecDepth 8000
namespace Down23

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => check f n && f n

lemma valid {f : ℕ → Bool} {n : ℕ} (e : check f n = true) :
    ∀ i<n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [check,Bool.and_eq_true] at e
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact e.2
    exact ih e.1 i l

abbrev Table := ℕ → ℕ → ℕ
def legal (D : ℕ) (P : Table) : Prop :=
  0 < D ∧ ∀ i<23, total (P i) 23 = D ∧ ∀ j<23, i<j → P i j=0
def test (D : ℕ) (P : Table) :=
  check (fun i => decide (total (P i) 23 = D) &&
    check (fun j => decide (i<j → P i j=0)) 23) 23
lemma good {D : ℕ} {P : Table} (hd : 0 < D) (e : test D P = true) : legal D P := by
  refine ⟨hd,fun i hi => ?_⟩
  unfold test at e
  have l := valid e i hi
  rw [Bool.and_eq_true] at l
  exact ⟨of_decide_eq_true l.1,fun j hj => of_decide_eq_true (valid l.2 j hj)⟩

def span (d i : ℕ) := (i+1)^d-i^d
def mass1 (P : Table) (j : ℕ) := total (fun i => span 4 i * P i j) 23
def cum (P : Table) (x j : ℕ) := total (fun i =>
  (if x < i then span 2 i else if i=x then (i+1)^2 else 0) * total (P i) j) 23
def four (P : Table) (x i : ℕ) := cum P x (i+1) ^ 4 - cum P x i ^ 4
def freq (P : Table) (i : ℕ) := total (fun x => span 2 x * four P x i) 23
def mass2 (P Q : Table) (j : ℕ) := total (fun i => freq P i * Q i j) 23
def below (P Q : Table) (x : ℕ) := total (fun i => four P x i * total (Q i) 14) 23
def count (P Q : Table) := total (fun x => span 2 x * (below P Q x)^2) 14
def bins (D : ℕ) := (23^2*D)^4

def first : Table
  | 0,0 => 1
  | 1,1 => 15
  | 2,2 => 65
  | 3,1 => 175
  | 4,4 => 369
  | 5,5 => 671
  | 6,6 => 1105
  | 7,7 => 1695
  | 8,8 => 2465
  | 9,5 => 3439
  | 10,10 => 4641
  | 11,1 => 2688
  | 11,2 => 3407
  | 12,11 => 7825
  | 13,5 => 942
  | 13,6 => 8913
  | 14,13 => 42
  | 14,14 => 12167
  | 15,9 => 4811
  | 15,10 => 7526
  | 15,11 => 2574
  | 16,15 => 6829
  | 16,16 => 11156
  | 17,0 => 12166
  | 17,1 => 9289
  | 18,16 => 1011
  | 18,17 => 12167
  | 18,18 => 12167
  | 19,6 => 2149
  | 19,7 => 10472
  | 19,8 => 9702
  | 19,9 => 7356
  | 20,13 => 4809
  | 20,15 => 5338
  | 20,19 => 12167
  | 20,20 => 12167
  | 21,2 => 8695
  | 21,3 => 12167
  | 21,4 => 11798
  | 21,5 => 7115
  | 22,11 => 1768
  | 22,12 => 12167
  | 22,13 => 7316
  | 22,21 => 12167
  | 22,22 => 12167
  | _,_ => 0

def multiple (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => multiple f i * f i
def D := multiple (span 4) 23
def P (i j : ℕ) := first i j * (D / span 4 i)
def unit := 23*bins D
def w (i : ℕ) := freq P i
def top : Table
  | 14,14 => unit
  | 15,15 => w 15
  | 16,15 => unit - w 15
  | 16,16 => unit - (w 17-unit)
  | 17,16 => w 17 - unit
  | 17,17 => unit
  | 18,18 => unit - (w 19-unit)
  | 19,18 => w 19-unit
  | 19,19 => unit
  | 21,20 => unit
  | 21,21 => unit
  | 22,22 => unit
  | _,_ => 0
def remain (i : ℕ) := w i - total (top i) 23
def keep (i : ℕ) := if i < 14 then min unit (remain i) else 0
def free (i : ℕ) := remain i - keep i
def room (i : ℕ) := unit - keep i
def second (i j : ℕ) :=
  if j < 14 then (if i=j then keep i else 0) +
    (min (total free (i+1)) (total room (j+1)) - max (total free i) (total room j))
  else top i j
def E := multiple w 23
def Q (i j : ℕ) := second i j * (E/w i)

lemma pcheck : 0 < D ∧ test D P = true ∧
    check (fun j => decide (mass1 P j=23^3*D)) 23 = true := by decide +kernel
lemma qcheck : 0 < E ∧ test E Q = true ∧
    check (fun j => decide (mass2 P Q j=23*bins D*E)) 23 = true := by decide +kernel
lemma finalcheck : 2*(count P Q+9*23*(bins D*E)^2) < 23^2*(bins D*E)^2 := by decide +kernel
lemma diag : 2*total (fun i => freq P i*Q i i) 23 > 23^2*bins D*E := by decide +kernel

end Down23

theorem condorcet_rank_two_downward_obstruction :
    ∃ (D E : ℕ) (P Q : Down23.Table), Down23.legal D P ∧ Down23.legal E Q ∧
      (∀ j<23, Down23.mass1 P j=23^3*D) ∧
      (∀ j<23, Down23.mass2 P Q j=23*Down23.bins D*E) ∧
      2*Down23.total (fun i => Down23.freq P i*Q i i) 23 > 23^2*Down23.bins D*E ∧
      2*(Down23.count P Q+9*23*(Down23.bins D*E)^2) < 23^2*(Down23.bins D*E)^2 := by
  obtain ⟨hd,hp,hm⟩ := Down23.pcheck
  obtain ⟨he,hq,hn⟩ := Down23.qcheck
  exact ⟨_,_,_,_,Down23.good hd hp,Down23.good he hq,
    fun j hj => of_decide_eq_true (Down23.valid hm j hj),
    fun j hj => of_decide_eq_true (Down23.valid hn j hj),Down23.diag,Down23.finalcheck⟩
