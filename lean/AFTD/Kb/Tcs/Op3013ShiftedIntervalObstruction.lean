import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_shifted_interval_obstruction

Topic: automata   Node: 6c808cf084e9

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Experiment 83549 supplied this counterexample to a proposed family of shifted intervals in the small-suffix case. Experiment 83548 shows the need to allow early exits.

There exists a list w of natural numbers satisfying Ready with progress and identity labels for n=11, d=3, e=5, r=2, D=4, also satisfying Cycle.Prepared for progress and n=11, whose letter at zero-based position 15 exists and equals 2. For any Boolean reversal and exit mode, any of the nine interval modes, and any shift index from 0 through 16, the fold from 0 of the indicated shifted interval transition on this word finishes at a state different from 3.
-/

namespace GateWidth.Plateau

def progress (q t : ℕ) := if t = q+1 then q+2 else q+1

def band (d : ℕ) (rev : Bool) (mode : Fin 9) (t : ℕ) : ℕ × ℕ :=
  let u := if t ≤ d then t else 0
  let a := if rev then d-u else u
  match mode.val with
  | 0 => (a,a)
  | 1 => (0,a)
  | 2 => (a,d)
  | 3 => (a,2*a)
  | 4 => (a,a+d)
  | 5 => (2*a,3*a)
  | 6 => (2*a,2*a+d)
  | 7 => (a,2*d-a)
  | _ => (a/2,a)

/-- The signed shift is s minus the number of upper positions after the first. -/
def move (n d : ℕ) (rev : Bool) (mode : Fin 9) (useLabel : Bool) (s q t : ℕ) : ℕ :=
  let M := n-(d+1)
  let pair := band d rev mode t
  if n < q then n+1
  else if q < d then if t = q+1 then n+1 else q+1
  else if q = d then d+1
  else if pair.1+M ≤ q-(d+1)+s ∧ q-(d+1)+s ≤ pair.2+M then d+1+(pair.1+M-s)
  else if q < n then q+1
  else if useLabel then min d t else d

def word : List ℕ := [11,11,11,11, 11,11,11,1,11,11,1,2,1,2,1,2, 1]

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

lemma tracking :
    Ready progress id word 11 3 5 2 4 ∧ Cycle.Prepared progress 11 word := by
  have letters (i : ℕ) (hi : i < word.length) :
      word[i] ≤ 11 ∧ (i+1 < word[i] ∨ word[i]+5+1 ≤ i) := by
    have all : ∀ j : Fin word.length,
        word[j.val]'j.isLt ≤ 11 ∧ (j.val+1 < word[j.val]'j.isLt ∨ word[j.val]'j.isLt+5+1 ≤ j.val) := by decide
    exact all ⟨i,hi⟩
  have len : word.length=17 := rfl
  have full : Cycle.Prepared progress 11 word := by
    intro j i hi hj ji ij
    have := letters i hi
    unfold progress
    split <;> omega
  refine ⟨⟨by decide,?_,?_,rfl,by decide,rfl,?_,letters,?_⟩,full⟩
  · intro q a
    unfold progress
    split <;> omega
  · intro a i ai _
    change a ≤ i at ai
    unfold progress
    split <;> omega
  · intro i hi h
    exact full i i hi (by omega) le_rfl (by omega)
  intro i hi a
  have eq : i=16 := by omega
  subst i
  change 1+17 ≤ 3+16
  decide

def survives (rev : Bool) (mode : Fin 9) (useLabel : Bool) : Prop :=
  ∀ s : Fin 17, word.foldl (move 11 3 rev mode useLabel s) 0 ≠ 3

lemma all_survive (rev : Bool) (mode : Fin 9) (useLabel : Bool) :
    survives rev mode useLabel := by
  unfold survives
  cases rev <;> fin_cases mode <;> cases useLabel <;> decide

end GateWidth.Plateau

theorem op_3013_shifted_interval_obstruction :
    ∃ w : List ℕ, GateWidth.Ready GateWidth.Plateau.progress id w 11 3 5 2 4 ∧
      GateWidth.Cycle.Prepared GateWidth.Plateau.progress 11 w ∧
      (∃ hw : 15 < w.length, w[15] = 2) ∧
      ∀ (rev : Bool) (mode : Fin 9) (useLabel : Bool) (s : Fin 17),
        w.foldl (GateWidth.Plateau.move 11 3 rev mode useLabel s) 0 ≠ 3 := by
  exact ⟨GateWidth.Plateau.word,GateWidth.Plateau.tracking.1,GateWidth.Plateau.tracking.2,
    ⟨by decide,rfl⟩,GateWidth.Plateau.all_survive⟩
