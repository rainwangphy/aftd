import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanSharpSignBlock
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_extended_sharp_block_concatenation

Topic: combinatorics   Node: 01477065c998

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

The finite sign walk formed from any concatenation of +, −+++, and −−++++−+++ has exactly as many witnessed up-steps as down-steps.
-/

namespace RecamanSharp

theorem valid_free (p : List Bool) (hp : valid p) : valid (p++[true]) := by
  let x := [true]
  have tails : x.tails.all (fun z => decide (allowed (RecamanProgram.sig z)))=true := by decide
  have extOK : profiles.all (fun z => decide (allowed (extend z x)))=true := by decide
  intro y hy
  rcases decomp (p:=p) (x:=x) hy with h | ⟨z,hz,rfl⟩
  · exact of_decide_eq_true (List.all_eq_true.mp tails y ((List.mem_tails _ _).mpr h))
  · have e : RecamanProgram.sig (z++x)=extend (RecamanProgram.sig z) x := RecamanProgram.append z x
    rw [e]
    rcases hp z hz with high|small
    · left
      change 4≤ (RecamanProgram.sig z).1+1
      omega
    · exact of_decide_eq_true (List.all_eq_true.mp extOK _ small)

theorem free_score (p : List Bool) (hp : valid p) : score p [true]=0 := by
  have no : query p=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨y,hy,hit⟩ := (query_true p).mp yes
    have t := hp y hy
    rw [hit] at t
    exact (by decide : ¬allowed (1,-1)) t
  simp [score,no]

theorem extended_score (blocks : List (Option Bool)) (p : List Bool) (hp : valid p) :
    score p (blocks.flatMap recaman_extended_sharp_block)=(blocks.flatMap recaman_extended_sharp_block).count false := by
  induction blocks generalizing p with
  | nil => simp [score]
  | cons b l ih =>
    simp only [List.flatMap_cons,List.count_append,score_append]
    cases b with
    | none => rw [recaman_extended_sharp_block,free_score p hp,ih _ (valid_free p hp)]; simp
    | some b => rw [recaman_extended_sharp_block,block_score p hp b,ih _ (valid_block p hp b)]

def isValid (w : List Bool) := w.tails.all (fun x => decide (allowed (RecamanProgram.sig x)))

theorem valid_of_test {w : List Bool} (v : isValid w=true) : valid w := by
  intro y hy
  exact of_decide_eq_true (List.all_eq_true.mp v y ((List.mem_tails _ _).mpr hy))

def palette : List (Option Bool) := [none,some false,some true]

def bonusBound : ℕ → List Bool → ℕ → Bool
  | 0,p,_ => isValid p
  | f+1,p,k => isValid p || palette.all (fun b =>
      let x := recaman_extended_sharp_block b
      let gain := score p x-x.count false
      decide (gain≤ k) && bonusBound f (p++x) (k-gain))

theorem bonus_bound_sound {f : ℕ} {p : List Bool} {k : ℕ} (h : bonusBound f p k=true)
    (bs : List (Option Bool)) : score p (bs.flatMap recaman_extended_sharp_block) ≤
      (bs.flatMap recaman_extended_sharp_block).count false+k := by
  induction f generalizing p k bs with
  | zero => rw [extended_score bs p (valid_of_test h)]; omega
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with v|hnext
    · rw [extended_score bs p (valid_of_test v)]; omega
    · cases bs with
      | nil => simp [score]
      | cons b bs =>
        have mb : b∈palette := by cases b with
          | none => decide
          | some b => cases b <;> decide
        have cap := List.all_eq_true.mp hnext b mb
        simp only [Bool.and_eq_true,decide_eq_true_eq] at cap
        have tail := ih cap.2 bs
        simp only [List.flatMap_cons,List.count_append,score_append]
        omega

end RecamanSharp

theorem recaman_extended_sharp_block_concatenation (blocks : List (Option Bool)) :
    let w := blocks.flatMap recaman_extended_sharp_block
    let u : Fin (w.length+1) → ℤ := fun i => (recaman_word_displacement_area (w.take i.val)).1
    (finite_walk_witnessed_up_steps u).card=(finite_walk_down_steps u).card := by
  change (finite_walk_witnessed_up_steps (RecamanSharp.path _)).card =
    (finite_walk_down_steps (RecamanSharp.path _)).card
  rw [RecamanSharp.score_card,RecamanSharp.down_card]
  exact RecamanSharp.extended_score blocks [] RecamanSharp.valid_empty
