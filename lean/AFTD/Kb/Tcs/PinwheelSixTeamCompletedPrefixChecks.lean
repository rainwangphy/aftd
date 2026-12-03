import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_completed_prefix_checks

Topic: algorithms   Node: a24011c49131

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

After n blocks of the six-team finite certificate, the first n blocks have passed. Each block contains the exact prefix branches listed in the definition, in ascending order of first period. All 43 first periods are covered in 50 blocks.
-/

set_option Elab.async false
namespace SixPrefixVerification2742

def checks : ℕ → Prop
  | 0 => SixTree2742.band 4 [(2,1)] 3 = true ∧
    SixTree2742.band 4 [(2,1)] 4 = true ∧
    SixTree2742.rootsBeyond 2 = true ∧
    SixTree2742.band 4 [(3,1)] 4 = true
  | 1 => SixTree2742.band 4 [(3,1)] 5 = true ∧
    SixTree2742.band 4 [(3,1)] 6 = true ∧
    SixTree2742.band 4 [(3,1)] 7 = true ∧
    SixTree2742.band 4 [(3,1)] 8 = true ∧
    SixTree2742.rootsBeyond 3 = true
  | 2 => SixTree2742.band 4 [(4,1)] 5 = true
  | 3 => SixTree2742.band 4 [(4,1)] 6 = true
  | 4 => SixTree2742.band 4 [(4,1)] 7 = true ∧
    SixTree2742.band 4 [(4,1)] 8 = true ∧
    SixTree2742.band 4 [(4,1)] 9 = true ∧
    SixTree2742.band 4 [(4,1)] 10 = true ∧
    SixTree2742.band 4 [(4,1)] 11 = true ∧
    SixTree2742.rootsBeyond 4 = true
  | 5 => SixTree2742.band 4 [(5,1)] 6 = true ∧
    SixTree2742.band 4 [(5,1)] 7 = true ∧
    SixTree2742.band 4 [(5,1)] 8 = true ∧
    SixTree2742.band 4 [(5,1)] 9 = true ∧
    SixTree2742.band 4 [(5,1)] 10 = true ∧
    SixTree2742.band 4 [(5,1)] 11 = true ∧
    SixTree2742.band 4 [(5,1)] 12 = true ∧
    SixTree2742.band 4 [(5,1)] 13 = true ∧
    SixTree2742.band 4 [(5,1)] 14 = true ∧
    SixTree2742.rootsBeyond 5 = true ∧
    SixTree2742.band 4 [(6,1)] 7 = true
  | 6 => SixTree2742.band 4 [(6,1)] 8 = true ∧
    SixTree2742.band 4 [(6,1)] 9 = true ∧
    SixTree2742.band 4 [(6,1)] 10 = true ∧
    SixTree2742.band 4 [(6,1)] 11 = true ∧
    SixTree2742.band 4 [(6,1)] 12 = true ∧
    SixTree2742.band 4 [(6,1)] 13 = true ∧
    SixTree2742.band 4 [(6,1)] 14 = true ∧
    SixTree2742.band 4 [(6,1)] 15 = true ∧
    SixTree2742.band 4 [(6,1)] 16 = true ∧
    SixTree2742.rootsBeyond 6 = true
  | 7 => SixTree2742.band 4 [(7,1)] 8 = true
  | 8 => SixTree2742.band 4 [(7,1)] 9 = true ∧
    SixTree2742.band 4 [(7,1)] 10 = true ∧
    SixTree2742.band 4 [(7,1)] 11 = true
  | 9 => SixTree2742.band 4 [(7,1)] 12 = true ∧
    SixTree2742.band 4 [(7,1)] 13 = true ∧
    SixTree2742.band 4 [(7,1)] 14 = true ∧
    SixTree2742.band 4 [(7,1)] 15 = true ∧
    SixTree2742.band 4 [(7,1)] 16 = true ∧
    SixTree2742.band 4 [(7,1)] 17 = true ∧
    SixTree2742.band 4 [(7,1)] 18 = true ∧
    SixTree2742.rootsBeyond 7 = true
  | 10 => SixTree2742.band 4 [(8,1)] 9 = true
  | 11 => SixTree2742.band 4 [(8,1)] 10 = true
  | 12 => SixTree2742.band 4 [(8,1)] 11 = true ∧
    SixTree2742.band 4 [(8,1)] 12 = true ∧
    SixTree2742.band 4 [(8,1)] 13 = true ∧
    SixTree2742.band 4 [(8,1)] 14 = true ∧
    SixTree2742.band 4 [(8,1)] 15 = true ∧
    SixTree2742.band 4 [(8,1)] 16 = true ∧
    SixTree2742.band 4 [(8,1)] 17 = true ∧
    SixTree2742.band 4 [(8,1)] 18 = true ∧
    SixTree2742.band 4 [(8,1)] 19 = true ∧
    SixTree2742.rootsBeyond 8 = true
  | 13 => SixTree2742.band 4 [(9,1)] 10 = true
  | 14 => SixTree2742.band 4 [(9,1)] 11 = true
  | 15 => SixTree2742.band 4 [(9,1)] 12 = true ∧
    SixTree2742.band 4 [(9,1)] 13 = true
  | 16 => SixTree2742.band 4 [(9,1)] 14 = true ∧
    SixTree2742.band 4 [(9,1)] 15 = true ∧
    SixTree2742.band 4 [(9,1)] 16 = true ∧
    SixTree2742.band 4 [(9,1)] 17 = true ∧
    SixTree2742.band 4 [(9,1)] 18 = true ∧
    SixTree2742.band 4 [(9,1)] 19 = true ∧
    SixTree2742.band 4 [(9,1)] 20 = true ∧
    SixTree2742.band 4 [(9,1)] 21 = true ∧
    SixTree2742.rootsBeyond 9 = true
  | 17 => SixTree2742.band 4 [(10,1)] 11 = true
  | 18 => SixTree2742.band 4 [(10,1)] 12 = true
  | 19 => SixTree2742.band 4 [(10,1)] 13 = true ∧
    SixTree2742.band 4 [(10,1)] 14 = true
  | 20 => SixTree2742.band 4 [(10,1)] 15 = true ∧
    SixTree2742.band 4 [(10,1)] 16 = true ∧
    SixTree2742.band 4 [(10,1)] 17 = true ∧
    SixTree2742.band 4 [(10,1)] 18 = true ∧
    SixTree2742.band 4 [(10,1)] 19 = true ∧
    SixTree2742.band 4 [(10,1)] 20 = true ∧
    SixTree2742.band 4 [(10,1)] 21 = true ∧
    SixTree2742.band 4 [(10,1)] 22 = true ∧
    SixTree2742.rootsBeyond 10 = true
  | 21 => SixTree2742.band 4 [(11,1)] 12 = true
  | 22 => SixTree2742.band 4 [(11,1)] 13 = true
  | 23 => SixTree2742.band 4 [(11,1)] 14 = true
  | 24 => SixTree2742.band 4 [(11,1)] 15 = true ∧
    SixTree2742.band 4 [(11,1)] 16 = true ∧
    SixTree2742.band 4 [(11,1)] 17 = true
  | 25 => SixTree2742.band 4 [(11,1)] 18 = true ∧
    SixTree2742.band 4 [(11,1)] 19 = true ∧
    SixTree2742.band 4 [(11,1)] 20 = true ∧
    SixTree2742.band 4 [(11,1)] 21 = true ∧
    SixTree2742.band 4 [(11,1)] 22 = true ∧
    SixTree2742.band 4 [(11,1)] 23 = true ∧
    SixTree2742.rootsBeyond 11 = true
  | 26 => SixTree2742.band 4 [(12,1)] 13 = true
  | 27 => SixTree2742.band 4 [(12,1)] 14 = true
  | 28 => SixTree2742.band 4 [(12,1)] 15 = true ∧
    SixTree2742.band 4 [(12,1)] 16 = true
  | 29 => SixTree2742.band 4 [(12,1)] 17 = true ∧
    SixTree2742.band 4 [(12,1)] 18 = true ∧
    SixTree2742.band 4 [(12,1)] 19 = true ∧
    SixTree2742.band 4 [(12,1)] 20 = true ∧
    SixTree2742.band 4 [(12,1)] 21 = true ∧
    SixTree2742.band 4 [(12,1)] 22 = true ∧
    SixTree2742.band 4 [(12,1)] 23 = true ∧
    SixTree2742.band 4 [(12,1)] 24 = true ∧
    SixTree2742.rootsBeyond 12 = true
  | 30 => SixTree2742.band 4 [(13,1)] 14 = true
  | 31 => SixTree2742.band 4 [(13,1)] 15 = true
  | 32 => SixTree2742.band 4 [(13,1)] 16 = true ∧
    SixTree2742.band 4 [(13,1)] 17 = true
  | 33 => SixTree2742.band 4 [(13,1)] 18 = true ∧
    SixTree2742.band 4 [(13,1)] 19 = true ∧
    SixTree2742.band 4 [(13,1)] 20 = true ∧
    SixTree2742.band 4 [(13,1)] 21 = true ∧
    SixTree2742.band 4 [(13,1)] 22 = true ∧
    SixTree2742.band 4 [(13,1)] 23 = true ∧
    SixTree2742.band 4 [(13,1)] 24 = true ∧
    SixTree2742.band 4 [(13,1)] 25 = true ∧
    SixTree2742.rootsBeyond 13 = true
  | 34 => SixTree2742.band 4 [(14,1)] 15 = true
  | 35 => SixTree2742.band 4 [(14,1)] 16 = true
  | 36 => SixTree2742.band 4 [(14,1)] 17 = true ∧
    SixTree2742.band 4 [(14,1)] 18 = true ∧
    SixTree2742.band 4 [(14,1)] 19 = true
  | 37 => SixTree2742.band 4 [(14,1)] 20 = true ∧
    SixTree2742.band 4 [(14,1)] 21 = true ∧
    SixTree2742.band 4 [(14,1)] 22 = true ∧
    SixTree2742.band 4 [(14,1)] 23 = true ∧
    SixTree2742.band 4 [(14,1)] 24 = true ∧
    SixTree2742.band 4 [(14,1)] 25 = true ∧
    SixTree2742.band 4 [(14,1)] 26 = true ∧
    SixTree2742.rootsBeyond 14 = true ∧
    SixTree2742.band 4 [(15,1)] 16 = true
  | 38 => SixTree2742.band 4 [(15,1)] 17 = true ∧
    SixTree2742.band 4 [(15,1)] 18 = true
  | 39 => SixTree2742.band 4 [(15,1)] 19 = true ∧
    SixTree2742.band 4 [(15,1)] 20 = true ∧
    SixTree2742.band 4 [(15,1)] 21 = true ∧
    SixTree2742.band 4 [(15,1)] 22 = true ∧
    SixTree2742.band 4 [(15,1)] 23 = true ∧
    SixTree2742.band 4 [(15,1)] 24 = true ∧
    SixTree2742.band 4 [(15,1)] 25 = true ∧
    SixTree2742.band 4 [(15,1)] 26 = true ∧
    SixTree2742.band 4 [(15,1)] 27 = true ∧
    SixTree2742.rootsBeyond 15 = true
  | 40 => SixTree2742.band 4 [(16,1)] 17 = true ∧
    SixTree2742.band 4 [(16,1)] 18 = true
  | 41 => SixTree2742.band 4 [(16,1)] 19 = true ∧
    SixTree2742.band 4 [(16,1)] 20 = true ∧
    SixTree2742.band 4 [(16,1)] 21 = true ∧
    SixTree2742.band 4 [(16,1)] 22 = true ∧
    SixTree2742.band 4 [(16,1)] 23 = true ∧
    SixTree2742.band 4 [(16,1)] 24 = true ∧
    SixTree2742.band 4 [(16,1)] 25 = true ∧
    SixTree2742.band 4 [(16,1)] 26 = true ∧
    SixTree2742.band 4 [(16,1)] 27 = true ∧
    SixTree2742.rootsBeyond 16 = true
  | 42 => SixTree2742.band 4 [(17,1)] 18 = true ∧
    SixTree2742.band 4 [(17,1)] 19 = true
  | 43 => SixTree2742.band 4 [(17,1)] 20 = true ∧
    SixTree2742.band 4 [(17,1)] 21 = true ∧
    SixTree2742.band 4 [(17,1)] 22 = true ∧
    SixTree2742.band 4 [(17,1)] 23 = true ∧
    SixTree2742.band 4 [(17,1)] 24 = true ∧
    SixTree2742.band 4 [(17,1)] 25 = true ∧
    SixTree2742.band 4 [(17,1)] 26 = true ∧
    SixTree2742.band 4 [(17,1)] 27 = true ∧
    SixTree2742.band 4 [(17,1)] 28 = true ∧
    SixTree2742.rootsBeyond 17 = true ∧
    SixTree2742.band 4 [(18,1)] 19 = true
  | 44 => SixTree2742.band 4 [(18,1)] 20 = true ∧
    SixTree2742.band 4 [(18,1)] 21 = true ∧
    SixTree2742.band 4 [(18,1)] 22 = true ∧
    SixTree2742.band 4 [(18,1)] 23 = true ∧
    SixTree2742.band 4 [(18,1)] 24 = true ∧
    SixTree2742.band 4 [(18,1)] 25 = true ∧
    SixTree2742.band 4 [(18,1)] 26 = true ∧
    SixTree2742.band 4 [(18,1)] 27 = true ∧
    SixTree2742.band 4 [(18,1)] 28 = true ∧
    SixTree2742.band 4 [(18,1)] 29 = true ∧
    SixTree2742.rootsBeyond 18 = true ∧
    SixTree2742.band 4 [(19,1)] 20 = true
  | 45 => SixTree2742.band 4 [(19,1)] 21 = true ∧
    SixTree2742.band 4 [(19,1)] 22 = true ∧
    SixTree2742.band 4 [(19,1)] 23 = true ∧
    SixTree2742.band 4 [(19,1)] 24 = true ∧
    SixTree2742.band 4 [(19,1)] 25 = true ∧
    SixTree2742.band 4 [(19,1)] 26 = true ∧
    SixTree2742.band 4 [(19,1)] 27 = true ∧
    SixTree2742.band 4 [(19,1)] 28 = true ∧
    SixTree2742.band 4 [(19,1)] 29 = true ∧
    SixTree2742.rootsBeyond 19 = true ∧
    SixTree2742.band 4 [(20,1)] 21 = true ∧
    SixTree2742.band 4 [(20,1)] 22 = true ∧
    SixTree2742.band 4 [(20,1)] 23 = true
  | 46 => SixTree2742.band 4 [(20,1)] 24 = true ∧
    SixTree2742.band 4 [(20,1)] 25 = true ∧
    SixTree2742.band 4 [(20,1)] 26 = true ∧
    SixTree2742.band 4 [(20,1)] 27 = true ∧
    SixTree2742.band 4 [(20,1)] 28 = true ∧
    SixTree2742.band 4 [(20,1)] 29 = true ∧
    SixTree2742.band 4 [(20,1)] 30 = true ∧
    SixTree2742.rootsBeyond 20 = true ∧
    SixTree2742.band 4 [(21,1)] 22 = true ∧
    SixTree2742.band 4 [(21,1)] 23 = true ∧
    SixTree2742.band 4 [(21,1)] 24 = true ∧
    SixTree2742.band 4 [(21,1)] 25 = true ∧
    SixTree2742.band 4 [(21,1)] 26 = true ∧
    SixTree2742.band 4 [(21,1)] 27 = true ∧
    SixTree2742.band 4 [(21,1)] 28 = true ∧
    SixTree2742.band 4 [(21,1)] 29 = true ∧
    SixTree2742.band 4 [(21,1)] 30 = true ∧
    SixTree2742.rootsBeyond 21 = true ∧
    SixTree2742.band 4 [(22,1)] 23 = true ∧
    SixTree2742.band 4 [(22,1)] 24 = true ∧
    SixTree2742.band 4 [(22,1)] 25 = true ∧
    SixTree2742.band 4 [(22,1)] 26 = true ∧
    SixTree2742.band 4 [(22,1)] 27 = true ∧
    SixTree2742.band 4 [(22,1)] 28 = true ∧
    SixTree2742.band 4 [(22,1)] 29 = true ∧
    SixTree2742.band 4 [(22,1)] 30 = true
  | 47 => SixTree2742.band 4 [(22,1)] 31 = true ∧
    SixTree2742.rootsBeyond 22 = true ∧
    SixTree2742.band 4 [(23,1)] 24 = true ∧
    SixTree2742.band 4 [(23,1)] 25 = true ∧
    SixTree2742.band 4 [(23,1)] 26 = true ∧
    SixTree2742.band 4 [(23,1)] 27 = true ∧
    SixTree2742.band 4 [(23,1)] 28 = true ∧
    SixTree2742.band 4 [(23,1)] 29 = true ∧
    SixTree2742.band 4 [(23,1)] 30 = true ∧
    SixTree2742.band 4 [(23,1)] 31 = true ∧
    SixTree2742.rootsBeyond 23 = true ∧
    SixTree2742.band 4 [(24,1)] 25 = true ∧
    SixTree2742.band 4 [(24,1)] 26 = true ∧
    SixTree2742.band 4 [(24,1)] 27 = true ∧
    SixTree2742.band 4 [(24,1)] 28 = true ∧
    SixTree2742.band 4 [(24,1)] 29 = true ∧
    SixTree2742.band 4 [(24,1)] 30 = true ∧
    SixTree2742.band 4 [(24,1)] 31 = true ∧
    SixTree2742.rootsBeyond 24 = true ∧
    SixTree2742.band 4 [(25,1)] 26 = true ∧
    SixTree2742.band 4 [(25,1)] 27 = true ∧
    SixTree2742.band 4 [(25,1)] 28 = true ∧
    SixTree2742.band 4 [(25,1)] 29 = true ∧
    SixTree2742.band 4 [(25,1)] 30 = true ∧
    SixTree2742.band 4 [(25,1)] 31 = true ∧
    SixTree2742.band 4 [(25,1)] 32 = true
  | 48 => SixTree2742.rootsBeyond 25 = true ∧
    SixTree2742.band 4 [(26,1)] 27 = true ∧
    SixTree2742.band 4 [(26,1)] 28 = true ∧
    SixTree2742.band 4 [(26,1)] 29 = true ∧
    SixTree2742.band 4 [(26,1)] 30 = true ∧
    SixTree2742.band 4 [(26,1)] 31 = true ∧
    SixTree2742.band 4 [(26,1)] 32 = true ∧
    SixTree2742.rootsBeyond 26 = true ∧
    SixTree2742.band 4 [(27,1)] 28 = true ∧
    SixTree2742.band 4 [(27,1)] 29 = true ∧
    SixTree2742.band 4 [(27,1)] 30 = true ∧
    SixTree2742.band 4 [(27,1)] 31 = true ∧
    SixTree2742.band 4 [(27,1)] 32 = true ∧
    SixTree2742.rootsBeyond 27 = true ∧
    SixTree2742.root 28 = true ∧
    SixTree2742.root 29 = true ∧
    SixTree2742.root 30 = true ∧
    SixTree2742.root 31 = true ∧
    SixTree2742.root 32 = true ∧
    SixTree2742.root 33 = true ∧
    SixTree2742.root 34 = true ∧
    SixTree2742.root 35 = true ∧
    SixTree2742.root 36 = true ∧
    SixTree2742.root 37 = true ∧
    SixTree2742.root 38 = true ∧
    SixTree2742.root 39 = true
  | 49 => SixTree2742.root 40 = true ∧
    SixTree2742.root 41 = true ∧
    SixTree2742.root 42 = true ∧
    SixTree2742.root 43 = true ∧
    SixTree2742.root 44 = true
  | _ => True

def completed : ℕ → Prop
  | 0 => True
  | n+1 => completed n ∧ checks n

theorem extract (n i : ℕ) (ready : completed n) (lt : i<n) : checks i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i; exact ready.2
    · exact ih ready.1 (by omega)
end SixPrefixVerification2742

def pinwheel_six_team_completed_prefix_checks : ℕ → Prop := SixPrefixVerification2742.completed
