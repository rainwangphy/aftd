import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056ModularBadDifference

/-!
# op1056_five_candidate_arithmetic_exclusion

Topic: combinatorics   Node: ff74e4639cb9

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Let A,B,C,d and x₀ through x₄ be integers with 1≤A≤B≤C<d≤A+B+C, other than A=B=C=1 and d=2. Write M=A+B+C+d. The five bad-difference patterns with common A,B,C,d and respective triples (M,3,x₀),(M,4,x₁),(M,5,x₂),(M−1,4,x₃),(M−1,5,x₄) cannot all hold.
-/

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in

theorem op1056_five_candidate_arithmetic_exclusion (A B C d x0 x1 x2 x3 x4 : ℤ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (hCd : C < d)
    (hd : d ≤ A+B+C) (hex : ¬ (A=1 ∧ B=1 ∧ C=1 ∧ d=2))
    (h0 : op1056_modular_bad_difference A B C d (A+B+C+d) 3 x0)
    (h1 : op1056_modular_bad_difference A B C d (A+B+C+d) 4 x1)
    (h2 : op1056_modular_bad_difference A B C d (A+B+C+d) 5 x2)
    (h3 : op1056_modular_bad_difference A B C d (A+B+C+d-1) 4 x3)
    (h4 : op1056_modular_bad_difference A B C d (A+B+C+d-1) 5 x4) : False := by
  rcases h0 with ⟨l0,u0,e0|e0⟩|⟨l0,u0,e0⟩|⟨l0,u0,e0⟩|⟨l0,u0,ll0,uu0,e0|e0⟩|⟨l0,u0,ll0,uu0,e0|e0⟩|⟨l0,u0,ll0,uu0,e0|e0⟩ <;> first | (clear h1 h2 h3 h4; omega) | skip
  · rcases h1 with ⟨l1,u1,e1|e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩ <;> first | (clear h2 h3 h4; omega) | skip
    · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> first | (clear h2 h4; omega) | skip
      · rcases h2 with ⟨l2,u2,e2|e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩ <;> first | (clear h4; omega) | skip
        · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> (omega)
    · rcases h2 with ⟨l2,u2,e2|e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩ <;> first | (clear h3 h4; omega) | skip
      · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> (clear h3; omega)
    · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> first | (clear h2 h4; omega) | skip
      · rcases h2 with ⟨l2,u2,e2|e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩ <;> first | (clear h4; omega) | skip
        · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> (omega)
  · rcases h2 with ⟨l2,u2,e2|e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩ <;> first | (clear h1 h3 h4; omega) | skip
    · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> first | (clear h1 h3; omega) | skip
      · rcases h1 with ⟨l1,u1,e1|e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩ <;> first | (clear h3; omega) | skip
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
    · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> first | (clear h1 h3; omega) | skip
      · rcases h1 with ⟨l1,u1,e1|e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩ <;> first | (clear h3; omega) | skip
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
  · rcases h2 with ⟨l2,u2,e2|e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩|⟨l2,u2,ll2,uu2,e2|e2⟩ <;> first | (clear h1 h3 h4; omega) | skip
    · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> first | (clear h1 h3; omega) | skip
      · rcases h1 with ⟨l1,u1,e1|e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩ <;> first | (clear h3; omega) | skip
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
    · rcases h4 with ⟨l4,u4,e4|e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩|⟨l4,u4,ll4,uu4,e4|e4⟩ <;> first | (clear h1 h3; omega) | skip
      · rcases h1 with ⟨l1,u1,e1|e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩|⟨l1,u1,ll1,uu1,e1|e1⟩ <;> first | (clear h3; omega) | skip
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
        · rcases h3 with ⟨l3,u3,e3|e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩|⟨l3,u3,ll3,uu3,e3|e3⟩ <;> (omega)
