import AFTD.Prelude
import AFTD.Kb.Tcs.StPrivatePairObstruction

/-!
# st_two_private_blocks

Topic: graphs   Node: 3a623711cf42

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Experiments 103147 and 103148.

Let B be a set of natural numbers with no consecutive elements. For each o in {18,77} and i from 0 through 6 suppose some o+(6i+2j+1) belongs to B with j from 0 through 2. For some (a,o) in [(1,18),(0,77)], a lies outside B and some pair in STPairs.pairs translated by o has both entries outside B but each next to B.
-/

open STPairs

theorem st_two_private_blocks (B : Set ℕ) (apart : ∀ b ∈ B, b+1 ∉ B)
    (hit : ∀ o ∈ ({18,77} : Finset ℕ), ∀ i : Fin 7,
      ∃ j : Fin 3, o + (6*i.val + 2*j.val + 1) ∈ B) :
    ∃ t ∈ ([(1,18),(0,77)] : List (ℕ × ℕ)), t.1 ∉ B ∧
      ∃ p ∈ STPairs.pairs, t.2 + p.1 ∉ B ∧ t.2 + p.2 ∉ B ∧
        Touched B (t.2 + p.1) ∧ Touched B (t.2 + p.2) := by
  have absent : ∃ t ∈ ([(1,18),(0,77)] : List (ℕ × ℕ)),
      t.1 ∉ B ∧ t.2 ∈ ({18,77} : Finset ℕ) := by
    by_cases h : 0 ∈ B
    · exact ⟨(1,18),by simp,apart 0 h,by simp⟩
    exact ⟨(0,77),by simp,h,by simp⟩
  obtain ⟨t,ht,ha,ho⟩ := absent
  let C : Set ℕ := {i | t.2+i ∈ B}
  obtain ⟨p,hp,hl,hr⟩ := st_private_pair_obstruction C (hit _ ho)
  have shift (i : ℕ) (hi : Touched C i) : t.2+i ∉ B ∧ Touched B (t.2+i) := by
    obtain ⟨b,hb,edge⟩ := hi
    change t.2+b ∈ B at hb
    refine ⟨?_,t.2+b,hb,by omega⟩
    intro mem
    rcases edge with h | h
    · exact apart _ hb (by rwa [Nat.add_assoc, h])
    exact apart _ mem (by rwa [Nat.add_assoc, h])
  have left := shift _ hl
  have right := shift _ hr
  exact ⟨t,ht,ha,p,hp,left.1,right.1,left.2,right.2⟩
