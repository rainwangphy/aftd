import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_prescribed_agent_minimax

Topic: fair_division   Node: 7b37e7c8f7cd

Provenance: original. Related work: OP-13, arXiv:1807.10684. IN-3298. Strengthens the protected pair conclusion of mixed_manna_ef1_pair_at_every_floor at this special threshold. Compare the common price guarantee in mixed_manna_three_one_exceptional_pair, which chooses the source.

For every additive real profile of three agents on finitely many indivisible items, including disputed signs, and any prescribed agent i, there is a complete Pareto efficient assignment A and an agent j distinct from i such that every ordered EF1 failure is from i toward j. In addition i gets at least the minimum over all three-way partitions of the value to i of its most valuable part. Equivalently there exists a partition D with every part worth at most i's own utility at A. This utility is at least one third of i's total value.
-/

namespace MannaGuarantee
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ}

theorem minimum (v : Profile m) (i : Fin 3) :
    ∃ t : ℝ, covers v i t ∧ ∃ D, ∀ j, value v D i j ≤ t := by
  classical
  let S (p : Assignment m × Fin 3) := ∀ j, value v p.1 i j ≤ value v p.1 i p.2
  have best (A : Assignment m) : ∃ j, S (A,j) := by
    obtain ⟨j,_,u⟩ := chooseMax (fun _ : Fin 3 => True) (value v A i) ⟨0,trivial⟩
    exact ⟨j,fun k => u k trivial⟩
  obtain ⟨j,h⟩ := best (fun _ => 0)
  obtain ⟨⟨D,r⟩,d,k⟩ := chooseMax S (fun p => -value v p.1 i p.2) ⟨_,h⟩
  refine ⟨value v D i r,?_,D,d⟩
  intro A
  obtain ⟨s,u⟩ := best A
  exact ⟨s,neg_le_neg_iff.mp (k (A,s) u)⟩

theorem protect (v : Profile m) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ B, efficient v B ∧ (∃ D, ∀ l, value v D i l ≤ own v i B) ∧
      ∀ x y, fails v B x y → x = i := by
  let u := MannaUnify.clip v
  obtain ⟨t,h,D,d⟩ := minimum u i
  obtain ⟨⟨B,b⟩,g⟩ := mixed_manna_minimax_frontier m u (MannaUnify.clip_sign v) i j k ij jk ki t h
  have p := b.2.1
  have e := MannaUnify.clip_eq v B p
  refine ⟨B,?_,⟨D,?_⟩,fun x y f => g _ b _ _ (MannaUnify.clip_fail v B p x y f)⟩
  · rintro ⟨A,w,l,r⟩
    exact p ⟨A,fun x => (e x).trans_le ((w x).trans (MannaUnify.clip_le v A x)),l,
      (e l).trans_lt (r.trans_le (MannaUnify.clip_le v A l))⟩
  intro l
  have c : value v D i l ≤ value u D i l :=
    sum_le_sum fun x _ => MannaUnify.clip_point_le v i x
  exact c.trans ((d l).trans (b.1.1.trans_eq (e i)))

end MannaGuarantee

open MannaGuarantee MannaBoundary MannaSplit MixedManna

theorem mixed_manna_prescribed_agent_minimax (m : ℕ) (v : Fin 3 → Fin m → ℝ) (i : Fin 3) :
    ∃ (A : Fin m → Fin 3) (j : Fin 3), i ≠ j ∧ MixedManna.efficient v A ∧
      (∃ D, ∀ l, MixedManna.value v D i l ≤ MixedManna.value v A i i) ∧
      (∑ t, v i t) ≤ 3 * MixedManna.value v A i i ∧
      ∀ x y, MannaSplit.fails v A x y → x = i ∧ y = j := by
  obtain ⟨j,k,ij,jk,ki⟩ := (show ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i by decide) i
  obtain ⟨A,p,⟨D,d⟩,s⟩ := MannaGuarantee.protect v i j k ij jk ki
  have q : (∑ t, v i t) ≤ 3 * own v i A := by
    linarith only [MannaGuarantee.total v i j k ij jk ki D,d i,d j,d k]
  by_cases a : fails v A i j
  · refine ⟨A,j,ij,p,⟨D,d⟩,q,?_⟩
    intro x y f
    have ex := s x y f
    subst x
    refine ⟨rfl,?_⟩
    rcases MannaGuards.cover i j k y ij jk ki with hy|hy|hy <;> subst y
    · exact (lt_irrefl _ f.1).elim
    · rfl
    exfalso
    linarith only [MannaGuarantee.total v i j k ij jk ki A,q,a.1,f.1]
  refine ⟨A,k,ki.symm,p,⟨D,d⟩,q,?_⟩
  intro x y f
  have ex := s x y f
  subst x
  refine ⟨rfl,?_⟩
  rcases MannaGuards.cover i j k y ij jk ki with hy|hy|hy <;> subst y
  · exact (lt_irrefl _ f.1).elim
  · exact (a f).elim
  rfl
