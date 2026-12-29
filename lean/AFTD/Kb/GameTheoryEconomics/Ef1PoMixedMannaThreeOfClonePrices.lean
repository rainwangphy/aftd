import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaTwoOrderings
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_clone_prices

Topic: fair_division   Node: caf9f4907b2a

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. Combine mixed_manna_price_alternative with the comparison test in mixed_manna_owner_order_transfer. The row left unchanged is chosen at the price scale supplied by the square.

Use three additive real rows v on m items with weakly common signs and no allocation giving all three agents nonnegative utility. A square consists of two distinct items g,c with v₂(g)>0 and v₂(c)<0 and four complete allocations indexed by bits a,b. Each allocation gives each item to a maximizing row. Item g goes to 0 if a=1 and 2 otherwise. Item c goes to 1 if b=1 and 2 otherwise. Each other item has a constant recipient. An arrow denotes strict envy persisting after any single deletion on either side. Require an arrow 0→1 in 00, one toward 2 in 01 and one from 2 in 10. In addition, require one of the following. There is 1→0 in 11, or both 1→2 in 11 and 2→0 in 10, or both 2→0 in 11 and 1→2 in 01. A choice k succeeds if replacing the two rows other than k by their itemwise maximum permits a complete allocation that is EF1 and Pareto efficient for the resulting profile and assigns each item to a recipient whose entry for that item was unchanged. EF1 permits deleting at most one item in total from the two bundles in each comparison. Efficiency is among integral assignments. Fix m. Suppose for all such profiles and squares some choice of k succeeds. Then for arbitrary three signed additive real rows on m items a complete Pareto efficient EF1 allocation exists.
-/

namespace MannaDuo
open Finset MannaBoundary MannaSplit MixedManna MannaWindow MannaMesh
variable {m : ℕ}

def quoteAt {R : Type} [Max R] (v : Fin 3 → Fin m → R) (k : Fin 3) (x : Fin m) :=
  if k = 0 then max (v 1 x) (v 2 x)
  else if k = 1 then max (v 0 x) (v 2 x)
  else max (v 0 x) (v 1 x)

def copyAt {R : Type} [Max R] (v : Fin 3 → Fin m → R) (k i : Fin 3) (x : Fin m) :=
  if i = k then v i x else quoteAt v k x

def fits {R : Type} [Max R] (v : Fin 3 → Fin m → R) (k : Fin 3) (B : Assignment m) : Prop :=
  ∀ x, copyAt v k (B x) x = v (B x) x

def works (v : Profile m) (k : Fin 3) : Prop :=
  ∃ B, fits v k B ∧ fair (copyAt v k) B ∧ efficient (copyAt v k) B

def square (v : Profile m) (g c : Fin m) (A : Corners m) : Prop :=
  MannaCycle.same v ∧ (¬ ∃ D, ∀ i, 0 ≤ own v i D) ∧ cell v g c A ∧
    0 < v 2 g ∧ v 2 c < 0 ∧ pattern v A

def rule (m : ℕ) : Prop :=
  ∀ (v : Profile m) (g c : Fin m) (A : Corners m), square v g c A →
    works v (if v 2 g + v 2 c ≤ 0 then 0 else 1)

theorem upper (v : Profile m) (k i : Fin 3) (x : Fin m) :
    v i x ≤ copyAt v k i x := by
  fin_cases k <;> fin_cases i <;>
    simp [copyAt,quoteAt]

theorem get (v : Profile m) {k : Fin 3} (h : works v k) :
    ∃ B, fair v B ∧ efficient v B := by
  obtain ⟨B,z,f,e⟩ := h
  refine ⟨B,mixed_manna_owner_order_transfer _ _ _ ?_ f e⟩
  intro i T
  have eq : (∑ x ∈ allocation_bundle B i, copyAt v k i x) =
      ∑ x ∈ allocation_bundle B i, v i x := by
    apply sum_congr rfl
    intro x hx
    simpa only [(mem_filter.mp hx).2] using z x
  rw [eq]
  have up : (∑ x ∈ T, v i x) ≤ ∑ x ∈ T, copyAt v k i x :=
    sum_le_sum fun x _ => upper v k i x
  exact ⟨fun h => h.trans up,fun h => h.trans_le up⟩

theorem price (v : Profile m) (good : MannaCycle.same v)
    (h : ∀ (u : Profile m) (g c : Fin m) (A : Corners m), square u g c A → ∃ k, works u k) :
    ∃ B, fair v B ∧ efficient v B := by
  rcases mixed_manna_price_alternative m v with ⟨A,f,z⟩|⟨w,e,g,c,A,hw,d,r,s,t⟩
  · exact ⟨A,f,weightsEff _ _ z⟩
  by_contra hn
  apply pull_elusive v w e hw hn
  let u := rescale v w e
  by_cases nn : ∃ D, ∀ i, 0 ≤ own u i D
  · obtain ⟨B,_,f,p⟩ := ef1_po_mixed_manna_nonnegative u nn
    refine ⟨B,?_,p⟩
    intro i j
    by_cases ij : i = j
    · subst j; exact Or.inl le_rfl
    rcases f i j with z|⟨x,hx,z⟩
    · exact Or.inl z
    have ni : x ∉ allocation_bundle B i := fun y =>
      ij ((mem_filter.mp y).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem ni]⟩
  obtain ⟨k,hk⟩ := h u g c A ⟨pull_same v w e hw good,nn,d,r,s,t⟩
  exact get u hk

end MannaDuo

open MannaDuo MixedManna

theorem ef1_po_mixed_manna_three_of_clone_prices (m : ℕ)
    (st : ∀ (u : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaDuo.square u g c A → ∃ k, MannaDuo.works u k)
    (v : Fin 3 → Fin m → ℝ) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  obtain ⟨B,f,p⟩ := MannaDuo.price (MannaUnify.clip v) (MannaUnify.clip_sign v) st
  exact ⟨B,MannaUnify.lower v B f p⟩
