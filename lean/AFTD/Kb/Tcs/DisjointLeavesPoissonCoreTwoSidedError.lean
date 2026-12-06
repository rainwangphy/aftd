import AFTD.Prelude
import AFTD.Kb.Tcs.SingleLeafPoissonCoreUpperBound
import AFTD.Kb.Tcs.DisjointLeavesPoissonCoreLowerBound
import AFTD.Kb.Tcs.LeafSequentialCoreMarking
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.LeafError
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.LeafErrorMono
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.LeafResidualSupportSubset
import AFTD.Kb.Tcs.LeafMarkingMono
import AFTD.Kb.Tcs.LeafMarkingSubConst
import AFTD.Kb.Tcs.LeafResidualUnionDisjoint
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# disjoint_leaves_poisson_core_two_sided_error

Topic: combinatorics   Node: 998800f512a5

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For all pairwise-disjoint positive-uniform leaves and arbitrary core rows of size at most s, the absolute error in replacing the leaves by independent Poisson marks is at most three halves of the sum of squared visible leaf fractions.
-/

open Finset
namespace TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem many_upper (s : ℕ) (hs : 0 < s) (F L : Finset (Finset V))
    (hF : ∀ E∈F,E.card ≤ s) (hL : ∀ E∈L,E.card=s) (dis : (L : Set (Finset V)).PairwiseDisjoint id) :
    uniform_minimal_transversal_weight s (F∪L) ≤ poisson_leaf_core_objective s F (L.biUnion id)+3*leaf_error s F L := by
  classical
  induction L using Finset.induction_on generalizing F with
  | empty => simp [poisson_leaf_core_objective,marking,value,residual,visible,leaf_error]
  | @insert B L hb ih =>
    have sizeB := hL B (mem_insert_self ..)
    have sizeL : ∀ R∈L,R.card=s := fun R h => hL R (mem_insert_of_mem h)
    have dj : (L : Set (Finset V)).PairwiseDisjoint id := dis.subset (by rw [coe_insert]; exact Set.subset_insert ..)
    have bl : ∀ R∈L,Disjoint B R := fun R hr => dis (by simp) (by simp [hr]) (fun e => hb (e ▸ hr))
    have bc : Disjoint B (L.biUnion id) := by rw [Finset.disjoint_biUnion_right]; exact bl
    have size : ∀ R∈F∪L,R.card ≤ s := by intro R hr; rcases mem_union.mp hr with h|h; exact hF _ h; exact (sizeL _ h).le
    have vi : visible (F∪L) B=visible F B := by
      simp only [visible,union_biUnion,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp bc,union_empty]
    have z := poisson_upper s hs (F∪L) B sizeB size
    unfold poisson_leaf_core_objective at z; rw [vi] at z
    let c := 3*leaf_error s F L
    let g (Q : Finset V) := poisson_leaf_core_objective s (residual F B Q) (L.biUnion id)
    have le_ (Q : Finset V) (q : Q⊆visible F B) : value s (F∪L) B Q ≤ g Q - (-c) := by
      have one := ih (residual F B Q) (leaf_residual_card_le s F B Q hF) sizeL dj
      have er := leaf_error_mono s _ F L (leaf_residual_support_subset F B Q)
      have r := leaf_residual_union_disjoint F L B Q (q.trans inter_subset_left) (fun R h => (bl R h).symm)
      dsimp only [value,c,g]; rw [r]; linarith
    have nested := leaf_marking_mono s (visible F B) _ _ le_
    rw [leaf_marking_sub_const] at nested
    have seq := leaf_sequential_core_marking s F B (L.biUnion id) bc
    change marking s (visible F (B∪L.biUnion id)) (value s F (B∪L.biUnion id))=marking s (visible F B) g at seq
    rw [←seq] at nested
    have uni : insert B (F∪L)=F∪insert B L := by ext E; simp
    rw [uni] at z
    simp only [poisson_leaf_core_objective,biUnion_insert,id_eq,leaf_error,sum_insert hb]
    dsimp only [visible] at z
    dsimp only [c,leaf_error] at nested
    dsimp only [visible] at *
    linarith
theorem two_sided (s : ℕ) (hs : 0 < s) (F L : Finset (Finset V))
    (hF : ∀ E∈F,E.card ≤ s) (hL : ∀ E∈L,E.card=s) (dis : (L : Set (Finset V)).PairwiseDisjoint id) :
    |uniform_minimal_transversal_weight s (F∪L)-poisson_leaf_core_objective s F (L.biUnion id)| ≤ 3*leaf_error s F L := by
  have lo := disjoint_leaves_poisson_core_lower_bound s hs F L hF hL dis
  change poisson_leaf_core_objective s F (L.biUnion id)-leaf_error s F L ≤ _ at lo
  have up := many_upper s hs F L hF hL dis
  have pos : 0≤leaf_error s F L := sum_nonneg (fun _ _ => by positivity)
  rw [abs_le]; constructor <;> linarith
end TransversalLeaf

open TransversalLeaf Finset in
open scoped Classical in
theorem disjoint_leaves_poisson_core_two_sided_error {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F L : Finset (Finset V))
    (hF : ∀ E∈F,E.card ≤ s) (hL : ∀ E∈L,E.card=s) (dis : (L : Set (Finset V)).PairwiseDisjoint id) :
    |uniform_minimal_transversal_weight s (F∪L)-poisson_leaf_core_objective s F (L.biUnion id)| ≤ 3*leaf_error s F L := by
  exact TransversalLeaf.two_sided s hs F L hF hL dis
