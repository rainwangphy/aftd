import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.TreePartitionBoundaryProjection
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# tree_partition_boundary_pins_degree

Topic: graphs   Node: b4d2f63829af

Provenance: original. Related work: OP-3798, proposed here for the pinned turn problem. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on exact vertex degrees and arXiv:2304.05299 Theorem 5.17 on the deleted-vertex tree count.

In any simple graph on n at least two vertices with 2n−2 edges, prescribe arbitrary membership bits on a set K of edges for the first tree of an ordered partition into two spanning trees. Let r be an even-sum binary vertex vector and choose a finite set s of more than |K| indices from any type indexing even-sum binary vertex vectors a_j. For every subset t of s count such partitions satisfying the bits and with first odd-degree vector r plus the binary sum of a_j for j in t. The sum of these counts over all subsets t is even.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3800
namespace Q3798Projection
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma cube {J E : Type} [DecidableEq J] [DecidableEq E]
    (s : Finset J) (w : J → E → F) (b : E → F) (K : Finset E) (h : K.card<s.card) :
    ∑ t ∈ s.powerset, ∏ e∈K, (b e+∑ j∈t,w j e) = 0 := by
  induction s using Finset.induction_on generalizing K b with
  | empty => simp at h
  | @insert i s ni ih =>
    rw [card_insert_of_notMem ni] at h
    rw [sum_powerset_insert ni,←sum_add_distrib]
    have u (t : Finset J) (ht : t∈s.powerset) :
        (∏ e∈K, (b e+∑ j∈t,w j e)) + (∏ e∈K, (b e+∑ j∈insert i t,w j e)) =
        ∑ A∈K.powerset.erase K,
          (∏ e∈A,(b e+∑ j∈t,w j e)) * ∏ e∈K\A,w i e := by
      have ti : i∉t := fun g => ni (mem_powerset.mp ht g)
      have k (e) : b e+(∑ j∈insert i t,w j e) = (b e+∑ j∈t,w j e) + w i e := by
        rw [sum_insert ti,add_comm (w i e),add_assoc]
      simp_rw [k]
      rw [prod_add (fun e => b e+∑ j∈t,w j e) (w i) K,
        ←add_sum_erase _ _ (show K∈K.powerset by simp)]
      simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one,←add_assoc,dbl,zero_add]
    rw [sum_congr rfl u,sum_comm]
    refine sum_eq_zero fun A hA => ?_
    obtain ⟨ne,ha⟩ := mem_erase.mp hA
    have d := card_lt_card (show A ⊂ K from
      ⟨mem_powerset.mp ha, fun g => ne (Subset.antisymm (mem_powerset.mp ha) g)⟩)
    rw [←sum_mul,ih _ _ (by omega),zero_mul]

end
end Q3798Projection

open Q3798Graph Q3798Fourier Q3798Projection in
open scoped Classical in
theorem tree_partition_boundary_pins_degree {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 2≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (r : I → F) (hr : (∑ i,r i)=0) (a : J → I → F) (ha : ∀ j,(∑ i,a j i)=0)
    (K : Finset G.edgeSet) (b : G.edgeSet → F) (s : Finset J) (lt : K.card<s.card) :
    Even (∑ t∈s.powerset, ((parts G SimpleGraph.IsTree).filter fun X =>
      bd G (enc X)=r+∑ j∈t,a j ∧ ∀ e∈K,enc X e=b e).card) := by
  classical
  obtain ⟨p,hp,proj⟩ := tree_partition_boundary_projection G n size
  let f := fun X : Finset G.edgeSet => ∏ e∈K, (1+b e+enc X e)
  have test (X) : f X=(if ∀ e∈K,enc X e=b e then (1:F) else 0) := by
    have g (x y : F) : 1+x+y=(if y=x then 1 else 0) := by decide +revert
    unfold f
    simp_rw [g]
    split
    · next h => exact prod_eq_one fun e he => if_pos (h e he)
    next h =>
      push Not at h
      obtain ⟨e,he,k⟩ := h
      exact prod_eq_zero he (if_neg k)
  have z (t : Finset J) : (∑ i, (r+∑ j∈t,a j) i)=0 := by
    simp only [Pi.add_apply,Finset.sum_apply,sum_add_distrib,hr,zero_add]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => ha j
  have eq (t : Finset J) :
      (((parts G SimpleGraph.IsTree).filter fun X => bd G (enc X)=r+∑ j∈t,a j ∧
        ∀ e∈K,enc X e=b e).card : F) =
      ∑ T ∈ parts G SimpleGraph.IsTree, f (p T (r+∑ j∈t,a j)) := by
    rw [←proj _ (z t) f,←sum_boole]
    refine sum_congr rfl fun X _ => ?_
    rw [test]
    simp only [ite_and]
  rw [←ZMod.natCast_eq_zero_iff_even,Nat.cast_sum]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_eq_zero fun T ht => ?_
  let w := fun j => enc (p T (a j))
  have add (t : Finset J) :
      enc (p T (r+∑ j∈t,a j))=enc (p T r)+∑ j∈t,w j := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [sum_insert hj,add_comm (a j),←add_assoc,(hp T ht _ (z t)).2.2 _ (ha j),
        ih,add_assoc,sum_insert hj,add_comm (w j)]
  have e (t) : f (p T (r+∑ j∈t,a j)) =
      ∏ i∈K, ((1+b i+enc (p T r) i)+∑ j∈t,w j i) := by
    simp only [f,add,Pi.add_apply,Finset.sum_apply,add_assoc]
  simp_rw [e]
  exact cube s w (fun i => 1+b i+enc (p T r) i) K lt
