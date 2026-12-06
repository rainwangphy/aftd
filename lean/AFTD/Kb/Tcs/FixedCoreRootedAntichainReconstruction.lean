import AFTD.Prelude
import AFTD.Kb.Tcs.HierarchyFaithfulVertexPermutation
import AFTD.Kb.Tcs.FixedCoreAntichainAlgebraReconstruction
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreSpanningAlgebraReconstruction
import AFTD.Kb.Tcs.FixedTreeAntichainOrbitSeparation
import AFTD.Kb.Tcs.RootedTreeAntichainProbeSeparation

/-!
# fixed_core_rooted_antichain_reconstruction

Topic: graphs   Node: c9fc8d5ad02c

Provenance: helper lemma. Antichain separating invariants for the fixed-core question in arXiv:2612.02091v1; compare https://doi.org/10.1093/qmathj/50.1.93.

Represent a fixed core by an indexed rooted tree whose atoms enumerate each core vertex once, whose parent-child edges give exactly its adjacency, and whose unordered shape is preserved by every core automorphism. If each antichain monomial orbit sum belongs to the observed spanning algebra, the original complete length law identifies the placement up to one core automorphism and a leaf-label permutation.
-/

open Finset SimpleGraph MvPolynomial
open scoped Classical

def hierarchyReadColor {V : Type*} (c : V → ℚ) : (h : ℕ) → labelledHierarchy V h → markedHierarchy h
  | 0,x => c x
  | h+1,s => (c s.1,s.2.map (hierarchyReadColor c h))

theorem hierarchy_read_unordered {V : Type*} (c : V → ℚ) (h : ℕ) (s : hierarchySites V h) :
    hierarchyReadColor c h (hierarchyUnordered h s)=hierarchyColor c h s := by
  induction h with
  | zero => rfl
  | succ h ih => simp [hierarchyReadColor,hierarchyUnordered,hierarchyColor,List.map_map,Function.comp_def,ih] <;> rfl

theorem hierarchy_read_map {V W : Type*} (c : W → ℚ) (f : V → W) (h : ℕ) (s : labelledHierarchy V h) :
    hierarchyReadColor c h (hierarchyMap f h s)=hierarchyReadColor (c ∘ f) h s := by
  induction h with
  | zero => rfl
  | succ h ih => simp [hierarchyReadColor,hierarchyMap,Multiset.map_map,Function.comp_def,ih] <;> rfl

open Finset SimpleGraph in
theorem fixed_core_rooted_antichain_reconstruction {v m q : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q)
    (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x) (D h : ℕ) (s : hierarchySites (Fin v) h)
    (hall : hierarchyAtoms h (hierarchyUnordered h s) = Finset.univ.val)
    (hedges : ∀ x y, G.Adj x y ↔ (x,y) ∈ hierarchyEdges h (hierarchyUnordered h s) ∨
      (y,x) ∈ hierarchyEdges h (hierarchyUnordered h s))
    (hs : ∀ u : corePermutationGroup G, hierarchyMap u.val h (hierarchyUnordered h s)=hierarchyUnordered h s)
    (hgen : ∀ p ∈ hierarchyAntichainMonomials h s,
      (∑ u : corePermutationGroup G, rename (u.val : Fin v → Fin v) p) ∈ coreSpanningAlgebra G t D)
    (a b : Fin m → Fin v) (ha : ∀ i, ∃ j, a j=t i)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ (e : G ≃g G) (p : Equiv.Perm (Fin m)), ∀ i, b (p i)=e (a i) := by
  apply fixed_core_antichain_algebra_reconstruction G ht t hq hd D h s _ _ hgen a b ha hlaw
  · intro u c
    rw [←hierarchy_read_unordered,←hierarchy_read_unordered]
    exact (hierarchy_read_map c u.val h _).symm.trans (congrArg (hierarchyReadColor c h) (hs u))
  · intro c d hh
    obtain ⟨e,hs',he⟩ := hierarchy_faithful_vertex_permutation c d h s hall hh
    suffices hem : e ∈ corePermutationGroup G from ⟨⟨e,hem⟩,he⟩
    let E := hierarchyEdges h (hierarchyUnordered h s)
    have hm : E.map (Prod.map e e)=E := (hierarchy_edges_map e h _).symm.trans (congrArg (hierarchyEdges h) hs')
    have edge (x y : Fin v) : (e x,e y) ∈ E ↔ (x,y) ∈ E := by
      constructor
      · intro hx
        obtain ⟨⟨i,j⟩,hij,hxy⟩ := Multiset.mem_map.mp (hm.symm ▸ hx)
        have hi := e.injective (congrArg Prod.fst hxy)
        have hj := e.injective (congrArg Prod.snd hxy)
        simpa [←hi,←hj] using hij
      · intro hx
        exact hm ▸ Multiset.mem_map_of_mem (Prod.map e e) hx
    intro x y
    rw [hedges,hedges,edge,edge]
