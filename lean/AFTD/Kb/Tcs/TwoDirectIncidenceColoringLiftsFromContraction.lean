import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring

/-!
# two_direct_incidence_coloring_lifts_from_contraction

Topic: graphs   Node: bec697fa542c

Provenance: helper lemma.

A valid nontrivial coloring of the quotient obtained by merging any set of incidence centers lifts to the original system, counting both direct edges even when they become loops or parallel.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]
open ImmuneOne2092 (live penalty errors imageLabel)
theorem lift2 (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) (p : H) (ps : p ∈ S)
    (a b c d : H) (col : feasible (insert p (C \ S)) (fun i => if i=p then S.biUnion N else N i)
      (imageLabel S p a) (imageLabel S p b) (imageLabel S p c) (imageLabel S p d)) : feasible C N a b c d := by
  classical
  obtain ⟨R,B,red,blue,bound⟩ := col
  let m := imageLabel S p
  let R' := {i | m i ∈ R}
  have unchanged (i : H) (hi : i ∈ insert p (C \ S)) : m i=i ∧ i ∈ C := by
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp [m,imageLabel,ps,sc ps]
    · obtain ⟨ic,is'⟩ := Finset.mem_sdiff.mp h; simp [m,imageLabel,is',ic]
  have prop (i : H) (ic : i ∈ C) : m i ∈ insert p (C \ S) ∧
      N i ⊆ (if m i=p then S.biUnion N else N (m i)) := by
    by_cases h : i ∈ S
    · simp only [m,imageLabel,h,if_true,Finset.mem_insert_self,true_and]
      exact fun l hl => Finset.mem_biUnion.mpr ⟨i,h,hl⟩
    · have ne : i ≠ p := fun eq => h (by simpa only [eq] using ps)
      simp [m,imageLabel,h,ne,ic]
  obtain ⟨r,hr,rr⟩ := red; obtain ⟨z,hd,dr⟩ := blue
  refine ⟨R',B,⟨r,(unchanged r hr).2,?_⟩,⟨z,(unchanged z hd).2,?_⟩,?_⟩
  · change m r ∈ R; rwa [(unchanged r hr).1]
  · change m z ∉ R; rwa [(unchanged z hd).1]
  · intro i ic
    have l := bound (m i) (prop i ic).1
    have e : errors N R' B i ≤ errors (fun j => if j=p then S.biUnion N else N j) R B (m i) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (prop i ic).2)
    have pay (a b : H) : penalty R' a b i ≤ penalty R (m a) (m b) (m i) := by
      unfold penalty
      split_ifs with e h h
      all_goals try decide
      exfalso; apply h
      refine ⟨e.1.imp (congrArg m) (congrArg m),e.2⟩
    exact (Nat.add_le_add (Nat.add_le_add e (pay a b)) (pay c d)).trans l
end CriticalWing2092
end

open scoped Classical in
theorem two_direct_incidence_coloring_lifts_from_contraction
  {H L : Type} [DecidableEq H] [DecidableEq L]
  (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) (p : H) (ps : p ∈ S)
  (a b c d : H)
  (col : ∃ (R : Set H) (B : Set L),
    (∃ i ∈ insert p (C \ S), i ∈ R) ∧ (∃ i ∈ insert p (C \ S), i ∉ R) ∧
    ∀ i ∈ insert p (C \ S),
      ImmuneOne2092.errors (fun j => if j = p then S.biUnion N else N j) R B i +
      ImmuneOne2092.penalty R (ImmuneOne2092.imageLabel S p a) (ImmuneOne2092.imageLabel S p b) i +
      ImmuneOne2092.penalty R (ImmuneOne2092.imageLabel S p c) (ImmuneOne2092.imageLabel S p d) i ≤ 2) :
  ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
    ∀ i ∈ C, ImmuneOne2092.errors N R B i +
      ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  exact CriticalWing2092.lift2 C S N sc p ps a b c d col
