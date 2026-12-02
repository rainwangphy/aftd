import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDirectTerminalIncidenceColoring
import AFTD.Kb.Tcs.TwoDirectIncidenceColoringLiftsFromContraction
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_global_incidence_coloring_from_repeated_incidence_budget

Topic: graphs   Node: b45c4ffa8721

Provenance: helper lemma. OP-2092, arXiv:2611.26556, Section 5, Question 1. This is a partial result in the incidence reduction.

For a finite set of centers and two specified direct edges, a nontrivial coloring with at most two mismatches per center exists whenever the repeated leaf-incidence count plus twice the number of nonloop direct edges is strictly less than 5(h−1), where h is the number of centers. Both endpoints of each edge must belong to the system. Parallel edges are counted separately.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]
open ImmuneOne2092 (live penalty errors imageLabel)
def budget2 (C : Finset H) (N : H → Finset L) (a b c d : H) :=
  (∑ i ∈ C,(N i).card)+live C a b+live C c d < (C.biUnion N).card+5*(C.card-1)
theorem sparse_cut (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C)
    (cc : c ∈ C) (dc : d ∈ C) (under : budget2 C N a b c d) : feasible C N a b c d := by
  classical
  suffices go : ∀ k, ∀ C : Finset H, C.card=k → ∀ (N : H → Finset L) (a b c d : H),
      a ∈ C → b ∈ C → c ∈ C → d ∈ C → budget2 C N a b c d → feasible C N a b c d from
    go _ C rfl N a b c d ac bc cc dc under
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C ck N a b c d ac bc cc dc under
    by_cases ab : a=b
    · subst b
      have u : ImmuneOne2092.budget C N c d := by simpa [budget2,ImmuneOne2092.budget,live] using under
      obtain ⟨R,T,red,blue,ok⟩ := ImmuneOne2092.single_cut C N c d cc dc u
      exact ⟨R,T,red,blue,fun i ic => by simpa [penalty] using ok i ic⟩
    by_cases cd : c=d
    · subst d
      have u : ImmuneOne2092.budget C N a b := by simpa [budget2,ImmuneOne2092.budget,live] using under
      obtain ⟨R,T,red,blue,ok⟩ := ImmuneOne2092.single_cut C N a b ac bc u
      exact ⟨R,T,red,blue,fun i ic => by simpa [penalty] using ok i ic⟩
    by_cases each : ∀ S ⊆ C, 2 ≤ S.card → budget2 S N a b c d
    · apply terminal_cut C N a b c d ac bc cc dc ab cd
      intro S sc sm
      have h := each S sc sm
      by_cases x : a ∈ S ∧ b ∈ S <;> by_cases y : c ∈ S ∧ d ∈ S <;>
        simpa [budget2,live,ab,cd,x,y] using h
    · push Not at each
      obtain ⟨S,sc,sm,dense⟩ := each
      obtain ⟨p,ps⟩ := Finset.card_pos.mp (by omega : 0<S.card)
      let C' := insert p (C \ S)
      let N' := fun i => if i=p then S.biUnion N else N i
      have nots : p ∉ C \ S := fun h => (Finset.mem_sdiff.mp h).2 ps
      have card : C'.card = (C \ S).card+1 := Finset.card_insert_of_notMem nots
      have split := Finset.card_sdiff_add_card_eq_card sc
      have less : C'.card < k := by omega
      have sums : (∑ i ∈ C \ S,(N i).card)+(∑ i ∈ S,(N i).card)=∑ i ∈ C,(N i).card :=
        Finset.sum_sdiff sc
      have lower : (∑ i ∈ C',(N' i).card) = (S.biUnion N).card+∑ i ∈ C \ S,(N i).card := by
        dsimp only [C']; rw [Finset.sum_insert nots]
        congr 1
        · simp [N']
        · apply Finset.sum_congr rfl; intro i hi
          have ne : i ≠ p := fun eq => (Finset.mem_sdiff.mp hi).2 (by simpa only [eq] using ps)
          simp [N',ne]
      have union : C'.biUnion N' = C.biUnion N := by
        ext l; constructor
        · intro hl; obtain ⟨i,ic,li⟩ := Finset.mem_biUnion.mp hl
          by_cases ip : i=p
          · have v : l ∈ S.biUnion N := by simpa [N',ip] using li
            obtain ⟨j,js,lj⟩ := Finset.mem_biUnion.mp v; exact Finset.mem_biUnion.mpr ⟨j,sc js,lj⟩
          · obtain ⟨ic,_⟩ := Finset.mem_sdiff.mp ((Finset.mem_insert.mp ic).resolve_left ip)
            exact Finset.mem_biUnion.mpr ⟨i,ic,by simpa [N',ip] using li⟩
        · intro hl; obtain ⟨i,ic,li⟩ := Finset.mem_biUnion.mp hl
          by_cases is' : i ∈ S
          · refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_insert_self _ _,?_⟩
            simpa [N'] using (Finset.mem_biUnion.mpr ⟨i,is',li⟩ : l ∈ S.biUnion N)
          · have ip : i ≠ p := fun eq => is' (by simpa only [eq] using ps)
            exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ic,is'⟩),by simpa [N',ip] using li⟩
      let m := imageLabel S p
      have keep (i : H) (ic : i ∈ C) : m i ∈ C' := by
        by_cases ins : i ∈ S <;> simp [m,imageLabel,ins,C',ic]
      have conservation (a b : H) (ac : a ∈ C) (bc : b ∈ C) (ab : a ≠ b) : live C' (m a) (m b) + live S a b = 2 := by
        by_cases aa : a ∈ S <;> by_cases bb : b ∈ S
        · simp [m,imageLabel,live,aa,bb,ab]
        · have pb : p ≠ b := fun h => bb (by simpa only [h] using ps)
          have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using pb
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
        · have ap : a ≠ p := fun h => aa (by simpa only [h] using ps)
          have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using ap
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
        · have ne : m a ≠ m b := by simpa [m,imageLabel,aa,bb] using ab
          simp [live,ne,keep a ac,keep b bc,aa,bb,ab]
      have u : budget2 C' N' (m a) (m b) (m c) (m d) := by
        unfold budget2 at *
        rw [lower,union]
        have whole1 : live C a b=2 := by simp [live,ab,ac,bc]
        have whole2 : live C c d=2 := by simp [live,cd,cc,dc]
        have x := conservation a b ac bc ab
        have y := conservation c d cc dc cd
        have k1 : 1 ≤ S.card := by omega
        have k2 : 1 ≤ C.card := Finset.card_pos.mpr ⟨a,ac⟩
        omega
      exact lift2 C S N sc p ps a b c d
        (ih _ less C' rfl N' (m a) (m b) (m c) (m d) (keep a ac) (keep b bc) (keep c cc) (keep d dc) u)
end CriticalWing2092
end

open scoped Classical in
theorem two_direct_global_incidence_coloring_from_repeated_incidence_budget {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L)
    (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C)
    (under : (∑ i ∈ C,(N i).card)+ImmuneOne2092.live C a b+ImmuneOne2092.live C c d <
      (C.biUnion N).card+5*(C.card-1)) :
    ∃ (R : Set H) (T : Set L), (∃ i ∈ C,i ∈ R) ∧ (∃ i ∈ C,i ∉ R) ∧ ∀ i ∈ C,
      ImmuneOne2092.errors N R T i+ImmuneOne2092.penalty R a b i+ImmuneOne2092.penalty R c d i ≤ 2 := by
  exact CriticalWing2092.sparse_cut C N a b c d ac bc cc dc under
