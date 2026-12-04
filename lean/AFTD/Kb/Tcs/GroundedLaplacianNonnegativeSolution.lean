import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec

/-!
# grounded_laplacian_nonnegative_solution

Topic: graphs   Node: dcd39285869d

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

A rational function on a finite connected graph is nonnegative if it is nonnegative at the grounded vertex and its Laplacian is nonnegative everywhere else.
-/

open Finset

theorem grounded_laplacian_nonnegative_solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (r : V) (f : V → ℚ)
    (hr : 0 ≤ f r) (hL : ∀ x, x≠r → 0 ≤ (G.degree x:ℚ)*f x-∑ y∈G.neighborFinset x, f y) :
    ∀ x, 0 ≤ f x := by
  classical
  letI : Nonempty V := ⟨r⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image (univ : Finset V) f univ_nonempty
  intro x
  by_contra! hx
  have hneg : f v < 0 := (hv x (mem_univ _)).trans_lt hx
  let S : Set V := {w | f w=f v}
  have hvS : v∈S := rfl
  have hrS : r∉S := by change f r≠f v; linarith only [hneg,hr]
  obtain ⟨w⟩ := hc v r
  obtain ⟨e,_,hu,ht⟩ := w.exists_boundary_dart S hvS hrS
  change f e.fst=f v at hu
  change f e.snd≠f v at ht
  have heq : e.fst≠r := fun he => hrS (he ▸ hu)
  have hstrict : (∑ _y∈G.neighborFinset e.fst, f e.fst) < ∑ y∈G.neighborFinset e.fst, f y := by
    apply Finset.sum_lt_sum
    · intro y _; rw [hu]; exact hv y (mem_univ y)
    · refine ⟨e.snd,(G.mem_neighborFinset e.fst e.snd).mpr e.adj,?_⟩
      rw [hu]; exact lt_of_le_of_ne (hv _ (mem_univ _)) ht.symm
  simp only [Finset.sum_const,SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul] at hstrict
  linarith only [hstrict,hL e.fst heq]
