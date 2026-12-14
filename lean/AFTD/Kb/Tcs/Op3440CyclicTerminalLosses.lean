import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation

/-!
# op3440_cyclic_terminal_losses

Topic: graphs   Node: af4f1dea78cc

Provenance: helper lemma. Campaign on OP-3440, arXiv:2612.14683, Conjecture 1. Refine op3440_cycle_length_by_gaps by using both incident sites and charging a free end once.

Let C be a longest simple cycle and Y a set of at least two cycle vertices. Give vertices nonnegative integer weights W and ordered vertex pairs nonnegative integer losses L. For distinct x,y in Y with L(x,y)<W(x), assume there is a simple x to y path meeting C only at its ends of length at least W(x)+1−L(x,y). Then there is a map on vertices restricting to a single cyclic permutation j of Y such that the sum of W+1 on Y is at most the length of C plus the sum of L(x,j(x)) over Y.
-/

open OP3440 OP3440.Fans OP3440.Fans.Strong OP3440.Fans.Strong.Paired Finset SimpleGraph.Walk in
theorem op3440_cyclic_terminal_losses {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (Y : Finset V) (hy : 2 ≤ Y.card) (hc : ∀ x ∈ Y, x ∈ C.support)
    (W : V → ℕ) (L : V → V → ℕ)
    (hear : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → L x y < W x → ∃ Q : G.Walk x y, Q.IsPath ∧
      W x + 1 ≤ Q.length + L x y ∧ ∀ z ∈ Q.support, z ∈ C.support → z = x ∨ z = y) :
    ∃ j : V → V, (∀ x ∈ Y, j x ∈ Y) ∧ Set.InjOn j ↑Y ∧
      (∀ A ⊂ Y, A.Nonempty → ∃ x ∈ A, j x ∉ A) ∧
      (∑ x ∈ Y, (W x+1)) ≤ C.length + ∑ x ∈ Y, L x (j x) := by
  classical
  have he := length_dropLast_add_one hC.not_nil
  have hr : Long C.dropLast := ⟨hC.isPath_dropLast,
    edge_max (adj_penultimate hC.not_nil) he hC.three_le_length hCmax⟩
  have hc' : ∀ x ∈ Y, x ∈ C.dropLast.support := by simpa only [mem_dl hC] using hc
  obtain ⟨j,hj,hn,hinj⟩ := next_map hc' hy
  refine ⟨j,fun x hx => (hj x hx).1,hinj,?_,?_⟩
  · intro A hA hne
    obtain ⟨z,hz⟩ := sdiff_nonempty.mpr hA.2
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hs := switch_count hc' (fun _ => z) j hA.1 hj (fun _ _ => ⟨z,hz,Or.inl hz'⟩)
    obtain ⟨x,hx⟩ := card_pos.mp ((card_pos.mpr (hne.image (fun _ => z))).trans_le hs)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact ⟨x,hx,hx'.resolve_right (fun h => h rfl)⟩
  have h1 : ∀ x ∈ Y, W x+1 ≤ span C.dropLast x (j x) + L x (j x) := by
    intro x hx
    have hy := (hj x hx).1
    by_cases h : L x (j x) < W x
    swap
    · have := (span_pos (hc' _ hx) (hc' _ hy)).1
      omega
    obtain ⟨Q,hQ,hw,hout⟩ := hear _ hx _ hy (hn _ hx) h
    by_cases h2 : 2 ≤ Q.length
    · have hJ : Jump C.dropLast x (j x) (Q.length-2) :=
        ⟨Q,hQ,by omega,by simpa only [mem_dl hC] using hout⟩
      have h3 := span_jump hr (fun a D h => (hCmax a D h).trans_eq he.symm)
        (hc' _ hx) (hc' _ hy) (hn _ hx) hJ
      omega
    have := (span_pos (hc' _ hx) (hc' _ hy)).1
    omega
  have h2 := sum_le_sum h1
  conv_rhs at h2 => rw [sum_add_distrib]
  exact h2.trans (Nat.add_le_add_right ((span_count hc' _ (fun _ h => (hj _ h).2)).trans_eq he) _)
