import AFTD.Prelude
import AFTD.Kb.Tcs.StEvenIncidenceGain
import AFTD.Kb.Tcs.StParitySelection
import AFTD.Kb.Tcs.StSpinBalance

/-!
# st_even_components

Topic: graphs   Node: 564810177068

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

In a finite graph let P be an induced x–y path of length at least two with x distinct from y. Link path vertices when they share an exterior neighbor. Suppose every union of components of this link relation avoiding the two ends has even size. Then there is a strictly longer simple x–y path containing all vertices of P.
-/

open SimpleGraph SimpleGraph.Walk

theorem st_even_components {V : Type*} [Finite V] (G : SimpleGraph V) {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath) (long : 2 ≤ P.length)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (parity : ∀ A : Set V, (∀ a ∈ A, a ∈ P.support) → x ∉ A → y ∉ A →
      (∀ a ∈ A, ∀ t ∉ P.support, G.Adj a t → ∀ b ∈ P.support, G.Adj t b → b ∈ A) →
      Even A.ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  classical
  let S := {v | v ∈ P.support}
  let D := fun u v => G.Adj u v ∧ (u ∈ P.support ↔ v ∉ P.support)
  have sym : ∀ ⦃u v⦄, D u v → D v u := by
    rintro u v ⟨h,e⟩
    exact ⟨h.symm, by tauto⟩
  have cut : ∀ A : Set V, Disjoint A {x,y} →
      (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ S).ncard := by
    intro A hA cl
    refine parity _ (fun _ h => h.2) (fun h => Set.disjoint_left.mp hA h.1 (by simp))
      (fun h => Set.disjoint_left.mp hA h.1 (by simp)) ?_
    rintro a ⟨ha,ha'⟩ t ht at' b hb tb
    have hit : t ∈ A := cl a ha t ⟨at',iff_of_true ha' ht⟩
    exact ⟨cl t hit b ⟨tb,iff_of_false ht (not_not.mpr hb)⟩,hb⟩
  obtain ⟨R,rs,sub,deg⟩ := st_parity_selection D sym {x,y} S cut
  refine st_even_incidence_gain xy P hp hi long R rs (fun {_ _} h => (sub h).1)
    (fun {_ _} h => (sub h).2) ?_ ?_
  · intro u hu ux uy
    exact ZMod.natCast_eq_one_iff_odd.mp ((deg u (by simp [ux,uy])).trans
      (STSpin.bit_true (show u ∈ S from hu)))
  · intro u hu
    have ux : u ≠ x := by rintro rfl; exact hu P.start_mem_support
    have uy : u ≠ y := by rintro rfl; exact hu P.end_mem_support
    exact ZMod.natCast_eq_zero_iff_even.mp ((deg u (by simp [ux,uy])).trans
      (STSpin.bit_false (show u ∉ S from hu)))
