import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsHop
import AFTD.Kb.Tcs.SimpleGraphLeapGroup
import AFTD.Kb.Tcs.SimpleGraphPrism
import AFTD.Kb.Tcs.SimpleGraphLeapGroupWalkSwapOfInvolutiveHop

/-!
# simple_graph_prism_odd_leap_group_eq_top

Topic: graphs   Node: 0a87a99c7ce9

Provenance: helper lemma. step towards op_300_leap_group_prism_and_hypercube

For odd n ≥ 3, the leap group of the prism graph P₁ □ C_n is the full symmetric group on its 2n vertices.
-/

namespace LeapPrism2648

theorem structure_prism (n : ℕ) :
    (simple_graph_prism n).Preconnected ∧
    ∃ t : Equiv.Perm (Fin 2 × Fin n), simple_graph_is_hop (simple_graph_prism n) t ∧
      Function.Involutive t ∧
      ∀ x y, (simple_graph_prism n).Adj x y → (simple_graph_prism n).Adj (t x) (t y) := by
  constructor
  · unfold simple_graph_prism
    rw [SimpleGraph.completeGraph_eq_top]
    exact SimpleGraph.preconnected_top.boxProd SimpleGraph.cycleGraph_preconnected
  let t := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin n))
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro ⟨a,i⟩
    left
    exact ⟨by change a ≠ (Equiv.swap (0 : Fin 2) 1) a; fin_cases a <;> decide, rfl⟩
  · rintro ⟨a,i⟩
    simp [t]
  · rintro ⟨a,i⟩ ⟨b,j⟩
    simp [simple_graph_prism, t]

theorem even_color (n : ℕ) (he : Even n) : Nonempty ((simple_graph_prism n).Coloring Bool) := by
  let c := SimpleGraph.cycleGraph.bicoloring_of_even n he
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if x.1 = 0 then c x.2 else !(c x.2)) ?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simp [simple_graph_prism] at h
  rcases h with ⟨hab,rfl⟩|⟨hij,rfl⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · have hij' := c.valid hij
    fin_cases a <;> simp_all

end LeapPrism2648

/-- For odd n ≥ 3 the leap group of P₁ □ C_n is the full symmetric group on its 2n vertices. -/
theorem simple_graph_prism_odd_leap_group_eq_top (n : ℕ) (h3 : 3 ≤ n) (ho : Odd n) :
    simple_graph_leap_group (simple_graph_prism n) = ⊤ := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨hc,t,ht,hi,ha⟩ := LeapPrism2648.structure_prism (r+3)
  let o : Fin 2 × Fin (r+3) := (0,0)
  let w : (simple_graph_prism (r+3)).Walk o o :=
    (SimpleGraph.cycleGraph.cycle r).boxProdRight (SimpleGraph.completeGraph (Fin 2)) 0
  have hw : ¬ Even w.length := by
    rw [Nat.not_even_iff_odd]
    have eq : w.length = (SimpleGraph.cycleGraph.cycle r).length :=
      SimpleGraph.Walk.length_map ((SimpleGraph.completeGraph (Fin 2)).boxProdRight
        (SimpleGraph.cycleGraph (r+3)) 0).toHom (SimpleGraph.cycleGraph.cycle r)
    rwa [eq, SimpleGraph.cycleGraph.length_cycle]
  have jump := (simple_graph_leap_group_walk_swap_of_involutive_hop _ t ht hi ha w).2 hw
  rw [Equiv.swap_comm] at jump
  let L := simple_graph_leap_group (simple_graph_prism (r+3))
  have all : ∀ x, Equiv.swap o x ∈ L := by
    intro x
    obtain ⟨p⟩ := hc o x
    have hp := simple_graph_leap_group_walk_swap_of_involutive_hop _ t ht hi ha p
    by_cases h : Even p.length
    · exact hp.1 h
    exact SubmonoidClass.swap_mem_trans L jump (hp.2 h)
  apply (Subgroup.eq_top_iff' L).mpr
  intro f
  induction f using Equiv.Perm.swap_induction_on with
  | one => exact L.one_mem
  | swap_mul f a b _ ih =>
    have h := all a
    rw [Equiv.swap_comm] at h
    exact L.mul_mem (SubmonoidClass.swap_mem_trans L h (all b)) ih
