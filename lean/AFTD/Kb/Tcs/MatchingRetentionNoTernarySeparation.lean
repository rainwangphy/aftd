import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_no_ternary_separation

Topic: combinatorics   Node: b7fc0631d91b

Provenance: helper lemma. OP-4566, arXiv:1801.05471 Conjecture 3, obstruction to the auxiliary constant binary translation packing strategy. Experiments 86539 and 86543.

There is a rank-two hypergraph on seven vertices with no empty edge such that every three-colouring makes the intersection of some two rank-two subsets monochromatic. In particular, assigning the three nonzero binary two-vectors to vertices cannot ensure that every such intersection spans the plane.
-/

namespace TopColors
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
private def exampleEdges : Finset (Finset (Fin 7)) :=
  {{5, 6}, {0, 4}, {1, 2, 5}, {0, 2, 3}, {0, 1, 3}, {4, 6}, {1, 6}, {3, 4}, {1, 3, 5}}

private lemma general {V : Type} [DecidableEq V] {H G : Finset (Finset V)} (hs : H ⊆ G)
    (hno : ∀ a ∈ G, ∀ b ∈ G, ∀ d ∈ G, ¬ (Disjoint a b ∧ Disjoint a d ∧ Disjoint b d)) :
    hypergraph_matching_number H ≤ 2 := by
  refine Finset.sup_le fun M hM => ?_
  obtain ⟨hsub, hd⟩ := Finset.mem_filter.mp hM
  have h := (Finset.mem_powerset.mp hsub).trans hs
  by_contra! hbig
  obtain ⟨a, b, d, ha, hb, hd', hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hbig
  exact hno a (h ha) b (h hb) d (h hd') ⟨hd a ha b hb hab, hd a ha d hd' had, hd b hb d hd' hbd⟩

private lemma bound {H : Finset (Finset (Fin 7))} (hs : H ⊆ exampleEdges) :
    hypergraph_matching_number H ≤ 2 := general hs (by decide +kernel)

private lemma lower {V : Type} [DecidableEq V] {H : Finset (Finset V)} (a b : Finset V)
    (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b) (hd : Disjoint a b) :
    2 ≤ hypergraph_matching_number H := by
  have hcard : ({a, b} : Finset (Finset V)).card = 2 := by simp [hne]
  rw [← hcard]
  have hsub : ({a,b} : Finset (Finset V)) ⊆ H := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  exact Finset.le_sup (f := Finset.card) (b := {a,b}) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := hd.symm
    grind⟩)

private lemma tops (x a b : Finset (Fin 7))
    (ha : a ∈ exampleEdges ∧ a ⊆ x) (hb : b ∈ exampleEdges ∧ b ⊆ x)
    (hne : a ≠ b) (hd : Disjoint a b) :
    hypergraph_matching_number (exampleEdges.filter fun e => e ⊆ x) = 2 :=
  le_antisymm (bound (Finset.filter_subset _ _))
    (lower a b (Finset.mem_filter.mpr ha) (Finset.mem_filter.mpr hb) hne hd)

private lemma forced : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
    (x4 = x5) ∨
    (x0 = x6) ∨
    (x4 = x6) ∨
    (x0 = x2 ∧ x0 = x5) ∨
    (x0 = x3 ∧ x0 = x5) ∨
    (x2 = x5 ∧ x2 = x6) ∨
    (x2 = x3 ∧ x2 = x5) ∨
    (x3 = x6) ∨
    (x0 = x1 ∧ x0 = x5) ∨
    (x1 = x5 ∧ x1 = x6) ∨
    (x1 = x3 ∧ x1 = x5) ∨
    (x0 = x2 ∧ x0 = x4) ∨
    (x0 = x1 ∧ x0 = x2) ∨
    (x1 = x4) ∨
    (x0 = x3 ∧ x0 = x4) ∨
    (x0 = x1 ∧ x0 = x3) ∨
    (x1 = x2 ∧ x1 = x6) ∨
    (x2 = x3 ∧ x2 = x4) ∨
    (x1 = x2 ∧ x1 = x3) := by decide +kernel

end TopColors

open TopColors in
theorem matching_retention_no_ternary_separation :
    ∃ H : Finset (Finset (Fin 7)), (∀ e ∈ H, e.Nonempty) ∧
      hypergraph_matching_number H = 2 ∧
      ∀ c : Fin 7 → Fin 3, ∃ X Y : Finset (Fin 7),
        hypergraph_matching_number (H.filter fun e => e ⊆ X) = 2 ∧
        hypergraph_matching_number (H.filter fun e => e ⊆ Y) = 2 ∧
        ∀ i ∈ X ∩ Y, ∀ j ∈ X ∩ Y, c i = c j := by
  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 900000 in
  exact (by
    refine ⟨exampleEdges, by decide +kernel, le_antisymm (bound (by rfl))
      (lower {5, 6} {0, 4} (by decide) (by decide) (by decide) (by decide)), ?_⟩
    intro c
    have h55 := tops {0, 1, 2, 4, 5} {0, 4} {1, 2, 5} (by decide) (by decide) (by decide) (by decide)
    have h59 := tops {0, 1, 3, 4, 5} {0, 4} {1, 3, 5} (by decide) (by decide) (by decide) (by decide)
    have h62 := tops {1, 2, 3, 4, 5} {1, 2, 5} {3, 4} (by decide) (by decide) (by decide) (by decide)
    have h79 := tops {0, 1, 2, 3, 6} {0, 2, 3} {1, 6} (by decide) (by decide) (by decide) (by decide)
    have h83 := tops {0, 1, 4, 6} {0, 4} {1, 6} (by decide) (by decide) (by decide) (by decide)
    have h93 := tops {0, 2, 3, 4, 6} {0, 2, 3} {4, 6} (by decide) (by decide) (by decide) (by decide)
    have h107 := tops {0, 1, 3, 5, 6} {5, 6} {0, 1, 3} (by decide) (by decide) (by decide) (by decide)
    have h109 := tops {0, 2, 3, 5, 6} {5, 6} {0, 2, 3} (by decide) (by decide) (by decide) (by decide)
    have h118 := tops {1, 2, 4, 5, 6} {1, 2, 5} {4, 6} (by decide) (by decide) (by decide) (by decide)
    have h120 := tops {3, 4, 5, 6} {5, 6} {3, 4} (by decide) (by decide) (by decide) (by decide)
    rcases forced (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · refine ⟨{3, 4, 5, 6}, {0, 1, 2, 4, 5}, h120, h55, ?_⟩
      rw [show ({3, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 4, 5} = {4, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 2, 3, 5, 6}, {0, 1, 4, 6}, h109, h83, ?_⟩
      rw [show ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 4, 6} = {0, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{3, 4, 5, 6}, {0, 1, 4, 6}, h120, h83, ?_⟩
      rw [show ({3, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 4, 6} = {4, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 2, 3, 5, 6}, {0, 1, 2, 4, 5}, h109, h55, ?_⟩
      rw [show ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 4, 5} = {0, 2, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 2, 3, 5, 6}, {0, 1, 3, 4, 5}, h109, h59, ?_⟩
      rw [show ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 3, 4, 5} = {0, 3, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 2, 3, 5, 6}, {1, 2, 4, 5, 6}, h109, h118, ?_⟩
      rw [show ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∩ {1, 2, 4, 5, 6} = {2, 5, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 2, 3, 5, 6}, {1, 2, 3, 4, 5}, h109, h62, ?_⟩
      rw [show ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∩ {1, 2, 3, 4, 5} = {2, 3, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{3, 4, 5, 6}, {0, 1, 2, 3, 6}, h120, h79, ?_⟩
      rw [show ({3, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 3, 6} = {3, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 3, 5, 6}, {0, 1, 2, 4, 5}, h107, h55, ?_⟩
      rw [show ({0, 1, 3, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 4, 5} = {0, 1, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 3, 5, 6}, {1, 2, 4, 5, 6}, h107, h118, ?_⟩
      rw [show ({0, 1, 3, 5, 6} : Finset (Fin 7)) ∩ {1, 2, 4, 5, 6} = {1, 5, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 3, 5, 6}, {1, 2, 3, 4, 5}, h107, h62, ?_⟩
      rw [show ({0, 1, 3, 5, 6} : Finset (Fin 7)) ∩ {1, 2, 3, 4, 5} = {1, 3, 5} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 2, 4, 5}, {0, 2, 3, 4, 6}, h55, h93, ?_⟩
      rw [show ({0, 1, 2, 4, 5} : Finset (Fin 7)) ∩ {0, 2, 3, 4, 6} = {0, 2, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 2, 4, 5}, {0, 1, 2, 3, 6}, h55, h79, ?_⟩
      rw [show ({0, 1, 2, 4, 5} : Finset (Fin 7)) ∩ {0, 1, 2, 3, 6} = {0, 1, 2} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 4, 6}, {1, 2, 3, 4, 5}, h83, h62, ?_⟩
      rw [show ({0, 1, 4, 6} : Finset (Fin 7)) ∩ {1, 2, 3, 4, 5} = {1, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 3, 4, 5}, {0, 2, 3, 4, 6}, h59, h93, ?_⟩
      rw [show ({0, 1, 3, 4, 5} : Finset (Fin 7)) ∩ {0, 2, 3, 4, 6} = {0, 3, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{0, 1, 3, 4, 5}, {0, 1, 2, 3, 6}, h59, h79, ?_⟩
      rw [show ({0, 1, 3, 4, 5} : Finset (Fin 7)) ∩ {0, 1, 2, 3, 6} = {0, 1, 3} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{1, 2, 4, 5, 6}, {0, 1, 2, 3, 6}, h118, h79, ?_⟩
      rw [show ({1, 2, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 3, 6} = {1, 2, 6} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{1, 2, 3, 4, 5}, {0, 2, 3, 4, 6}, h62, h93, ?_⟩
      rw [show ({1, 2, 3, 4, 5} : Finset (Fin 7)) ∩ {0, 2, 3, 4, 6} = {2, 3, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · refine ⟨{1, 2, 3, 4, 5}, {0, 1, 2, 3, 6}, h62, h79, ?_⟩
      rw [show ({1, 2, 3, 4, 5} : Finset (Fin 7)) ∩ {0, 1, 2, 3, 6} = {1, 2, 3} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
  )
