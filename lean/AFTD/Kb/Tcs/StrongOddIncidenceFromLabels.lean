import AFTD.Prelude
import AFTD.Kb.Tcs.StrongOddParallelRefinement

/-!
# strong_odd_incidence_from_labels

Topic: graphs   Node: dd704c5fbcd9

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §4, conclusion of Lemma 2 conditional on the labeling and simple graph edge theorem.

Assume four colors suffice for odd edge coloring on two copies of V. Let B be a finite simple graph with a vertex subset X, a twelve-label assignment c and sets T(x) of at most two neighbors. At each y outside X, every neighbor x with y outside T(x) must be the only neighbor with label c(x). For each label and each two-element set assume the number of vertices with those data is zero or odd. Then a 48-color assignment to V makes every color occur zero or oddly often around each vertex outside X.
-/

open Finset in
theorem strong_odd_incidence_from_labels {V : Type*} [Fintype V] [DecidableEq V]
    (edge : ∀ (H : SimpleGraph (V ⊕ V)) [DecidableRel H.Adj],
      ∃ g : Sym2 (V ⊕ V) → Fin 4, ∀ v, ∀ j : Fin 4,
        ((H.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
        Odd ((H.neighborFinset v).filter fun w => g s(v,w) = j).card)
    (B : SimpleGraph V) [DecidableRel B.Adj] (X : Set V)
    (T : V → Finset V) (c : V → Fin 12)
    (small : ∀ x, (T x).card ≤ 2 ∧ T x ⊆ B.neighborFinset x)
    (unique : ∀ y ∉ X, ∀ x, B.Adj y x → y ∉ T x →
      ∀ z, B.Adj y z → c z = c x → z=x)
    (pairs : ∀ i y z, y ≠ z →
      (univ.filter fun x => c x=i ∧ T x={y,z}) = ∅ ∨
      Odd (univ.filter fun x => c x=i ∧ T x={y,z}).card) :
    ∃ f : V → Fin 48, ∀ y ∉ X, ∀ i : Fin 48,
      ((B.neighborFinset y).filter fun x => f x = i) = ∅ ∨
      Odd ((B.neighborFinset y).filter fun x => f x = i).card := by
  obtain ⟨j,hj⟩ := strong_odd_parallel_refinement edge T c (fun x => (small x).1) pairs
  let e : Fin 12 × Fin 4 ≃ Fin 48 := finProdFinEquiv
  let f := fun x => e (c x,j x)
  refine ⟨f,?_⟩
  intro y hy d
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective d
  let D := (B.neighborFinset y).filter fun x => f x = e (i,b)
  have mem (x : V) : x ∈ D ↔ B.Adj y x ∧ c x=i ∧ j x=b := by
    simp only [D,mem_filter,SimpleGraph.mem_neighborFinset,f,e.injective.eq_iff,Prod.mk.injEq]
  by_cases h : ∃ x ∈ D,y ∉ T x
  · obtain ⟨x,hx,nt⟩ := h
    have one : D.card = 1 := by
      apply card_eq_one.mpr
      refine ⟨x,?_⟩
      ext z
      rw [mem_singleton]
      obtain ⟨ha,hi,_⟩ := (mem x).mp hx
      refine ⟨fun hz => unique y hy x ha nt z ((mem z).mp hz).1
        (((mem z).mp hz).2.1.trans hi.symm),?_⟩
      rintro rfl
      exact hx
    right
    rw [one]
    exact odd_one
  push Not at h
  have eq : D = (univ.filter fun x => y ∈ T x ∧ c x=i ∧ j x=b) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hx => ⟨h x hx,((mem x).mp hx).2⟩,fun hx =>
      (mem x).mpr ⟨((B.mem_neighborFinset x y).mp ((small x).2 hx.1)).symm,hx.2⟩⟩
  change D = ∅ ∨ Odd D.card
  rw [eq]
  exact hj y i b
