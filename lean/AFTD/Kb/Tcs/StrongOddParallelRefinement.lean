import AFTD.Prelude
import AFTD.Kb.Tcs.StrongOddLabelPairs

/-!
# strong_odd_parallel_refinement

Topic: graphs   Node: e5dac045ed1e

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §4, lifting the edge colors. Conditional on the simple graph odd edge coloring theorem.

Suppose every simple graph on two copies of a finite vertex set V has an odd edge coloring with four colors. Give each x in V a label c(x) among twelve and a set T(x) of at most two vertices. For every label and every two-element set assume the number of x with those data is zero or odd. Then there is a four-color assignment j to V such that for every y, label i and color b, the number of x with y in T(x), c(x)=i and j(x)=b is zero or odd.
-/

open Finset in
theorem strong_odd_parallel_refinement {V : Type*} [Fintype V] [DecidableEq V]
    (edge : ∀ (H : SimpleGraph (V ⊕ V)) [DecidableRel H.Adj],
      ∃ g : Sym2 (V ⊕ V) → Fin 4, ∀ v, ∀ j : Fin 4,
        ((H.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
        Odd ((H.neighborFinset v).filter fun w => g s(v,w) = j).card)
    (T : V → Finset V) (c : V → Fin 12) (small : ∀ x, (T x).card ≤ 2)
    (pairs : ∀ i y z, y ≠ z →
      (univ.filter fun x => c x=i ∧ T x={y,z}) = ∅ ∨
      Odd (univ.filter fun x => c x=i ∧ T x={y,z}).card) :
    ∃ j : V → Fin 4, ∀ y i b,
      (univ.filter fun x => y ∈ T x ∧ c x=i ∧ j x=b) = ∅ ∨
      Odd (univ.filter fun x => y ∈ T x ∧ c x=i ∧ j x=b).card := by
  classical
  obtain ⟨e,mem,private',loop⟩ := strong_odd_label_pairs T small
  let H (i : Fin 12) := SimpleGraph.fromEdgeSet {t | ∃ x, c x=i ∧ e x=t}
  have col (i : Fin 12) := edge (H i)
  choose g hg using col
  let j (x : V) := g (c x) (e x)
  refine ⟨j,?_⟩
  intro y i b
  let u : V ⊕ V := Sum.inl y
  let J := ((H i).neighborFinset u).filter fun v => g i s(u,v)=b
  let A (v : V ⊕ V) := univ.filter fun x => c x=i ∧ e x=s(u,v)
  have hit (v : V ⊕ V) (hv : v ∈ J) : (∃ x, c x=i ∧ e x=s(u,v)) ∧ u ≠ v :=
    (SimpleGraph.fromEdgeSet_adj _).mp (SimpleGraph.mem_neighborFinset _ _ _ |>.mp (mem_filter.mp hv).1)
  have good (v : V ⊕ V) (hv : v ∈ J) : Odd (A v).card := by
    obtain ⟨⟨x,hx,ex⟩,ne⟩ := hit v hv
    have h : x ∈ A v := mem_filter.mpr ⟨mem_univ x,hx,ex⟩
    cases v with
    | inr z =>
      have uniq (w : V) (hw : w ∈ A (Sum.inr z)) : z=w := by
        apply private'
        rw [(mem_filter.mp hw).2.2]
        exact Sym2.mem_mk_right _ _
      have one : (A (Sum.inr z)).card = 1 := card_eq_one.mpr ⟨x,by
        ext w
        rw [mem_singleton]
        exact ⟨fun hw => (uniq w hw).symm.trans (uniq _ h),fun e => e.symm ▸ h⟩⟩
      rw [one]
      exact odd_one
    | inl z =>
      have yz : y ≠ z := fun h => ne (congrArg Sum.inl h)
      have eq : A (Sum.inl z) = univ.filter fun w => c w=i ∧ T w={y,z} := by
        ext w
        simp only [A,mem_filter,mem_univ,true_and]
        refine and_congr_right fun _ => ?_
        constructor
        · intro ew
          ext t
          rw [← mem,ew]
          simp [u,Sym2.mem_iff]
        · intro tw
          apply (Sym2.mem_and_mem_iff ne).mp
          change Sum.inl y ∈ e w ∧ Sum.inl z ∈ e w
          simp [mem,tw]
      rcases pairs i y z yz with empty|odd
      · rw [eq,empty] at h
        exact (notMem_empty _ h).elim
      rwa [eq]
  have dis : (J : Set (V ⊕ V)).PairwiseDisjoint A := by
    intro v _ w _ ne
    apply disjoint_left.mpr
    intro x hv hw
    have eq := (mem_filter.mp hv).2.2.symm.trans (mem_filter.mp hw).2.2
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ne h.2
    exact ne (h.2.trans h.1)
  have cover : (univ.filter fun x => y ∈ T x ∧ c x=i ∧ j x=b) = J.biUnion A := by
    ext x
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨_,hy,hc,hj⟩
      obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp ((mem x y).mpr hy)
      change e x = s(u,v) at hv
      have ne : u ≠ v := by rintro rfl; exact loop x y hv
      unfold j at hj
      rw [hc,hv] at hj
      exact ⟨v,mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨x,hc,hv⟩,ne⟩),hj⟩,
        mem_filter.mpr ⟨mem_univ _,hc,hv⟩⟩
    rintro ⟨v,hv,hx⟩
    obtain ⟨_,hc,he⟩ := mem_filter.mp hx
    refine ⟨mem_univ _,(mem x y).mp ?_,hc,?_⟩
    · rw [he]
      exact Sym2.mem_mk_left _ _
    unfold j
    rw [hc,he]
    exact (mem_filter.mp hv).2
  rw [cover]
  rcases hg i u b with h|h
  · left
    change J = ∅ at h
    simp [h]
  right
  rw [card_biUnion dis,odd_sum_iff_odd_card_odd,filter_eq_self.mpr good]
  exact h
