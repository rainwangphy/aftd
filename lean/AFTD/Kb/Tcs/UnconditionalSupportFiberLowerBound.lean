import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice

/-!
# unconditional_support_fiber_lower_bound

Topic: combinatorics   Node: 328071240511

Provenance: helper lemma. OP-4706, helper for the counting argument of arXiv:2612.45590, Section 2. Use the orbit as a lower bound on the size of a support fiber.

For an unconditional family s on a finite bounded lattice, if x has support J then at least 2^|J| elements have support J.
-/

theorem unconditional_support_fiber_lower_bound {d : ℕ} {L : Type*} [Fintype L] [Lattice L]
    [BoundedOrder L] {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    (J : Finset (Fin d)) (x : L) (hx : lattice_involution_support s x = J) :
    2 ^ J.card ≤ (Finset.univ.filter fun y : L => lattice_involution_support s y = J).card := by
  classical
  have preserve (i : Fin d) (y : L) :
      lattice_involution_support s (s i y) = lattice_involution_support s y := by
    ext j
    rw [lattice_involution_support_mem, lattice_involution_support_mem, h.2.1 j i y,
      (s i).injective.ne_iff]
  let act (l : List (Fin d)) (y : L) := l.foldr (fun j z => s j z) y
  have comm (i : Fin d) (l : List (Fin d)) (a : L) : act l (s i a) = s i (act l a) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change s j (act l (s i a)) = s i (s j (act l a))
      rw [ih, h.2.1 j i]
  have build (T : Finset (Fin d)) (sub : T ⊆ J) :
      ∃ A : Finset L, A.card = 2 ^ T.card ∧
        (∀ a ∈ A, lattice_involution_support s a = J) ∧
        ∀ a ∈ A, ∀ b ∈ A, ∃ l : List (Fin d), l.Nodup ∧ (∀ j ∈ l, j ∈ T) ∧ act l a = b := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨{x}, by simp, by simpa using hx, ?_⟩
      intro a ha b hb
      rw [Finset.mem_singleton] at ha hb
      exact ⟨[], List.nodup_nil, by simp, ha.trans hb.symm⟩
    | @insert i T hi ih =>
      obtain ⟨A, count, supp, path⟩ := ih ((Finset.subset_insert i T).trans sub)
      have fresh (l : List (Fin d)) (nd : l.Nodup) (ll : ∀ j ∈ l, j ∈ T) :
          (i :: l).Nodup := List.nodup_cons.mpr ⟨fun il => hi (ll i il), nd⟩
      have dis : Disjoint A (A.image (s i)) := by
        refine Finset.disjoint_left.mpr ?_
        intro a ha ha'
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨l,nd,ll,eq⟩ := path _ ha b hb
        have fix : act (i :: l) (s i b) = s i b := congrArg (s i) eq
        have moved : i ∈ lattice_involution_support s (s i b) := by
          rw [supp _ ha]
          exact sub (Finset.mem_insert_self _ _)
        exact (lattice_involution_support_mem _ _ _).mp moved
          ((h.2.2.1 _ (fresh l nd ll) _).mp fix i (by simp))
      refine ⟨A ∪ A.image (s i), ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (s i).injective,
          count, Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_two]
      · intro a ha
        rcases Finset.mem_union.mp ha with ha|ha
        · exact supp a ha
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
          rw [preserve, supp b hb]
      · have rep (u : L) (hu : u ∈ A ∪ A.image (s i)) : ∃ a ∈ A, u = a ∨ u = s i a := by
          rcases Finset.mem_union.mp hu with ha|ha
          · exact ⟨u, ha, Or.inl rfl⟩
          · obtain ⟨a,haa,e⟩ := Finset.mem_image.mp ha
            exact ⟨a, haa, Or.inr e.symm⟩
        intro u hu v hv
        obtain ⟨a,ha,ua⟩ := rep _ hu
        obtain ⟨b,hb,vb⟩ := rep _ hv
        obtain ⟨l,nd,ll,eq⟩ := path _ ha _ hb
        have inc : ∀ j ∈ l, j ∈ insert i T := fun j hj => Finset.mem_insert_of_mem (ll j hj)
        have inc' : ∀ j ∈ i :: l, j ∈ insert i T := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | jl
          · exact Finset.mem_insert_self _ _
          · exact inc _ jl
        rcases ua with e|e <;> rcases vb with f|f <;> rw [e,f]
        · exact ⟨l, nd, inc, eq⟩
        · exact ⟨i :: l, fresh _ nd ll, inc', congrArg (s i) eq⟩
        · refine ⟨i :: l, fresh _ nd ll, inc', ?_⟩
          change s i (act l (s i a)) = b
          rw [comm, eq, h.1 i]
        · exact ⟨l, nd, inc, (comm i l a).trans (congrArg (s i) eq)⟩
  obtain ⟨A, count, supp, _⟩ := build J Finset.Subset.rfl
  rw [← count]
  exact Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, supp a ha⟩
