import AFTD.Prelude

/-!
# add_cayley_compl_subgroup_adj

Topic: graphs   Node: 345968ee4b8f

Provenance: helper lemma. arXiv:2611.38607 Section 5, Proof of Theorem 5.1

For any subgroup Q of an additive abelian group A, two vertices in the Cayley graph of A with connection set the complement of Q are adjacent if and only if their images in the quotient group A / Q are distinct.
-/

/-- In the Cayley graph of A with connection set A \ Q, two vertices are adjacent iff they lie in distinct cosets of Q. -/
theorem add_cayley_compl_subgroup_adj {A : Type*} [AddCommGroup A] (Q : AddSubgroup A) (u v : A) : (SimpleGraph.addCayley (Q : Set A)ᶜ).Adj u v ↔ (QuotientAddGroup.mk u : A ⧸ Q) ≠ QuotientAddGroup.mk v := by
  rw [SimpleGraph.addCayley, SimpleGraph.fromRel_adj]
  simp only [Set.mem_compl_iff, SetLike.mem_coe]
  simp_rw [ne_eq]
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨-, (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)⟩
    · intro h
      apply hg
      have : -u + (u + g) = g := by abel
      rwa [this] at h
    · intro h
      apply hg
      have : -(v + g) + v = -g := by abel
      rw [this] at h
      rwa [Q.neg_mem_iff] at h
  · intro h
    refine ⟨?_, Or.inl ⟨-u + v, h, by abel⟩⟩
    rintro rfl
    apply h
    rw [neg_add_cancel]
    exact Q.zero_mem
