import AFTD.Prelude

/-!
# biUnion_inter_biUnion_of_pairwise_disjoint

Topic: combinatorics   Node: 9d5687ea87fb

Provenance: helper lemma. arXiv:2612.16887 Section 1, paragraph 1

Let $P$ be a pairwise disjoint family of finite sets indexed by $\iota$. For any finite index sets $I, J \subseteq \iota$, the intersection of $\bigcup_{i \in I} P(i)$ and $\bigcup_{j \in J} P(j)$ equals $\bigcup_{k \in I \cap J} P(k)$.
-/

/-- The intersection of the unions of two subfamilies of pairwise disjoint sets is the union over the intersection of their index sets. -/
theorem biUnion_inter_biUnion_of_pairwise_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (I J : Finset ι) :
    (I.biUnion P) ∩ (J.biUnion P) = (I ∩ J).biUnion P := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨i, ⟨hi, hj⟩, hxi⟩
    · have hd := hdisj i j hij
      exact False.elim (Finset.disjoint_iff_ne.mp hd x hxi x hxj rfl)
  · rintro ⟨k, ⟨hkI, hkJ⟩, hx⟩
    exact ⟨⟨k, hkI, hx⟩, ⟨k, hkJ, hx⟩⟩
