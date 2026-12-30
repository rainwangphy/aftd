import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTruncatedMarkBound

/-!
# subsidy_two_pair_capacity

Topic: fair_division   Node: 0de8d9a1d060

Provenance: helper lemma. OP-4525, IN-2974. Apply subsidy_truncated_mark_bound to a fixed pair with two remaining movable pairs. Experiment 83179.

Let S be a finite set of states. Each state a in S has two disjoint two-element subsets A(a),B(a) of six goods, a mark p(a) outside the two pairs and a real rank r(a). If another state b in S of at least as high rank contains A(a) as one of its pairs, then the mark p(b) belongs to B(a). There are at most 42 states in S.
-/

theorem subsidy_two_pair_capacity {α : Type} (S : Finset α)
    (A B : α → Finset (Fin 6)) (p : α → Fin 6) (r : α → ℝ)
    (hs : ∀ a ∈ S, (A a).card = 2 ∧ (B a).card = 2 ∧ Disjoint (A a) (B a) ∧
      p a ∉ A a ∧ p a ∉ B a)
    (hr : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → A b = A a ∨ B b = A a → r a ≤ r b → p b ∈ B a) :
    S.card ≤ 42 := by
  classical
  let I := Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))
  let F := fun a => ({A a, B a} : Finset (Finset (Fin 6)))
  let G := fun i : Finset (Fin 6) => Finset.univ \ i
  have ci : I.card = 15 := by
    unfold I
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    decide
  have hg (i) (hi : i ∈ I) : (G i).card ≤ 3+1 := by
    rw [show G i = Finset.univ \ i from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      (Finset.mem_powersetCard.mp hi).2, Finset.card_univ,Fintype.card_fin]
  have hf (a) (ha : a ∈ S) : F a ⊆ I ∧ A a ∈ F a ∧ ∃ k ∈ F a, k ≠ A a := by
    obtain ⟨l,u,d,_,_⟩ := hs a ha
    refine ⟨?_, by simp [F], B a, by simp [F], ?_⟩
    · intro i hi
      rcases (show i = A a ∨ i = B a by simpa [F] using hi) with rfl | rfl
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,l⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,u⟩
    · intro eq
      rw [eq] at d
      have e := disjoint_self.mp d
      simp [e] at l
  have hp (a) (ha : a ∈ S) (i) (hi : i ∈ F a) : p a ∈ G i := by
    obtain ⟨_,_,_,x,y⟩ := hs a ha
    rcases (show i = A a ∨ i = B a by simpa [F] using hi) with rfl | rfl <;>
      simp [G,x,y]
  have h := subsidy_truncated_mark_bound S I F G p r A 3 hg hf hp
  rw [ci] at h
  apply h
  intro a ha
  obtain ⟨l,u,d,_,pb⟩ := hs a ha
  have big : 1 < (G (A a ∪ B a)).card := by
    unfold G
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint d,
      l,u, Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨z,hz,ne⟩ := Finset.exists_mem_ne big (p a)
  have hz' := (Finset.mem_sdiff.mp hz).2
  simp only [Finset.mem_union,not_or] at hz'
  refine ⟨z,by simp [G,hz'.1],ne,?_⟩
  intro b hb ba ab step
  have rel : A b = A a ∨ B b = A a := by simpa [F,eq_comm] using ab
  by_contra! high
  have mem := hr a ha b hb ba rel high
  rcases step with e|e
  · exact pb (e ▸ mem)
  · exact hz'.2 (e ▸ mem)
