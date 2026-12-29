import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_secretive_corners

Topic: fair_division   Node: 98e9e63d4048

Provenance: helper lemma. For ef1_four_vacancy_second_round. OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

Let r, H, L be scores on a finite nonempty set of slots for each of finitely many observers, with r ≤ H. Each observer accepts x if every rival y satisfies L(y) ≤ r(x) or r(y) ≤ H(x). If an injective acceptable assignment can avoid any prescribed slot, choose for each observer a raw favorite and one other slot. Assignments restricted to these pairs can still avoid any one slot. For each observer there are a ≤ b simultaneously bounded by r and H on both choices such that every rival satisfies L(y) ≤ a or r(y) ≤ b.
-/

namespace EfCorners
open Finset
variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Keep only a prescribed choice and one more choice for a single observer. -/
lemma restrict_one (R : ι → α → Prop)
    (h : ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ j, p j ≠ z ∧ R j (p j))
    (i : ι) (x : α) (hx : R i x) :
    ∃ y : α, y ≠ x ∧ R i y ∧ ∀ z : α, ∃ p : ι → α, Function.Injective p ∧
      (∀ j, p j ≠ z ∧ R j (p j)) ∧ (p i = x ∨ p i = y) := by
  classical
  obtain ⟨p, hp, hpR⟩ := h x
  refine ⟨p i, (hpR i).1, (hpR i).2, ?_⟩
  intro z
  let N (j : ι) := univ.filter fun a : α =>
    a ≠ z ∧ R j a ∧ (j = i → a = x ∨ a = p i)
  have hall (S : Finset ι) : S.card ≤ (S.biUnion N).card := by
    by_cases hi : i ∈ S
    · -- Before reserving z, these rows still see all of p(S) and also x.
      have hmem (j : ι) (hj : j ∈ S) (a : α) (ha : R j a)
          (he : j = i → a = x ∨ a = p i) : a ∈ insert z (S.biUnion N) := by
        by_cases hz : a = z
        · exact mem_insert.mpr (Or.inl hz)
        exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
          ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hz, ha, he⟩⟩))
      have sub : insert x (S.image p) ⊆ insert z (S.biUnion N) := by
        refine insert_subset_iff.mpr ⟨hmem i hi x hx (fun _ => Or.inl rfl), ?_⟩
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        exact hmem j hj (p j) (hpR j).2 (fun e => Or.inr (congrArg p e))
      have hnew : x ∉ S.image p := by
        intro hm
        obtain ⟨j, _, he⟩ := mem_image.mp hm
        exact (hpR j).1 he
      have hc := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_insert_of_notMem hnew, card_image_of_injective _ hp] at hc
      exact Nat.le_of_succ_le_succ hc
    · -- These rows have not changed.
      obtain ⟨q, hq, hqR⟩ := h z
      have sub : S.image q ⊆ S.biUnion N := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr
          ⟨mem_univ _, (hqR j).1, (hqR j).2, fun e => (hi (e ▸ hj)).elim⟩⟩
      have hc := card_le_card sub
      rwa [card_image_of_injective _ hq] at hc
  obtain ⟨q, hq, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hqN (j : ι) := (mem_filter.mp (hm j)).2
  exact ⟨q, hq, fun j => ⟨(hqN j).1, (hqN j).2.1⟩, (hqN i).2.2 rfl⟩

/-- All observers can prescribe one of their two choices in advance. -/
lemma pairs (R : ι → α → Prop) (f : ι → α) (hf : ∀ i, R i (f i))
    (h : ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ i, p i ≠ z ∧ R i (p i)) :
    ∃ g : ι → α, (∀ i, g i ≠ f i ∧ R i (g i)) ∧
      ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ i, p i ≠ z ∧ (p i = f i ∨ p i = g i) := by
  classical
  have step (T : Finset ι) : ∃ g : ι → α, (∀ i ∈ T, g i ≠ f i ∧ R i (g i)) ∧
      ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ i, p i ≠ z ∧ R i (p i) ∧
        (i ∈ T → p i = f i ∨ p i = g i) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨f, by simp, ?_⟩
      intro z
      obtain ⟨p, hp, hm⟩ := h z
      exact ⟨p, hp, fun i => ⟨(hm i).1, (hm i).2, fun hi => (Finset.notMem_empty _ hi).elim⟩⟩
    | insert i T _ ih =>
      obtain ⟨g, hg, hm⟩ := ih
      let Q (j : ι) (a : α) := R j a ∧ (j ∈ T → a = f j ∨ a = g j)
      obtain ⟨y, hy, hyQ, hs⟩ := restrict_one Q hm i (f i) ⟨hf i, fun _ => Or.inl rfl⟩
      let g' (j : ι) := if j = i then y else g j
      refine ⟨g', ?_, ?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j
          simpa only [g', if_pos rfl] using And.intro hy hyQ.1
        · simpa only [g', if_neg e] using hg j ((mem_insert.mp hj).resolve_left e)
      · intro z
        obtain ⟨p, hp, hpQ, hpi⟩ := hs z
        refine ⟨p, hp, fun j => ⟨(hpQ j).1, (hpQ j).2.1, ?_⟩⟩
        intro hj
        by_cases e : j = i
        · subst j
          simpa only [g', if_pos rfl] using hpi
        · simpa only [g', if_neg e] using (hpQ j).2.2 ((mem_insert.mp hj).resolve_left e)
  obtain ⟨g, hg, hs⟩ := step univ
  refine ⟨g, fun i => hg i (mem_univ _), ?_⟩
  intro z
  obtain ⟨p, hp, hm⟩ := hs z
  exact ⟨p, hp, fun i => ⟨(hm i).1, (hm i).2.2 (mem_univ _)⟩⟩

end EfCorners

/-- Two slots per agent and a single pair of thresholds suffice on any fixed board allowing every omission. -/
theorem ef1_secretive_corners {ι α β : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [LinearOrder β] (r H L : ι → α → β) (hH : ∀ i x, r i x ≤ H i x)
    (h : ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ i, p i ≠ z ∧
      ∀ y, L i y ≤ r i (p i) ∨ r i y ≤ H i (p i)) :
    ∃ (f g : ι → α) (a b : ι → β),
      (∀ i y, r i y ≤ r i (f i)) ∧
      (∀ i, g i ≠ f i ∧ a i ≤ b i) ∧
      (∀ i x, (x = f i ∨ x = g i) → a i ≤ r i x ∧ b i ≤ H i x) ∧
      (∀ i y, L i y ≤ a i ∨ r i y ≤ b i) ∧
      ∀ z : α, ∃ p : ι → α, Function.Injective p ∧ ∀ i, p i ≠ z ∧
        (p i = f i ∨ p i = g i) := by
  classical
  have top (i : ι) : ∃ x : α, ∀ y, r i y ≤ r i x := by
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (r i) Finset.univ_nonempty
    exact ⟨x, fun y => hx y (Finset.mem_univ _)⟩
  choose f hf using top
  let R (i : ι) (x : α) := ∀ y, L i y ≤ r i x ∨ r i y ≤ H i x
  have hR (i : ι) : R i (f i) := fun y => Or.inr ((hf i y).trans (hH i (f i)))
  obtain ⟨g, hg, hm⟩ := EfCorners.pairs R f hR h
  refine ⟨f, g, fun i => r i (g i), fun i => min (H i (g i)) (r i (f i)), hf,
    fun i => ⟨(hg i).1, le_min (hH i (g i)) (hf i (g i))⟩, ?_, ?_, hm⟩
  · rintro i x (rfl | rfl)
    · exact ⟨hf i (g i), (min_le_right _ _).trans (hH i (f i))⟩
    · exact ⟨le_rfl, min_le_left _ _⟩
  · intro i y
    exact ((hg i).2 y).imp_right fun hy => le_min hy (hf i y)
