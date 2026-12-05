import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel
import AFTD.Kb.Tcs.C

/-!
# fixed_core_nearest_suffix_cut_kernel

Topic: graphs   Node: 7c9dbbd7f244

Provenance: helper lemma. Graph-level arbitrary-cut extension of the missing-edge argument of arXiv:2612.02091v1, Lemma F.4, applied to the nearest-terminal suffix in Conjecture 4.4.

For an arbitrary finite graph and terminal embedding, the weighted kernel of the two nested anchored-hull counts in the nonexceptional nearest-terminal problem equals the kernel of its cut deck. For each observed early hull size and label count, the cut deck records the size of a set of vertices outside the early hull and the number of remaining terminal paths avoiding the cut.
-/

open Finset SimpleGraph

namespace TerminalCutDeck

def extensionCount {L : Type*} [DecidableEq L] (U : Finset L) (H : Finset L → ℕ)
    (k j u w : ℕ) : ℕ :=
  ∑ S ∈ (U.powersetCard k).filter (fun S => H S = u),
    (((U \ S).powersetCard j).filter (fun B => H (S ∪ B) = w)).card

def nestedCount {L : Type*} [DecidableEq L] (U : Finset L) (H : Finset L → ℕ)
    (k l u w : ℕ) : ℕ :=
  ∑ T ∈ U.powerset, if T.card = l ∧ H T = w then
    (T.powerset.filter fun S => S.card = k ∧ H S = u).card else 0

private theorem extensions_at {L : Type*} [DecidableEq L]
    (U S : Finset L) (hS : S ⊆ U) (H : Finset L → ℕ) (j w : ℕ) :
    (((U \ S).powersetCard j).filter (fun B => H (S ∪ B) = w)).card =
      (((U.powersetCard (S.card+j)).filter (fun T => H T = w)).filter (fun T => S ⊆ T)).card := by
  classical
  apply card_bij (fun B _ => S ∪ B)
  · intro B hB
    obtain ⟨⟨hsub,hcard⟩,hval⟩ := (show (B ⊆ U \ S ∧ B.card = j) ∧ H (S ∪ B) = w by
      simpa only [mem_filter,mem_powersetCard] using hB)
    have dis : Disjoint S B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp (hsub hb)).2 ha
    simp only [mem_filter,mem_powersetCard]
    exact ⟨⟨⟨union_subset hS (hsub.trans sdiff_subset), by rw [card_union_of_disjoint dis,hcard]⟩,hval⟩,
      subset_union_left⟩
  · intro B hB C hC he
    have b := (mem_powersetCard.mp (mem_filter.mp hB).1).1
    have c := (mem_powersetCard.mp (mem_filter.mp hC).1).1
    ext x
    by_cases h : x ∈ S
    · exact iff_of_false (fun hb => (mem_sdiff.mp (b hb)).2 h) (fun hc => (mem_sdiff.mp (c hc)).2 h)
    · have := Finset.ext_iff.mp he x
      simpa [h] using this
  · intro T hT
    obtain ⟨⟨⟨hTU,hcard⟩,hHw⟩,hST⟩ :=
      (show ((T ⊆ U ∧ T.card = S.card + j) ∧ H T = w) ∧ S ⊆ T by
        simpa only [mem_filter,mem_powersetCard] using hT)
    have he : S ∪ (T \ S) = T := by rw [union_sdiff_of_subset hST]
    refine ⟨T \ S, ?_, he⟩
    simp only [mem_filter,mem_powersetCard, he]
    exact ⟨⟨sdiff_subset_sdiff hTU (le_refl S), by rw [card_sdiff_of_subset hST, hcard]; omega⟩,hHw⟩

theorem nested_eq_extension {L : Type*} [DecidableEq L]
    (U : Finset L) (H : Finset L → ℕ) (k j u w : ℕ) :
    nestedCount U H k (k+j) u w = extensionCount U H k j u w := by
  classical
  let early := (U.powersetCard k).filter (fun S => H S = u)
  let late := (U.powersetCard (k+j)).filter (fun T => H T = w)
  have elate : U.powerset.filter (fun T => T.card = k+j ∧ H T = w) = late := by
    ext T
    simp [late, and_assoc]
  have ein (T : Finset L) (hT : T ∈ late) :
        T.powerset.filter (fun S => S.card = k ∧ H S = u) = early.filter (fun S => S ⊆ T) := by
    have hTU := (mem_powersetCard.mp (mem_filter.mp hT).1).1
    ext S
    simp only [early, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨⟨⟨h.1.trans hTU,h.2.1⟩,h.2.2⟩,h.1⟩,fun h => ⟨h.2,h.1.1.2,h.1.2⟩⟩
  unfold nestedCount
  rw [← sum_filter, elate]
  calc
    _ = ∑ T ∈ late, ∑ S ∈ early, (if S ⊆ T then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro T hT
      rw [ein T hT,card_filter]
    _ = ∑ S ∈ early, (late.filter (fun T => S ⊆ T)).card := by
      rw [sum_comm]
      simp_rw [card_filter]
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      have hh := mem_powersetCard.mp (mem_filter.mp hS).1
      simpa only [late,hh.2] using (extensions_at U S hh.1 H j w).symm

end TerminalCutDeck

namespace TerminalCutDeck

variable {v q : ℕ}
noncomputable def pathSet (G : SimpleGraph (Fin v)) (x y : Fin v) : Finset (Fin v) :=
  univ.filter (fun z => G.dist x z + G.dist z y = G.dist x y)

noncomputable def hullSet (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (x : Fin v) (i : Fin q)
    (S : Finset (Fin q)) : Finset (Fin v) :=
  pathSet G (t i) x ∪ S.biUnion (fun j => pathSet G (t i) (t j))

abbrev History (v q : ℕ) := (Fin v × Fin q) × Finset (Fin q)

noncomputable def earlyHistories (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d k u : ℕ) :
    Finset (History v q) :=
  univ.filter (fun z => G.dist z.1.1 (t z.1.2) = d ∧
    z.2 ∈ ((univ.erase z.1.2).powersetCard k).filter
      (fun S => (hullSet G t z.1.1 z.1.2 S).card = u))

def freeLabels (z : History v q) : Finset (Fin q) := univ.erase z.1.2 \ z.2

noncomputable def freeSites (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (z : History v q) :
    Finset (Fin v) := univ \ hullSet G t z.1.1 z.1.2 z.2

noncomputable def cutRows (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d k u r s : ℕ)
    (a : Fin v → ℚ) : ℚ :=
  ∑ z ∈ earlyHistories G t d k u, a z.1.1 *
    ((((freeSites G t z).powersetCard r).filter (fun D =>
      (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) D).card = s)).card : ℚ)

private theorem missing_eq_compl (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (z : History v q) (B : Finset (Fin q)) :
    HullCut.missing (freeSites G t z) (fun j => pathSet G (t z.1.2) (t j)) B =
      univ \ hullSet G t z.1.1 z.1.2 (z.2 ∪ B) := by
  ext y
  simp [HullCut.missing, freeSites, hullSet, not_or, and_assoc]
  grind

private theorem missing_card (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (z : History v q) (B : Finset (Fin q)) :
    (HullCut.missing (freeSites G t z) (fun j => pathSet G (t z.1.2) (t j)) B).card =
      v - (hullSet G t z.1.1 z.1.2 (z.2 ∪ B)).card := by
  rw [missing_eq_compl, card_sdiff_of_subset (subset_univ _)]
  simp

noncomputable def extraRows (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d k u j w : ℕ)
    (a : Fin v → ℚ) : ℚ :=
  ∑ z ∈ earlyHistories G t d k u, a z.1.1 *
    ((((freeLabels z).powersetCard j).filter (fun B =>
      (hullSet G t z.1.1 z.1.2 (z.2 ∪ B)).card = w)).card : ℚ)

theorem graph_extra_cut_kernel (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (d k u : ℕ) (a : Fin v → ℚ) :
    (∀ j w, extraRows G t d k u j w a = 0) ↔
      ∀ r s, cutRows G t d k u r s a = 0 := by
  classical
  let f (z : History v q) (B : Finset (Fin q)) :=
    (hullSet G t z.1.1 z.1.2 (z.2 ∪ B)).card
  have hbound (z : History v q) (B : Finset (Fin q)) : f z B ≤ v := by
    simpa [f] using card_le_univ (hullSet G t z.1.1 z.1.2 (z.2 ∪ B))
  have h := finite_two_time_hull_cut_kernel (earlyHistories G t d k u) (freeSites G t)
    freeLabels (fun z j => pathSet G (t z.1.2) (t j)) (fun z => a z.1.1)
  simp only [missing_card] at h
  unfold cutRows
  rw [← h]
  change (∀ j w, extraRows G t d k u j w a = 0) ↔
    ∀ j h, (∑ z ∈ earlyHistories G t d k u, a z.1.1 * ((((freeLabels z).powersetCard j).filter
      (fun B => v - f z B = h)).card : ℚ)) = 0
  constructor
  · intro hh j h
    by_cases hle : h ≤ v
    · have he (z : History v q) : (fun B => v - f z B = h) = (fun B => f z B = v-h) := by
        funext B
        have := hbound z B
        exact propext (by omega)
      simp_rw [he]
      exact hh j (v-h)
    · have he (z : History v q) (B : Finset (Fin q)) : ¬ v - f z B = h := by omega
      simp [he]
  · intro hh j w
    by_cases hle : w ≤ v
    · have he (z : History v q) : (fun B => v - f z B = v-w) = (fun B => f z B = w) := by
        funext B
        have := hbound z B
        exact propext (by omega)
      have hs := hh j (v-w)
      simp_rw [he] at hs
      exact hs
    · have he (z : History v q) (B : Finset (Fin q)) : ¬ f z B = w := by
        have := hbound z B
        omega
      unfold extraRows
      change (∑ z ∈ earlyHistories G t d k u, a z.1.1 * ((((freeLabels z).powersetCard j).filter
        (fun B => f z B = w)).card : ℚ)) = 0
      simp [he]

end TerminalCutDeck

namespace TerminalCutDeck
variable {v q : ℕ}

noncomputable def nearestCount (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (x : Fin v)
    (d k l u w : ℕ) : ℕ :=
  ∑ i : Fin q, if G.dist x (t i) = d then
    nestedCount (univ.erase i) (fun S => (hullSet G t x i S).card) k l u w else 0

private theorem extraRows_eq (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (d k u j w : ℕ) (a : Fin v → ℚ) :
    extraRows G t d k u j w a = ∑ x, a x * (nearestCount G t x d k (k+j) u w : ℚ) := by
  classical
  unfold extraRows earlyHistories nearestCount
  rw [sum_filter]
  simp only [Fintype.sum_prod_type, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  by_cases hd : G.dist x (t i) = d
  · simp only [hd, if_true, true_and, nested_eq_extension, extensionCount, Nat.cast_sum, mul_sum]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp
  · simp [hd]

private theorem count_of_lt (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (d k l u w : ℕ) (hl : l < k) : nearestCount G t x d k l u w = 0 := by
  classical
  unfold nearestCount
  apply sum_eq_zero
  intro i _
  split
  · unfold nestedCount
    apply sum_eq_zero
    intro T _
    split
    next h =>
      have he : (T.powerset.filter (fun S => S.card = k ∧ (hullSet G t x i S).card = u)) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro S hS h'
        have := card_le_card (mem_powerset.mp hS)
        omega
      simp [he]
    · rfl
  · rfl

end TerminalCutDeck

open TerminalCutDeck in
theorem fixed_core_nearest_two_time_cut_equivalence {v q : ℕ}
    (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d : ℕ) (a : Fin v → ℚ) :
    (∀ k l u w, ∑ x, a x * (nearestCount G t x d k l u w : ℚ) = 0) ↔
    ∀ k u r s, cutRows G t d k u r s a = 0 := by
  constructor
  · intro h k u
    apply (graph_extra_cut_kernel G t d k u a).mp
    intro j w
    rw [extraRows_eq, h]
  · intro h k l u w
    by_cases hk : k ≤ l
    · have hh := (graph_extra_cut_kernel G t d k u a).mpr (h k u) (l-k) w
      rw [extraRows_eq, Nat.add_sub_of_le hk] at hh
      exact hh
    · simp [count_of_lt G t _ d k l u w (by omega)]


namespace TerminalCutDeck

noncomputable def anchoredHull {v q : ℕ} (G : SimpleGraph (Fin v))
    (t : Fin q ↪ Fin v) (x : Fin v) (i : Fin q) (S : Finset (Fin q)) : ℕ := by
  classical
  exact ((univ : Finset (Fin v)).filter fun z =>
    G.dist (t i) z + G.dist z x = G.dist (t i) x ∨
    ∃ j ∈ S, G.dist (t i) z + G.dist z (t j) = G.dist (t i) (t j)).card

noncomputable def count {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (d k l u w : ℕ) : ℕ := by
  classical
  exact ∑ i : Fin q, if G.dist x (t i) = d then
    let allowed : Finset (Fin q) := univ.erase i
    ∑ T ∈ allowed.powerset,
      if T.card = l ∧ anchoredHull G t x i T = w then
        ((T.powerset).filter fun S => S.card = k ∧ anchoredHull G t x i S = u).card
      else 0
    else 0

private theorem original_count_eq {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (d k l u w : ℕ) : count G t x d k l u w = nearestCount G t x d k l u w := by
  classical
  have he (i : Fin q) (S : Finset (Fin q)) : anchoredHull G t x i S = (hullSet G t x i S).card := by
    unfold anchoredHull
    congr 1
    ext z
    simp [hullSet, pathSet]
  simp only [count, he, nearestCount, nestedCount]

end TerminalCutDeck

open Finset SimpleGraph TerminalCutDeck in
theorem fixed_core_nearest_suffix_cut_kernel {v q : ℕ}
    (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d : ℕ) (a : Fin v → ℚ) :
    (∀ k l u w, ∑ x, a x * (count G t x d k l u w : ℚ) = 0) ↔
      ∀ k u r s, cutRows G t d k u r s a = 0 := by
  simp_rw [original_count_eq]
  exact fixed_core_nearest_two_time_cut_equivalence G t d a
