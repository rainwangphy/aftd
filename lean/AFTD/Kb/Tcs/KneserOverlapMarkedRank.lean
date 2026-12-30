import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapDiameterShadow
import AFTD.Kb.Tcs.KneserOverlapErasedDensity

/-!
# kneser_overlap_marked_rank

Topic: combinatorics   Node: 6918a94ccfd9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

Let U be a finite set of natural numbers with a point w and natural j,d,t satisfying j+d<|U|. Call a subset eligible if its rank i is at most t or it avoids w and i+t<|U|. Let X consist of eligible j-sets in U, with the union of any two of size at most j+d. Let Y be a finite family containing every eligible d-set in U disjoint from a member of X. If j≤t<d, then |X| times the quantity binomial(|U|−1,d) when d+t<|U| and zero otherwise is at most |Y| times binomial(|U|,j). In every other case |X|≤|Y|.
-/

open Finset in
theorem kneser_overlap_marked_rank (U : Finset ℕ) {w j d t : ℕ}
    (hw : w ∈ U) (hd : j+d < U.card)
    (X Y : Finset (Finset ℕ))
    (hx : X ⊆ U.powersetCard j)
    (rej : ∀ A ∈ X, j ≤ t ∨ (w ∉ A ∧ j+t < U.card))
    (full : ∀ A ∈ X, ∀ B ∈ X, (A ∪ B).card ≤ j+d)
    (hy : ∀ A ∈ X, ∀ T ∈ U.powersetCard d, Disjoint A T →
      (d ≤ t ∨ (w ∉ T ∧ d+t < U.card)) → T ∈ Y) :
    if j ≤ t ∧ t < d then
      X.card * (if d+t < U.card then (U.card-1).choose d else 0) ≤ Y.card * U.card.choose j
    else X.card ≤ Y.card := by
  have diam (A) (ha : A ∈ X) (B) (hb : B ∈ X) : (B \ A).card ≤ d := by
    have l := full A ha B hb
    have eq : A ∪ (B \ A) = A ∪ B := by
      ext i
      simp only [mem_union,mem_sdiff]
      tauto
    rw [← eq,card_union_of_disjoint disjoint_sdiff_self_right,(mem_powersetCard.mp (hx ha)).2] at l
    omega
  split
  next mix =>
    split
    next b =>
      apply kneser_overlap_erased_density U hw hd X Y hx
      intro A ha T ht q
      obtain ⟨u,c⟩ := mem_powersetCard.mp ht
      exact hy A ha T (mem_powersetCard.mpr ⟨u.trans (erase_subset _ _),c⟩) q
        (Or.inr ⟨fun h => (notMem_erase w U) (u h),b⟩)
    simp
  next other =>
    by_cases lo : d ≤ t
    · exact kneser_overlap_diameter_shadow U hd.le X Y hx
        (fun A ha T ht q => hy A ha T ht q (Or.inl lo)) diam
    have lt : t < j := by omega
    have sub : X ⊆ (U.erase w).powersetCard j := by
      intro A ha
      obtain ⟨u,c⟩ := mem_powersetCard.mp (hx ha)
      have ne := ((rej A ha).resolve_left (by omega)).1
      exact mem_powersetCard.mpr
        ⟨fun _ h => mem_erase.mpr ⟨fun e => ne (e ▸ h),u h⟩,c⟩
    refine kneser_overlap_diameter_shadow (U.erase w) (by rw [card_erase_of_mem hw]; omega)
      X Y sub ?_ diam
    intro A ha T ht q
    obtain ⟨u,c⟩ := mem_powersetCard.mp ht
    exact hy A ha T (mem_powersetCard.mpr ⟨u.trans (erase_subset _ _),c⟩) q
      (Or.inr ⟨fun h => (notMem_erase w U) (u h),by omega⟩)
