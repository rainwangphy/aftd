import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapDisjointDensity

/-!
# kneser_overlap_erased_density

Topic: combinatorics   Node: 48ce1f8f2662

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

For a finite set U of natural numbers, w in U and natural j,d with j+d<|U|, let X consist of j-subsets of U and let a finite family Y contain every d-subset of U avoiding w and disjoint from some member of X. Then |X| times binomial(|U|−1,d) is at most |Y| times binomial(|U|,j).
-/

open Finset in
theorem kneser_overlap_erased_density (U : Finset ℕ) {w j d : ℕ}
    (hw : w ∈ U) (hd : j+d < U.card)
    (X Y : Finset (Finset ℕ)) (hx : X ⊆ U.powersetCard j)
    (hy : ∀ A ∈ X, ∀ T ∈ (U.erase w).powersetCard d, Disjoint A T → T ∈ Y) :
    X.card * (U.card-1).choose d ≤ Y.card * U.card.choose j := by
  let V := U.erase w
  let X₀ := X.filter fun A => w ∉ A
  let X₁ := X.filter fun A => w ∈ A
  have vs : V.card = U.card-1 := card_erase_of_mem hw
  have sum : X₀.card + X₁.card = X.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (s := X) (fun A => w ∈ A)
  have zer : X₀.card * V.card.choose d ≤ Y.card * V.card.choose j := by
    refine kneser_overlap_disjoint_density V (by omega) _ _ ?_
      (fun A h => hy A (mem_filter.mp h).1)
    intro A h
    obtain ⟨a,z⟩ := mem_filter.mp h
    obtain ⟨u,c⟩ := mem_powersetCard.mp (hx a)
    exact mem_powersetCard.mpr ⟨fun _ h => mem_erase.mpr ⟨fun e => z (e ▸ h),u h⟩,c⟩
  rw [← vs,← sum,add_mul]
  cases j with
  | zero =>
    have e : X₁ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A h
      obtain ⟨a,z⟩ := mem_filter.mp h
      have := card_pos.mpr ⟨w,z⟩
      have := (mem_powersetCard.mp (hx a)).2
      omega
    simpa [e] using zer
  | succ j =>
    let g (A : Finset ℕ) := A.erase w
    have rest : (X₁.image g).card * V.card.choose d ≤ Y.card * V.card.choose j := by
      apply kneser_overlap_disjoint_density V (by omega)
      · intro A h
        obtain ⟨P,p,rfl⟩ := mem_image.mp h
        obtain ⟨q,z⟩ := mem_filter.mp p
        obtain ⟨u,c⟩ := mem_powersetCard.mp (hx q)
        refine mem_powersetCard.mpr ⟨erase_subset_erase _ u,?_⟩
        unfold g
        rw [card_erase_of_mem z,c,Nat.succ_sub_one]
      intro A h T t q
      obtain ⟨P,p,rfl⟩ := mem_image.mp h
      apply hy P (mem_filter.mp p).1 T t
      apply disjoint_right.mpr
      intro x hT hP
      have ne := (mem_erase.mp ((mem_powersetCard.mp t).1 hT)).1
      exact disjoint_left.mp q (mem_erase.mpr ⟨ne,hP⟩) hT
    have inj : Set.InjOn g X₁ := by
      intro A h B v e
      exact (insert_erase (mem_filter.mp h).2).symm.trans
        ((congrArg (insert w) e).trans (insert_erase (mem_filter.mp v).2))
    rw [card_image_of_injOn inj] at rest
    have ue : U.card = V.card+1 := by omega
    rw [ue,Nat.choose_succ_succ',mul_add,add_comm (Y.card * _)]
    exact Nat.add_le_add zer rest
