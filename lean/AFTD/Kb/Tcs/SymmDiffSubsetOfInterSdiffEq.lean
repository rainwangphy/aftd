import AFTD.Prelude

/-!
# symmDiff_subset_of_inter_sdiff_eq

Topic: combinatorics   Node: 1fc48f65d210

Provenance: helper lemma. arXiv:2612.16887 (A Short Combinatorial Proof of the Eventown Theorem), Section 2

Let X and S be finite sets, and let A, B be subsets of X. If A ∩ (X \ S) = B ∩ (X \ S), then the symmetric difference A ∆ B is a subset of S.
-/

open scoped symmDiff in
/-- If two subsets of X agree on X \ S, their symmetric difference is contained in S. -/
theorem symmDiff_subset_of_inter_sdiff_eq {α : Type*} [DecidableEq α] (X S : Finset α)
    (A B : Finset α) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hEq : A ∩ (X \ S) = B ∩ (X \ S)) :
    symmDiff A B ⊆ S := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  by_contra hxS
  rcases hx with ⟨hA, hnB⟩ | ⟨hB, hnA⟩
  · have hX : x ∈ X := hAX hA
    have hXdiffS : x ∈ X \ S := Finset.mem_sdiff.mpr ⟨hX, hxS⟩
    have hmem : x ∈ A ∩ (X \ S) := Finset.mem_inter.mpr ⟨hA, hXdiffS⟩
    rw [hEq] at hmem
    have hB' : x ∈ B := (Finset.mem_inter.mp hmem).1
    exact hnB hB'
  · have hX : x ∈ X := hBX hB
    have hXdiffS : x ∈ X \ S := Finset.mem_sdiff.mpr ⟨hX, hxS⟩
    have hmem : x ∈ B ∩ (X \ S) := Finset.mem_inter.mpr ⟨hB, hXdiffS⟩
    rw [← hEq] at hmem
    have hA' : x ∈ A := (Finset.mem_inter.mp hmem).1
    exact hnA hA'
