import AFTD.Prelude
import AFTD.Kb.Tcs.SunflowerBound
import AFTD.Kb.Tcs.IsSunflower

/-!
# ulam_index_sunflower

Topic: combinatorics   Node: 930c158a209f

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

For any natural r and any natural m ≥ 2 there exists N such that given a finite set I of at least N labels with sets Z i of size at most r containing i, at least m indices form a sunflower of these sets, with a core of size at most r avoiding the selected indices.
-/

set_option maxHeartbeats 1150000

theorem ulam_index_sunflower (r m : ℕ) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ {α : Type} [DecidableEq α] (I : Finset α) (Z : α → Finset α),
      N ≤ I.card → (∀ i ∈ I, i ∈ Z i ∧ (Z i).card ≤ r) →
      ∃ J ⊆ I, m ≤ J.card ∧ ∃ C : Finset α, C.card ≤ r ∧
        (∀ i ∈ J, C ⊆ Z i ∧ i ∉ C) ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Z i ∩ Z j = C := by
  refine ⟨(r + 1).factorial * (m + r - 1) ^ (r + 1) + 1, ?_⟩
  intro α inst I Z hI hZ
  let P : α → Finset (α ⊕ (α ⊕ ℕ)) := fun i =>
    (Z i).disjSum (({i} : Finset α).disjSum (Finset.range (r - (Z i).card)))
  have hinj : Function.Injective P := by
    intro i j hij
    simp only [P, Finset.disjSum_inj, Finset.singleton_inj] at hij
    exact hij.2.1
  have hunif : ∀ A ∈ I.image P, A.card = r + 1 := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    have h := (hZ i hi).2
    simp only [P, Finset.card_disjSum, Finset.card_singleton, Finset.card_range]
    omega
  have hsize : (r + 1).factorial * (m + r - 1) ^ (r + 1) < (I.image P).card := by
    rw [Finset.card_image_of_injective I hinj]
    exact hI
  obtain ⟨G, hGI, hG, K, hK⟩ :=
    sunflower_bound (m := m + r) (by omega) (I.image P) hunif hsize
  let L := I.filter (fun i => P i ∈ G)
  have hGL : G ⊆ L.image P := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hGI hA)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hA⟩, rfl⟩
  have hL : m + r ≤ L.card := by
    rw [← hG]
    exact (Finset.card_le_card hGL).trans Finset.card_image_le
  have hsub : ∀ i ∈ L, K.toLeft ⊆ Z i := by
    intro i hi
    have h := hK.1 (P i) (Finset.mem_filter.mp hi).2
    simpa only [P, Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft h
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have hC : K.toLeft.card ≤ r :=
    (Finset.card_le_card (hsub i₀ hi₀)).trans (hZ i₀ (Finset.mem_filter.mp hi₀).1).2
  refine ⟨L \ K.toLeft, ?_, ?_, K.toLeft, hC, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
  · exact le_trans (by omega : m ≤ L.card - K.toLeft.card) (Finset.le_card_sdiff _ _)
  · intro i hi
    exact ⟨hsub i (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  · intro i hi j hj hij
    have hiG : P i ∈ G := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hjG : P j ∈ G := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    have heq := hK.2 (P i) hiG (P j) hjG (fun e => hij (hinj e))
    simpa only [Finset.toLeft_inter, P, Finset.toLeft_disjSum] using
      congrArg Finset.toLeft heq
