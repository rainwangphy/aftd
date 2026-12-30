import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_two_maximin_zero_failure

Topic: fair_division   Node: 9466b049738a

Provenance: helper lemma. OP-7. Table 3 of arXiv:2002.05119, Section 5. The two-way maximin observation is the boundary test for the positive-values insertion argument in this campaign.

A three-agent partial EFX allocation with seven nonnegatively valued goods leaves just one good unused. Two agents each have at least the smaller value of every disjoint pair of bundles. Nevertheless no complete EFX assignment preserves all three starting utilities. Thus even the unrestricted two-way maximin upper bound on all but one starting utility does not suffice if zero-valued goods are allowed.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace EfxTable
open Finset
abbrev Slots := Fin 3 → Finset (Fin 7)
def v : Fin 3 → Fin 7 → ℕ := ![![8,2,12,2,0,17,1],![5,0,9,4,10,0,3],![0,0,0,0,9,10,2]]
def a (i : Fin 3) (S : Finset (Fin 7)) := ∑ g ∈ S, v i g
def Y0 : Slots := ![{1,2,3},{0,4},{5}]
def Out (Y : Slots) : Prop := ∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j
def Sat (Y : Slots) (i : Fin 3) : Prop := ∀ j, i ≠ j → ∀ g ∈ Y j,
    a i ((Y j).erase g) ≤ a i (Y i)

lemma mono (i : Fin 3) {S T : Finset (Fin 7)} (h : S ⊆ T) : a i S ≤ a i T :=
  sum_le_sum_of_subset h

lemma below {i : Fin 3} {S : Finset (Fin 7)} {b : ℕ} (T : Finset (Fin 7))
    (bound : a i (univ \ T) ≤ b) (h : ∀ g ∈ T, g ∉ S) : a i S ≤ b :=
  (mono i (S:=S) (T:=univ \ T) (fun g hg =>
    mem_sdiff.mpr ⟨mem_univ _,fun h' => h g h' hg⟩)).trans bound

lemma cover {i : Fin 3} {S : Finset (Fin 7)} {b : ℕ} (T : Finset (Fin 7))
    (bound : a i (univ \ T) < b) (hb : b ≤ a i S)
    (x : Fin 7) (h : ∀ g ∈ T, g ≠ x → g ∉ S) : x ∈ S := by
  by_contra hx
  apply (not_lt_of_ge hb)
  apply lt_of_le_of_lt _ bound
  apply below T le_rfl
  intro g hg
  by_cases e : g = x
  · exact e.symm ▸ hx
  exact h g hg e

lemma demand {Y : Slots} {i : Fin 3} (hi : Sat Y i) (j : Fin 3) {g : Fin 7} (hij : i ≠ j)
    (hg : g ∈ Y j) (T : Finset (Fin 7)) (h : T ⊆ (Y j).erase g)
    {b : ℕ} (hp : b ≤ a i T) : b ≤ a i (Y i) :=
  hp.trans ((mono i h).trans (hi j hij g hg))


lemma impossible (Y : Slots) (out : Out Y) (sat : ∀ i, Sat Y i)
    (floor : ∀ i, a i (Y0 i) ≤ a i (Y i)) (hall : ∃ i, 6 ∈ Y i) : False := by
  have lo0 : 16 ≤ a 0 (Y 0) := floor 0
  have lo1 : 15 ≤ a 1 (Y 1) := floor 1
  have lo2 : 10 ≤ a 2 (Y 2) := floor 2
  have s0 := sat 0
  have s1 := sat 1
  have s2 := sat 2
  have c5 : 5 ∈ Y 2 := by
    by_contra hn
    have c4 := cover {4,5} (by decide) lo2 4 (by simp [hn])
    have c6 := cover {6,5} (by decide) lo2 6 (by simp [hn])
    have b4 := out 2 1 (by decide) 4 c4
    have b6 := out 2 1 (by decide) 6 c6
    have b0 := cover {0,4,6} (by decide) lo1 0 (by simp [b4,b6])
    have b2 := cover {2,4,6} (by decide) lo1 2 (by simp [b4,b6])
    have b3 := cover {3,4,6} (by decide) lo1 3 (by simp [b4,b6])
    have h : a 0 (Y 0) ≤ 19 := below {0,2,3,4,6} (by decide) (by
      simp [out 1 0 (by decide) 0 b0,out 1 0 (by decide) 2 b2,
        out 1 0 (by decide) 3 b3,out 2 0 (by decide) 4 c4,out 2 0 (by decide) 6 c6])
    have l : 20 ≤ a 0 (Y 0) := demand s0 1 (by decide) b3 {0,2}
      (by simp [insert_subset_iff,b0,b2]) (by decide)
    exact (by decide : ¬ 20 ≤ 19) (l.trans h)
  have a5 := out 2 0 (by decide) 5 c5
  have b5 := out 2 1 (by decide) 5 c5
  have a2 := cover {2,5} (by decide) lo0 2 (by simp [a5])
  have b2 := out 0 1 (by decide) 2 a2
  have b4 := cover {4,2,5} (by decide) lo1 4 (by simp [b2,b5])
  have c4 := out 1 2 (by decide) 4 b4
  have a4 := out 1 0 (by decide) 4 b4
  have bad : 6 ∈ Y 1 → ∀ g ∈ Y 1, g ≠ 4 → g ≠ 6 → False := by
    intro b6 g hg h4 h6
    have h : a 2 (Y 2) ≤ 10 := below {4,6} (by decide) (by
      simp [c4,out 1 2 (by decide) 6 b6])
    have l : 11 ≤ a 2 (Y 2) := demand s2 1 (by decide) hg {4,6}
      (by simp [insert_subset_iff,b4,b6,Ne.symm h4,Ne.symm h6]) (by decide)
    exact (by decide : ¬ 11 ≤ 10) (l.trans h)
  have b0 : 0 ∈ Y 1 := by
    by_contra hn
    have b6 := cover {6,0,2,5} (by decide) lo1 6 (by simp [hn,b2,b5])
    have b3 := cover {3,0,2,5} (by decide) lo1 3 (by simp [hn,b2,b5])
    exact bad b6 3 b3 (by decide) (by decide)
  have a0 := out 1 0 (by decide) 0 b0
  have a1 := cover {1,0,4,5} (by decide) lo0 1 (by simp [a0,a4,a5])
  have a3 := cover {3,0,4,5} (by decide) lo0 3 (by simp [a0,a4,a5])
  have small : 6 ∉ Y 0 → a 0 (Y 0) ≤ 16 := by
    intro hn
    exact below {0,4,5,6} (by decide) (by simp [a0,a4,a5,hn])
  have no6 : ∀ i, 6 ∉ Y i := by
    intro i hi
    fin_cases i
    · have b : a 1 (Y 1) ≤ 15 := below {1,2,3,5,6} (by decide) (by
        simp [b2,b5,out 0 1 (by decide) 1 a1,out 0 1 (by decide) 3 a3,
          out 0 1 (by decide) 6 hi])
      have l : 16 ≤ a 1 (Y 1) := demand s1 0 (by decide) a1 {2,3,6}
        (by change 6 ∈ Y 0 at hi; simp [insert_subset_iff,a2,a3,hi]) (by decide)
      exact (by decide : ¬ 16 ≤ 15) (l.trans b)
    · exact bad hi 0 b0 (by decide) (by decide)
    · have l : 17 ≤ a 0 (Y 0) := demand s0 2 (by decide) hi {5} (by simp [c5]) (by decide)
      exact (by decide : ¬ 17 ≤ 16) (l.trans (small (out 2 0 (by decide) 6 hi)))

  obtain ⟨i,hi⟩ := hall
  exact no6 i hi

noncomputable def u (i : Fin 3) (g : Fin 7) : ℝ := v i g
lemma val (i : Fin 3) (S : Finset (Fin 7)) : additive_valuation (u i) S = (a i S : ℝ) := by
  simp [additive_valuation,u,a]
end EfxTable
open EfxTable Finset

theorem efx_two_maximin_zero_failure :
    ∃ (u : Fin 3 → Fin 7 → ℝ) (X : Fin 3 → Finset (Fin 7)),
      (∀ i g, 0 ≤ u i g) ∧ is_partial_allocation X ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
         additive_valuation (u i) (X i)) ∧
      (∀ i, i ≠ 0 → ∀ A B, Disjoint A B →
         min (additive_valuation (u i) A) (additive_valuation (u i) B) ≤
           additive_valuation (u i) (X i)) ∧
      ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i) := by
  refine ⟨u,Y0,fun i g => Nat.cast_nonneg _,?_,⟨6,?_⟩,?_,?_,?_⟩
  · unfold is_partial_allocation; decide
  · decide
  · have h : ∀ i j, i ≠ j → ∀ g ∈ Y0 j, a i ((Y0 j).erase g) ≤ a i (Y0 i) := by decide
    intro i j ne g hg
    rw [EfxTable.val,EfxTable.val,Nat.cast_le]
    exact h i j ne g hg
  · intro i hi A B dis
    rw [EfxTable.val,EfxTable.val,EfxTable.val]
    have tot : a i univ = 2 * a i (Y0 i) + 1 :=
      (by decide : ∀ j, j ≠ 0 → a j univ = 2 * a j (Y0 j) + 1) i hi
    have le : a i A + a i B ≤ 2 * a i (Y0 i) + 1 := by
      rw [← tot]
      unfold EfxTable.a
      rw [← sum_union dis]
      exact sum_le_sum_of_subset (subset_univ _)
    rw [min_le_iff,Nat.cast_le,Nat.cast_le]
    omega
  rintro ⟨σ,h,ir⟩
  apply impossible (bundle_of σ) _ _ _ ⟨σ 6,by simp [bundle_of]⟩
  · intro i j ne g hi hj
    simp only [bundle_of,Finset.mem_filter] at hi hj
    exact ne (hi.2.symm.trans hj.2)
  · intro i j ne g hg
    have hh := h i j ne g hg
    rw [EfxTable.val,EfxTable.val,Nat.cast_le] at hh
    exact hh
  intro i
  have hh := ir i
  rw [EfxTable.val,EfxTable.val,Nat.cast_le] at hh
  exact hh
