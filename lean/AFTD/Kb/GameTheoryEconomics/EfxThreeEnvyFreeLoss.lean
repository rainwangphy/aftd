import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_three_envy_free_loss

Topic: fair_division   Node: 53ec3ab132d5

Provenance: original. Related work: OP-7, IN-3602. Sharpness question on the number of common reference bundles in arXiv:2612.45371 Theorem 11. Contrast the partial EFX controls in arXiv:2002.05119 Tables 3 and 4, which have an ordinary envy edge.

There exist strictly positive additive valuations for three agents on eight goods and a partial allocation with exactly one unused good in which each agent strictly prefers her bundle to each other bundle. No complete EFX assignment gives every agent at least her starting utility.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

namespace EfxThreeLoss
open Finset

abbrev Slots := Fin 3 → Finset (Fin 8)

-- The columns are u, v, a, b, z, x, y, h.
def v : Fin 3 → Fin 8 → ℕ :=
  ![![100,0,25,25,25,1,0,110],
    ![0,100,25,25,25,0,1,110],
    ![5,5,3,3,3,0,0,0]]

def a (i : Fin 3) (S : Finset (Fin 8)) : ℕ := ∑ g ∈ S, v i g
def initial : Slots := ![{0,5},{1,6},{2,3,4}]

def Out (Y : Slots) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j

def Sat (Y : Slots) (i : Fin 3) : Prop :=
  ∀ j, i ≠ j → ∀ g ∈ Y j, a i ((Y j).erase g) ≤ a i (Y i)

lemma mono (i : Fin 3) {S T : Finset (Fin 8)} (h : S ⊆ T) : a i S ≤ a i T :=
  sum_le_sum_of_subset h

lemma below {i : Fin 3} {S : Finset (Fin 8)} {b : ℕ} (T : Finset (Fin 8))
    (bound : a i (univ \ T) ≤ b) (h : ∀ g ∈ T, g ∉ S) : a i S ≤ b :=
  (mono i (S := S) (T := univ \ T) (fun g hg =>
    mem_sdiff.mpr ⟨mem_univ _, fun h' => h g h' hg⟩)).trans bound

lemma cover {i : Fin 3} {S : Finset (Fin 8)} {b : ℕ} (T : Finset (Fin 8))
    (bound : a i (univ \ T) < b) (hb : b ≤ a i S)
    (x : Fin 8) (h : ∀ g ∈ T, g ≠ x → g ∉ S) : x ∈ S := by
  by_contra hx
  apply not_lt_of_ge hb
  apply lt_of_le_of_lt _ bound
  apply below T le_rfl
  intro g hg
  by_cases e : g = x
  · exact e.symm ▸ hx
  exact h g hg e

lemma demand {Y : Slots} {i : Fin 3} (hi : Sat Y i) (j : Fin 3) {g : Fin 8}
    (hij : i ≠ j) (hg : g ∈ Y j) (T : Finset (Fin 8)) (h : T ⊆ (Y j).erase g)
    {b : ℕ} (hp : b ≤ a i T) : b ≤ a i (Y i) :=
  hp.trans ((mono i h).trans (hi j hij g hg))

-- With at most one of u,v, the third agent needs two of a,b,z.
lemma two_common {S : Finset (Fin 8)} (lo : 9 ≤ a 2 S)
    (miss : 0 ∉ S ∨ 1 ∉ S) :
    (2 ∈ S ∧ 3 ∈ S) ∨ (2 ∈ S ∧ 4 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S) := by
  by_cases h2 : 2 ∈ S
  · by_cases h3 : 3 ∈ S
    · exact Or.inl ⟨h2,h3⟩
    refine Or.inr (Or.inl ⟨h2,?_⟩)
    rcases miss with h0 | h1
    · exact cover {0,3,4} (by decide) lo 4 (by simp [h0,h3])
    · exact cover {1,3,4} (by decide) lo 4 (by simp [h1,h3])
  refine Or.inr (Or.inr ?_)
  rcases miss with h0 | h1
  · exact ⟨cover {0,2,3} (by decide) lo 3 (by simp [h0,h2]),
      cover {0,2,4} (by decide) lo 4 (by simp [h0,h2])⟩
  · exact ⟨cover {1,2,3} (by decide) lo 3 (by simp [h1,h2]),
      cover {1,2,4} (by decide) lo 4 (by simp [h1,h2])⟩

-- If agent 2 holds the main good of i, a deletion leaves value 125 to i.
-- Agent i must take h and the last common good, preventing j from covering h.
lemma main_good {Y : Slots} (out : Out Y) (sat : ∀ i, Sat Y i)
    (i j : Fin 3) (u : Fin 8) (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
    (hu3 : u ≠ 3) (hu4 : u ≠ 4)
    (large2 : 125 ≤ a i {u,2}) (large3 : 125 ≤ a i {u,3})
    (small : a i (univ \ {u,2,3,4}) < 125)
    (high : 110 ≤ a j {7}) (low : a j (univ \ {2,3,4,7}) ≤ 101)
    (pairs : (2 ∈ Y 2 ∧ 3 ∈ Y 2) ∨ (2 ∈ Y 2 ∧ 4 ∈ Y 2) ∨
      (3 ∈ Y 2 ∧ 4 ∈ Y 2))
    (hu : u ∈ Y 2) (h7 : 7 ∈ Y i) : False := by
  have nu := out 2 i hi.symm u hu
  have big : 125 ≤ a i (Y i) := by
    rcases pairs with ⟨h2,h3⟩ | ⟨h2,h4⟩ | ⟨h3,h4⟩
    · exact demand (sat i) 2 hi h3 {u,2}
        (by simp [insert_subset_iff,hu,h2,hu3]) large2
    · exact demand (sat i) 2 hi h4 {u,2}
        (by simp [insert_subset_iff,hu,h2,hu4]) large2
    · exact demand (sat i) 2 hi h4 {u,3}
        (by simp [insert_subset_iff,hu,h3,hu4]) large3
  have clash (x : Fin 8) (hx : x ≠ 7) (hx' : x ∈ Y i)
      (n2 : 2 ∉ Y j) (n3 : 3 ∉ Y j) (n4 : 4 ∉ Y j) : False := by
    have l : 110 ≤ a j (Y j) := demand (sat j) i hij.symm hx' {7}
      (by simp [h7,Ne.symm hx]) high
    have r : a j (Y j) ≤ 101 := below {2,3,4,7} low
      (by simp [n2,n3,n4,out i j hij 7 h7])
    exact (by decide : ¬ 110 ≤ 101) (l.trans r)
  rcases pairs with ⟨h2,h3⟩ | ⟨h2,h4⟩ | ⟨h3,h4⟩
  · have h4 := cover {u,2,3,4} small big 4 (by
      simp [nu,out 2 i hi.symm 2 h2,out 2 i hi.symm 3 h3])
    exact clash 4 (by decide) h4 (out 2 j hj.symm 2 h2)
      (out 2 j hj.symm 3 h3) (out i j hij 4 h4)
  · have h3 := cover {u,2,3,4} small big 3 (by
      simp [nu,out 2 i hi.symm 2 h2,out 2 i hi.symm 4 h4])
    exact clash 3 (by decide) h3 (out 2 j hj.symm 2 h2)
      (out i j hij 3 h3) (out 2 j hj.symm 4 h4)
  · have h2 := cover {u,2,3,4} small big 2 (by
      simp [nu,out 2 i hi.symm 3 h3,out 2 i hi.symm 4 h4])
    exact clash 2 (by decide) h2 (out i j hij 2 h2)
      (out 2 j hj.symm 3 h3) (out 2 j hj.symm 4 h4)

lemma alone {Y : Slots} {i j : Fin 3} (s : Sat Y i) (ne : i ≠ j) (h7 : 7 ∈ Y j)
    (high : 110 ≤ a i {7}) (low : a i (Y i) ≤ 101)
    (x : Fin 8) (hx : x ≠ 7) : x ∉ Y j := by
  intro hg
  have h : 110 ≤ a i (Y i) := demand s j ne hg {7} (by simp [h7,Ne.symm hx]) high
  exact (by decide : ¬ 110 ≤ 101) (h.trans low)

lemma impossible (Y : Slots) (out : Out Y) (sat : ∀ i, Sat Y i)
    (floor : ∀ i, a i (initial i) ≤ a i (Y i))
    (full : ∀ g, g ∈ Y 0 ∨ g ∈ Y 1 ∨ g ∈ Y 2) : False := by
  have lo0 : 101 ≤ a 0 (Y 0) := floor 0
  have lo1 : 101 ≤ a 1 (Y 1) := floor 1
  have lo2 : 9 ≤ a 2 (Y 2) := floor 2
  have need0 (h : 0 ∉ Y 0) : 7 ∈ Y 0 :=
    cover {0,7} (by decide) lo0 7 (by simp [h])
  have need1 (h : 1 ∉ Y 1) : 7 ∈ Y 1 :=
    cover {1,7} (by decide) lo1 7 (by simp [h])
  have miss : 0 ∉ Y 2 ∨ 1 ∉ Y 2 := by
    by_cases h0 : 0 ∈ Y 2
    · right
      intro h1
      exact out 0 1 (by decide) 7 (need0 (out 2 0 (by decide) 0 h0))
        (need1 (out 2 1 (by decide) 1 h1))
    exact Or.inl h0
  have pairs := two_common lo2 miss
  have n0 : 0 ∉ Y 2 := by
    intro hu
    exact main_good out sat 0 1 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs hu (need0 (out 2 0 (by decide) 0 hu))
  have n1 : 1 ∉ Y 2 := by
    intro hv
    exact main_good out sat 1 0 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs hv (need1 (out 2 1 (by decide) 1 hv))
  -- All three common goods must be together, so the holder of h is alone.
  have c2 := cover {0,1,2} (by decide) lo2 2 (by simp [n0,n1])
  have c3 := cover {0,1,3} (by decide) lo2 3 (by simp [n0,n1])
  have c4 := cover {0,1,4} (by decide) lo2 4 (by simp [n0,n1])
  have up2 : a 2 (Y 2) ≤ 9 := below {0,1} (by decide) (by simp [n0,n1])
  have a2 := out 2 0 (by decide) 2 c2
  have a3 := out 2 0 (by decide) 3 c3
  have a4 := out 2 0 (by decide) 4 c4
  have b2 := out 2 1 (by decide) 2 c2
  have b3 := out 2 1 (by decide) 3 c3
  have b4 := out 2 1 (by decide) 4 c4
  have up0 (h : 7 ∉ Y 0) : a 0 (Y 0) ≤ 101 :=
    below {2,3,4,7} (by decide) (by simp [a2,a3,a4,h])
  have up1 (h : 7 ∉ Y 1) : a 1 (Y 1) ≤ 101 :=
    below {2,3,4,7} (by decide) (by simp [b2,b3,b4,h])
  rcases full 7 with a7 | b7 | c7
  · have b7 := out 0 1 (by decide) 7 a7
    have a0 := alone (sat 1) (by decide) a7 (by decide) (up1 b7) 0 (by decide)
    have b0 : 0 ∈ Y 1 := ((full 0).resolve_left a0).resolve_right n0
    have b1 := cover {1,2,3,4,7} (by decide) lo1 1 (by simp [b2,b3,b4,b7])
    have b6 := cover {2,3,4,6,7} (by decide) lo1 6 (by simp [b2,b3,b4,b7])
    have l : 10 ≤ a 2 (Y 2) := demand (sat 2) 1 (by decide) b6 {0,1}
      (by simp [insert_subset_iff,b0,b1]) (by decide)
    exact (by decide : ¬ 10 ≤ 9) (l.trans up2)
  · have a7 := out 1 0 (by decide) 7 b7
    have b1 := alone (sat 0) (by decide) b7 (by decide) (up0 a7) 1 (by decide)
    have a1 : 1 ∈ Y 0 := (full 1).resolve_right (fun h => n1 (h.resolve_left b1))
    have a0 := cover {0,2,3,4,7} (by decide) lo0 0 (by simp [a2,a3,a4,a7])
    have a5 := cover {2,3,4,5,7} (by decide) lo0 5 (by simp [a2,a3,a4,a7])
    have l : 10 ≤ a 2 (Y 2) := demand (sat 2) 0 (by decide) a5 {0,1}
      (by simp [insert_subset_iff,a0,a1]) (by decide)
    exact (by decide : ¬ 10 ≤ 9) (l.trans up2)
  · have a7 := out 2 0 (by decide) 7 c7
    exact alone (sat 0) (by decide) c7 (by decide) (up0 a7) 2 (by decide) c2

-- The positive perturbation contributes at most eight to any bundle.
def w (i : Fin 3) (g : Fin 8) : ℕ := 12 * v i g + 1
def t (i : Fin 3) (S : Finset (Fin 8)) : ℕ := ∑ g ∈ S, w i g
def extra (S : Finset (Fin 8)) : ℕ := ∑ _g ∈ S, (1 : ℕ)
noncomputable def u (i : Fin 3) (g : Fin 8) : ℝ := w i g

lemma val (i : Fin 3) (S : Finset (Fin 8)) :
    additive_valuation (u i) S = (t i S : ℝ) := by
  simp [additive_valuation,u,t]

lemma form (i : Fin 3) (S : Finset (Fin 8)) : t i S = 12 * a i S + extra S := by
  simp only [t,w,a,extra,sum_add_distrib,mul_sum]

lemma bound (S : Finset (Fin 8)) : extra S < 12 :=
  lt_of_le_of_lt (show extra S ≤ extra univ from sum_le_sum_of_subset (subset_univ S))
    (by decide)

lemma lower (i : Fin 3) {S T : Finset (Fin 8)}
    (h : additive_valuation (u i) S ≤ additive_valuation (u i) T) : a i S ≤ a i T := by
  rw [val,val] at h
  have h' : t i S ≤ t i T := by exact_mod_cast h
  rw [form,form] at h'
  have := bound T
  omega

end EfxThreeLoss
open EfxThreeLoss Finset

theorem efx_three_envy_free_loss :
    ∃ (u : Fin 3 → Fin 8 → ℝ) (X : Fin 3 → Finset (Fin 8)),
      (∀ i g, 0 < u i g) ∧ is_partial_allocation X ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) ∧
      ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i) := by
  refine ⟨u,initial,?_,?_,⟨7,?_⟩,?_,?_⟩
  · intro i g
    change (0 : ℝ) < (w i g : ℝ)
    exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · unfold is_partial_allocation
    decide
  · decide
  · have h : ∀ i j, i ≠ j → t i (initial j) < t i (initial i) := by decide
    intro i j ne
    rw [EfxThreeLoss.val,EfxThreeLoss.val,Nat.cast_lt]
    exact h i j ne
  rintro ⟨σ,he,hir⟩
  apply impossible (bundle_of σ)
  · intro i j ne g hi hj
    simp only [bundle_of,Finset.mem_filter] at hi hj
    exact ne (hi.2.symm.trans hj.2)
  · intro i j ne g hg
    exact lower i (he i j ne g hg)
  · intro i
    exact lower i (hir i)
  · intro g
    have own : g ∈ bundle_of σ (σ g) := by simp [bundle_of]
    have agents : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
    rcases agents (σ g) with h | h | h
    · exact Or.inl (h ▸ own)
    · exact Or.inr (Or.inl (h ▸ own))
    · exact Or.inr (Or.inr (h ▸ own))
