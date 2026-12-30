import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsNatCastIff
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_three_witness_completion_failure

Topic: fair_division   Node: 4777fd4cb475

Provenance: original. Related work: OP-7, conditions stage. Compare arXiv:2612.45371 Theorem 9(i) for three agents and Proposition 6(i) for two seated helpers. The construction adapts arXiv:2002.05119, Table 3, and the two additional goods of the earlier AFTD four-agent campaign. Only the lower-dimensional assertions are in the former paper.

There is a four-agent instance on nine goods with strictly positive additive item values and distinct subset sums in each row. There are pairwise disjoint starting bundles X indexed by agents 0 through 3, leaving exactly one good unassigned. Every agent strictly prefers her starting bundle to every other bundle after any single deletion. The only strict envy edge is 0 to 2. Each i other than 3 strictly prefers her own bundle to X(3) and strictly prefers X(3) to any deletion from any X(j) for j different from i and 3. For some deletion from X(3), agent 3 values the remainder above the entire complement of X(3). A complete EFX allocation exists, but in every complete EFX allocation agent 3 gets strictly less than her starting utility.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace EfxGate
open Finset
abbrev Slots := Fin 4 → Finset (Fin 9)
def v : Fin 4 → Fin 9 → ℕ :=
  ![![81,21,121,21,1,171,11,161,1],
    ![51,1,91,41,101,1,31,150,1],
    ![1,1,1,1,91,101,21,99,1],
    ![1,1,1,1,1,1,1,8,8]]
def a (i : Fin 4) (S : Finset (Fin 9)) := ∑ g ∈ S, v i g
def Y0 : Slots := ![{1,2,3},{0,4},{5},{7,8}]
def Out (Y : Slots) : Prop := ∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j
def Sat (Y : Slots) (i : Fin 4) : Prop := ∀ j, i ≠ j → ∀ g ∈ Y j,
    a i ((Y j).erase g) ≤ a i (Y i)

lemma mono (i : Fin 4) {S T : Finset (Fin 9)} (h : S ⊆ T) : a i S ≤ a i T :=
  sum_le_sum_of_subset h

lemma below {i : Fin 4} {S : Finset (Fin 9)} {b : ℕ} (T : Finset (Fin 9))
    (bound : a i (univ \ T) ≤ b) (h : ∀ g ∈ T, g ∉ S) : a i S ≤ b :=
  (mono i (S:=S) (T:=univ \ T) (fun g hg =>
    mem_sdiff.mpr ⟨mem_univ _,fun h' => h g h' hg⟩)).trans bound

lemma cover {i : Fin 4} {S : Finset (Fin 9)} {b : ℕ} (T : Finset (Fin 9))
    (bound : a i (univ \ T) < b) (hb : b ≤ a i S)
    (x : Fin 9) (h : ∀ g ∈ T, g ≠ x → g ∉ S) : x ∈ S := by
  by_contra hx
  apply (not_lt_of_ge hb)
  apply lt_of_le_of_lt _ bound
  apply below T le_rfl
  intro g hg
  by_cases e : g = x
  · exact e.symm ▸ hx
  exact h g hg e

lemma demand {Y : Slots} {i : Fin 4} (hi : Sat Y i) (j : Fin 4) {g : Fin 9} (hij : i ≠ j)
    (hg : g ∈ Y j) (T : Finset (Fin 9)) (h : T ⊆ (Y j).erase g)
    {b : ℕ} (hp : b ≤ a i T) : b ≤ a i (Y i) :=
  hp.trans ((mono i h).trans (hi j hij g hg))

lemma force {S : Finset (Fin 9)} (h : 16 ≤ a 3 S) : 7 ∈ S ∧ 8 ∈ S := by
  exact ⟨cover {7} (by decide) h 7 (by simp),cover {8} (by decide) h 8 (by simp)⟩

lemma rigid (Y : Slots) (out : Out Y)
    (h7 : 7 ∈ Y 3) (h8 : 8 ∈ Y 3)
    (s0 : Sat Y 0) (s1 : Sat Y 1) (s2 : Sat Y 2) : Y = Y0 := by
  have lo0 : 161 ≤ a 0 (Y 0) := demand s0 3 (by decide) h8 {7} (by simp [h7]) (by decide)
  have lo1 : 150 ≤ a 1 (Y 1) := demand s1 3 (by decide) h8 {7} (by simp [h7]) (by decide)
  have lo2 : 99 ≤ a 2 (Y 2) := demand s2 3 (by decide) h8 {7} (by simp [h7]) (by decide)
  have a7 := out 3 0 (by decide) 7 h7
  have a8 := out 3 0 (by decide) 8 h8
  have b7 := out 3 1 (by decide) 7 h7
  have b8 := out 3 1 (by decide) 8 h8
  have c7 := out 3 2 (by decide) 7 h7
  have c8 := out 3 2 (by decide) 8 h8
  have c5 : 5 ∈ Y 2 := by
    by_contra hn
    have c4 := cover {4,5,7,8} (by decide) lo2 4 (by simp [hn,c7,c8])
    have c6 := cover {6,5,7,8} (by decide) lo2 6 (by simp [hn,c7,c8])
    have b4 := out 2 1 (by decide) 4 c4
    have b6 := out 2 1 (by decide) 6 c6
    have b0 := cover {0,4,6,7,8} (by decide) lo1 0 (by simp [b4,b6,b7,b8])
    have b2 := cover {2,4,6,7,8} (by decide) lo1 2 (by simp [b4,b6,b7,b8])
    have b3 := cover {3,4,6,7,8} (by decide) lo1 3 (by simp [b4,b6,b7,b8])
    have h : a 0 (Y 0) ≤ 192 := below {0,2,3,4,6,7,8} (by decide) (by
      simp [a7,a8,out 1 0 (by decide) 0 b0,out 1 0 (by decide) 2 b2,
        out 1 0 (by decide) 3 b3,out 2 0 (by decide) 4 c4,out 2 0 (by decide) 6 c6])
    have l : 202 ≤ a 0 (Y 0) := demand s0 1 (by decide) b3 {0,2}
      (by simp [insert_subset_iff,b0,b2]) (by decide)
    exact (by decide : ¬ 202 ≤ 192) (l.trans h)
  have a5 := out 2 0 (by decide) 5 c5
  have b5 := out 2 1 (by decide) 5 c5
  have a2 := cover {2,5,7,8} (by decide) lo0 2 (by simp [a5,a7,a8])
  have b2 := out 0 1 (by decide) 2 a2
  have b4 := cover {4,2,5,7,8} (by decide) lo1 4 (by simp [b2,b5,b7,b8])
  have c4 := out 1 2 (by decide) 4 b4
  have a4 := out 1 0 (by decide) 4 b4
  have bad : 6 ∈ Y 1 → ∀ g ∈ Y 1, g ≠ 4 → g ≠ 6 → False := by
    intro b6 g hg h4 h6
    have h : a 2 (Y 2) ≤ 105 := below {4,6,7,8} (by decide) (by
      simp [c4,c7,c8,out 1 2 (by decide) 6 b6])
    have l : 112 ≤ a 2 (Y 2) := demand s2 1 (by decide) hg {4,6}
      (by simp [insert_subset_iff,b4,b6,Ne.symm h4,Ne.symm h6]) (by decide)
    exact (by decide : ¬ 112 ≤ 105) (l.trans h)
  have b0 : 0 ∈ Y 1 := by
    by_contra hn
    have b6 := cover {6,0,2,5,7,8} (by decide) lo1 6 (by simp [hn,b2,b5,b7,b8])
    have b3 := cover {3,0,2,5,7,8} (by decide) lo1 3 (by simp [hn,b2,b5,b7,b8])
    exact bad b6 3 b3 (by decide) (by decide)
  have a0 := out 1 0 (by decide) 0 b0
  have a1 := cover {1,0,4,5,7,8} (by decide) lo0 1 (by simp [a0,a4,a5,a7,a8])
  have a3 := cover {3,0,4,5,7,8} (by decide) lo0 3 (by simp [a0,a4,a5,a7,a8])
  have small : 6 ∉ Y 0 → a 0 (Y 0) ≤ 163 := by
    intro hn
    exact below {0,4,5,6,7,8} (by decide) (by simp [a0,a4,a5,hn,a7,a8])
  have no6 : ∀ i, 6 ∉ Y i := by
    intro i hi
    fin_cases i
    · have b : a 1 (Y 1) ≤ 152 := below {1,2,3,5,6,7,8} (by decide) (by
        simp [b2,b5,b7,b8,out 0 1 (by decide) 1 a1,out 0 1 (by decide) 3 a3,
          out 0 1 (by decide) 6 hi])
      have l : 163 ≤ a 1 (Y 1) := demand s1 0 (by decide) a1 {2,3,6}
        (by change 6 ∈ Y 0 at hi; simp [insert_subset_iff,a2,a3,hi]) (by decide)
      exact (by decide : ¬ 163 ≤ 152) (l.trans b)
    · exact bad hi 0 b0 (by decide) (by decide)
    · have l : 171 ≤ a 0 (Y 0) := demand s0 2 (by decide) hi {5} (by simp [c5]) (by decide)
      exact (by decide : ¬ 171 ≤ 163) (l.trans (small (out 2 0 (by decide) 6 hi)))
    · have l : 172 ≤ a 0 (Y 0) := demand s0 3 (by decide) h8 {6,7}
        (by change 6 ∈ Y 3 at hi; simp [insert_subset_iff,hi,h7]) (by decide)
      exact (by decide : ¬ 172 ≤ 163) (l.trans (small (out 3 0 (by decide) 6 hi)))
  have sub : ∀ j, Y0 j ⊆ Y j := by
    intro j
    fin_cases j <;> norm_num [Y0,insert_subset_iff,a1,a2,a3,b0,b4,c5,h7,h8]
    · exact c5
    · exact ⟨h7,h8⟩
  have all : ∀ g : Fin 9, g ≠ 6 → ∃ j, g ∈ Y0 j := by decide
  funext i
  apply Subset.antisymm _ (sub i)
  intro g hg
  obtain ⟨j,hj⟩ := all g (by rintro rfl; exact no6 _ hg)
  by_cases h : j = i
  · exact h ▸ hj
  exact (out j i h g (sub j hj) hg).elim

lemma blocked (Y : Slots) (out : Out Y) (hall : ∃ i, 6 ∈ Y i)
    (h7 : 7 ∈ Y 3) (h8 : 8 ∈ Y 3)
    (s0 : Sat Y 0) (s1 : Sat Y 1) (s2 : Sat Y 2) : False := by
  rw [rigid Y out h7 h8 s0 s1 s2] at hall
  exact (by decide : ¬ ∃ i, 6 ∈ Y0 i) hall
end EfxGate
namespace EfxGate
open Finset
def w (i : Fin 4) (g : Fin 9) : ℕ := 1024 * v i g + 2^g.val
def t (i : Fin 4) (S : Finset (Fin 9)) : ℕ := ∑ g ∈ S, w i g
noncomputable def u (i : Fin 4) (g : Fin 9) : ℝ := w i g
lemma val (i : Fin 4) (S : Finset (Fin 9)) :
    additive_valuation (u i) S = (t i S : ℝ) := by
  simp [additive_valuation,u,t]
lemma lt (i : Fin 4) (S T : Finset (Fin 9)) (h : t i S < t i T) :
    additive_valuation (u i) S < additive_valuation (u i) T := by
  rw [val, val]
  exact_mod_cast h

def code (S : Finset (Fin 9)) : ℕ := ∑ g ∈ S, (2:ℕ)^g.val
lemma form (i : Fin 4) (S : Finset (Fin 9)) : t i S = 1024 * a i S + code S := by
  simp only [t,w,a,code,sum_add_distrib,mul_sum]
lemma bound (S : Finset (Fin 9)) : code S < 1024 :=
  lt_of_le_of_lt (show code S ≤ code univ from sum_le_sum_of_subset (subset_univ S)) (by decide)
lemma lower (i : Fin 4) {S T : Finset (Fin 9)}
    (h : additive_valuation (u i) S ≤ additive_valuation (u i) T) : a i S ≤ a i T := by
  rw [val, val] at h
  have h' : t i S ≤ t i T := by exact_mod_cast h
  rw [form, form] at h'
  have := bound T
  omega
lemma inj (i : Fin 4) : Function.Injective (additive_valuation (u i)) := by
  intro S T h
  rw [val, val] at h
  have h' : t i S = t i T := by exact_mod_cast h
  rw [form, form] at h'
  have he : code S = code T := by have := bound S; have := bound T; omega
  apply Finset.image_injective (show Function.Injective (fun x : Fin 9 => x.val) from Fin.val_injective)
  apply Finset.geomSum_injective (n := 2) (by norm_num)
  change (∑ g ∈ S.image Fin.val, (2:ℕ)^g) = ∑ g ∈ T.image Fin.val, (2:ℕ)^g
  rw [sum_image (fun _ _ _ _ h => Fin.ext h),sum_image (fun _ _ _ _ h => Fin.ext h)]
  exact he

lemma forced_loss (σ : Fin 9 → Fin 4) (h : is_efx_goods u σ) :
    additive_valuation (u 3) (bundle_of σ 3) < additive_valuation (u 3) (Y0 3) := by
  by_contra! hn
  obtain ⟨h7,h8⟩ := force (lower 3 hn)
  have hs (i : Fin 4) : Sat (bundle_of σ) i :=
    fun j hij g hg => lower i (h i j hij g hg)
  apply blocked (bundle_of σ) _ ⟨σ 6, by simp [bundle_of]⟩ h7 h8 (hs 0) (hs 1) (hs 2)
  intro i j hij g hg hg'
  simp only [bundle_of,mem_filter] at hg hg'
  exact hij (hg.2.symm.trans hg'.2)
end EfxGate
open EfxGate

theorem efx_three_witness_completion_failure :
    ∃ (u : Fin 4 → Fin 9 → ℝ) (X : Fin 4 → Finset (Fin 9)),
      (∀ i g, 0 < u i g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j,
        additive_valuation (u i) ((X j).erase g) < additive_valuation (u i) (X i)) ∧
      (∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) ↔
        i = 0 ∧ j = 2) ∧
      (∀ i, i ≠ 3 → additive_valuation (u i) (X 3) < additive_valuation (u i) (X i) ∧
        ∀ j, j ≠ i → j ≠ 3 → ∀ g ∈ X j,
          additive_valuation (u i) ((X j).erase g) < additive_valuation (u i) (X 3)) ∧
      (∃ g ∈ X 3, additive_valuation (u 3) (X 3)ᶜ <
        additive_valuation (u 3) ((X 3).erase g)) ∧
      (∃ σ, is_efx_goods u σ) ∧
      ∀ σ, is_efx_goods u σ →
        additive_valuation (u 3) (bundle_of σ 3) < additive_valuation (u 3) (X 3) := by
  refine ⟨u,Y0,?_,inj,?_,⟨6,?_⟩,?_,?_,?_,?_,?_,forced_loss⟩
  · have hp : ∀ i g, 0 < w i g := by decide
    intro i g
    unfold EfxGate.u
    exact_mod_cast hp i g
  · decide
  · decide
  · have he : ∀ i j, i ≠ j → ∀ g ∈ Y0 j,
        t i ((Y0 j).erase g) < t i (Y0 i) := by decide
    exact fun i j hij g hg => lt i _ _ (he i j hij g hg)
  · have he : ∀ i j, t i (Y0 i) < t i (Y0 j) ↔ i = 0 ∧ j = 2 := by decide
    intro i j
    rw [val,val,Nat.cast_lt]
    exact he i j
  · have hw : ∀ i, i ≠ 3 → t i (Y0 3) < t i (Y0 i) ∧
        ∀ j, j ≠ i → j ≠ 3 → ∀ g ∈ Y0 j, t i ((Y0 j).erase g) < t i (Y0 3) := by decide
    intro i hi
    exact ⟨lt _ _ _ (hw i hi).1,fun j hj h g hg => lt _ _ _ ((hw i hi).2 j hj h g hg)⟩
  · exact ⟨8,by decide,lt _ _ _ (by decide)⟩
  · refine ⟨![(2 : Fin 4),1,1,1,1,2,0,0,3],?_⟩
    unfold EfxGate.u
    rw [is_efx_goods_nat_cast_iff]
    decide
