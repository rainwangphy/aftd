import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeWitnessCompletionFailure
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_chain_witness_completion_failure

Topic: fair_division   Node: 5a029f6d7c4e

Provenance: original. Related work: OP-7. Test of stronger witnesses for four agents in the spirit of arXiv:2612.45371 Theorem 9(i), extending the construction in efx_three_witness_completion_failure from arXiv:2002.05119 Table 3.

There are strictly positive additive valuations on nine goods for agents 0,1,2,3, distinct over different subsets for each agent, and a partial EFX assignment with just one unassigned good. It meets nonnegative agent floors and has only one strict envy edge, from 0 to 2. Both 0 toward 3 and 3 toward 2 are witnesses. Each strictly prefers her own bundle over the indicated second bundle, which reaches her floor and strictly dominates all deletions from the two remaining bundles. Yet no complete EFX assignment meets the floors.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace EfxChain
open Finset
abbrev Slots := Fin 4 → Finset (Fin 9)
def v : Fin 4 → Fin 9 → ℕ :=
  ![![81,21,121,21,1,171,11,161,1],
    ![51,1,91,41,101,1,31,1,1],
    ![1,1,1,1,91,101,21,1,1],
    ![1,1,1,1,1,99,1,50,50]]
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


lemma no5 {Y : Slots} (out : Out Y) (s0 : Sat Y 0)
    (lo1 : 152 ≤ a 1 (Y 1)) (lo2 : 101 ≤ a 2 (Y 2)) : 5 ∉ Y 3 := by
  intro hd
  have hn := out 3 2 (by decide) 5 hd
  have c4 := cover {4,5} (by decide) lo2 4 (by simp [hn])
  have c6 := cover {6,5} (by decide) lo2 6 (by simp [hn])
  have b4 := out 2 1 (by decide) 4 c4
  have b6 := out 2 1 (by decide) 6 c6
  have b0 := cover {0,4,6} (by decide) lo1 0 (by simp [b4,b6])
  have b2 := cover {2,4,6} (by decide) lo1 2 (by simp [b4,b6])
  have b3 := cover {3,4,6} (by decide) lo1 3 (by simp [b4,b6])
  have h : a 0 (Y 0) ≤ 183 := below {0,2,3,4,5,6} (by decide) (by
    simp [out 3 0 (by decide) 5 hd,out 1 0 (by decide) 0 b0,out 1 0 (by decide) 2 b2,
      out 1 0 (by decide) 3 b3,out 2 0 (by decide) 4 c4,out 2 0 (by decide) 6 c6])
  have l : 202 ≤ a 0 (Y 0) := demand s0 1 (by decide) b3 {0,2}
    (by simp [insert_subset_iff,b0,b2]) (by decide)
  exact (by decide : ¬ 202 ≤ 183) (l.trans h)

lemma blocked (Y : Slots) (out : Out Y) (hall : ∃ i, 6 ∈ Y i)
    (sat : ∀ i, Sat Y i)
    (lo1 : 152 ≤ a 1 (Y 1)) (lo2 : 101 ≤ a 2 (Y 2)) (lo3 : 99 ≤ a 3 (Y 3)) : False := by
  have hd := no5 out (sat 0) lo1 lo2
  have h7 := cover {5,7} (by decide) lo3 7 (by simp [hd])
  have h8 := cover {5,8} (by decide) lo3 8 (by simp [hd])
  let Z : Slots := fun i => if i = 3 then {7,8} else Y i
  have old (i) (hi : i ≠ 3) : Z i = Y i := if_neg hi
  have sub (i) : Z i ⊆ Y i := by
    by_cases h : i = 3
    · subst i; simp [Z,insert_subset_iff,h7,h8]
    exact (old i h).le
  have dis : EfxGate.Out Z :=
    fun i j ne g hi hj => out i j ne g (sub i hi) (sub j hj)
  have eq (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3)
      {S : Finset (Fin 9)} (hs : S ⊆ Y j) : EfxGate.a i S = a i S := by
    have c : ∀ i : Fin 4, i ≠ 3 → ∀ g, g ≠ 7 → g ≠ 8 → EfxGate.v i g = v i g := by decide
    exact sum_congr rfl fun g hg => c i hi g
      (by rintro rfl; exact out 3 j (Ne.symm hj) _ h7 (hs hg))
      (by rintro rfl; exact out 3 j (Ne.symm hj) _ h8 (hs hg))
  have ok (i : Fin 4) (hi : i ≠ 3) : EfxGate.Sat Z i := by
    intro j ne g hg
    rw [old i hi,eq i i hi hi (Subset.refl _)]
    by_cases j3 : j = 3
    · subst j
      change g ∈ ({7,8} : Finset (Fin 9)) at hg
      have A : 161 ≤ a 0 (Y 0) := demand (sat 0) 3 (by decide) h8 {7} (by simp [h7]) (by decide)
      fin_cases i
      · exact le_trans ((by decide : ∀ g ∈ ({7,8} : Finset (Fin 9)),
          EfxGate.a 0 (({7,8} : Finset (Fin 9)).erase g) ≤ 161) g hg) A
      · exact le_trans ((by decide : ∀ g ∈ ({7,8} : Finset (Fin 9)),
          EfxGate.a 1 (({7,8} : Finset (Fin 9)).erase g) ≤ 152) g hg) lo1
      · exact le_trans ((by decide : ∀ g ∈ ({7,8} : Finset (Fin 9)),
          EfxGate.a 2 (({7,8} : Finset (Fin 9)).erase g) ≤ 101) g hg) lo2
      exact (hi rfl).elim
    rw [old j j3,eq i j hi j3 (erase_subset _ _)]
    exact sat i j ne g (sub j hg)
  have er := EfxGate.rigid Z dis (by simp [Z]) (by simp [Z])
      (ok 0 (by decide)) (ok 1 (by decide)) (ok 2 (by decide))
  obtain ⟨i,hi⟩ := hall
  have i3 : i = 3 := by
    by_contra h
    rw [← old i h,er] at hi
    exact (by decide : ∀ j, 6 ∉ EfxGate.Y0 j) i hi
  subst i
  have he : Y 0 = Y0 0 := (old 0 (by decide)).symm.trans (congrFun er 0)
  have h : 172 ≤ a 0 (Y 0) :=
    demand (sat 0) 3 (by decide) h8 {7,6} (by simp [insert_subset_iff,h7,hi]) (by decide)
  rw [he] at h
  exact (by decide : ¬ 172 ≤ a 0 (Y0 0)) h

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


end EfxChain
open EfxChain

theorem efx_chain_witness_completion_failure :
    ∃ (u : Fin 4 → Fin 9 → ℝ) (X : Fin 4 → Finset (Fin 9)) (f : Fin 4 → ℝ),
      (∀ i g, 0 < u i g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ additive_valuation (u i) (X i)) ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j,
        additive_valuation (u i) ((X j).erase g) < additive_valuation (u i) (X i)) ∧
      (∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) ↔
        i = 0 ∧ j = 2) ∧
      (∀ i j, (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
        f i ≤ additive_valuation (u i) (X j) ∧
        additive_valuation (u i) (X j) < additive_valuation (u i) (X i) ∧
        ∀ k, k ≠ i → k ≠ j → ∀ g ∈ X k,
          additive_valuation (u i) ((X k).erase g) < additive_valuation (u i) (X j)) ∧
      ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ additive_valuation (u i) (bundle_of σ i) := by
  let b : Fin 4 → Fin 4 := ![3,1,2,2]
  let f (i : Fin 4) := additive_valuation (u i) (Y0 (b i))
  refine ⟨u,Y0,f,?_,inj,?_,⟨6,?_⟩,?_,?_,?_,?_,?_⟩
  · have hp : ∀ i g, 0 < w i g := by decide
    intro i g
    unfold EfxChain.u
    exact_mod_cast hp i g
  · decide
  · decide
  · have hh : ∀ i : Fin 4, t i (Y0 (b i)) ≤ t i (Y0 i) := by unfold b; decide
    intro i
    simp only [f,val,Nat.cast_le]
    exact ⟨Nat.cast_nonneg _,hh i⟩
  · have he : ∀ i j, i ≠ j → ∀ g ∈ Y0 j,
        t i ((Y0 j).erase g) < t i (Y0 i) := by decide
    exact fun i j hij g hg => lt i _ _ (he i j hij g hg)
  · have he : ∀ i j, t i (Y0 i) < t i (Y0 j) ↔ i = 0 ∧ j = 2 := by decide
    intro i j
    rw [val,val,Nat.cast_lt]
    exact he i j
  · have he : ∀ i j, (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
        t i (Y0 j) < t i (Y0 i) ∧
        ∀ k, k ≠ i → k ≠ j → ∀ g ∈ Y0 k,
          t i ((Y0 k).erase g) < t i (Y0 j) := by decide
    have hk : ∀ i j, (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 2) → b i = j := by unfold b; decide
    intro i j h
    exact ⟨by rw [show f i = additive_valuation (u i) (Y0 (b i)) from rfl,hk i j h],
      lt _ _ _ (he i j h).1,fun k hki hkj g hg => lt _ _ _ ((he i j h).2 k hki hkj g hg)⟩
  rintro ⟨σ,h,lo⟩
  apply blocked (bundle_of σ) _ ⟨σ 6,by simp [bundle_of]⟩
      (fun i j hij g hg => lower i (h i j hij g hg))
      (lower 1 (lo 1)) (lower 2 (lo 2)) (lower 3 (lo 3))
  intro i j hij g hg hg'
  simp only [bundle_of,Finset.mem_filter] at hg hg'
  exact hij (hg.2.symm.trans hg'.2)
