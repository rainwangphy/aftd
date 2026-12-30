import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsNatCastIff
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_four_envy_free_floor_failure

Topic: fair_division   Node: 51724569c4f7

Provenance: original. Related work: OP-7, IN-3602. Test of extending arXiv:2612.45371 Theorem 11 from three to four agents. Original construction extending the strictly envy-free eight-good example by two goods enforcing three thresholds.

There are strictly positive additive valuations with all subset sums distinct in each row on four agents and ten goods, and disjoint partial bundles with exactly one good unassigned. Each agent strictly prefers her own partial bundle to each other partial bundle. A complete EFX allocation exists. In every complete EFX allocation, agent 3 gets strictly less than 11/20 of her starting utility.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
namespace EfxFresh
open Finset
abbrev Slots := Fin 4 → Finset (Fin 10)
def v : Fin 4 → Fin 10 → ℕ :=
  ![![1201,1,301,301,301,13,1,1321,1212,1],
    ![1,1201,301,301,301,1,13,1321,1212,1],
    ![61,61,37,37,37,1,1,1,109,1],
    ![1,1,1,1,1,1,1,1,100,100]]
def a (i : Fin 4) (S : Finset (Fin 10)) := ∑ g ∈ S, v i g
def Y0 : Slots := ![{0,5},{1,6},{2,3,4},{8,9}]
def Out (Y : Slots) : Prop := ∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j
def Sat (Y : Slots) (i : Fin 4) : Prop := ∀ j, i ≠ j → ∀ g ∈ Y j,
    a i ((Y j).erase g) ≤ a i (Y i)

lemma mono (i : Fin 4) {S T : Finset (Fin 10)} (h : S ⊆ T) : a i S ≤ a i T :=
  sum_le_sum_of_subset h

lemma below {i : Fin 4} {S : Finset (Fin 10)} {b : ℕ} (T : Finset (Fin 10))
    (bound : a i (univ \ T) ≤ b) (h : ∀ g ∈ T, g ∉ S) : a i S ≤ b :=
  (mono i (S:=S) (T:=univ \ T) (fun g hg =>
    mem_sdiff.mpr ⟨mem_univ _,fun h' => h g h' hg⟩)).trans bound

lemma cover {i : Fin 4} {S : Finset (Fin 10)} {b : ℕ} (T : Finset (Fin 10))
    (bound : a i (univ \ T) < b) (hb : b ≤ a i S)
    (x : Fin 10) (h : ∀ g ∈ T, g ≠ x → g ∉ S) : x ∈ S := by
  by_contra hx
  apply (not_lt_of_ge hb)
  apply lt_of_le_of_lt _ bound
  apply below T le_rfl
  intro g hg
  by_cases e : g = x
  · exact e.symm ▸ hx
  exact h g hg e

lemma demand {Y : Slots} {i : Fin 4} (hi : Sat Y i) (j : Fin 4) {g : Fin 10} (hij : i ≠ j)
    (hg : g ∈ Y j) (T : Finset (Fin 10)) (h : T ⊆ (Y j).erase g)
    {b : ℕ} (hp : b ≤ a i T) : b ≤ a i (Y i) :=
  hp.trans ((mono i h).trans (hi j hij g hg))

lemma force {S : Finset (Fin 10)} (h : 109 ≤ a 3 S) : 8 ∈ S ∧ 9 ∈ S :=
  ⟨cover {8} (by decide) h 8 (by simp),cover {9} (by decide) h 9 (by simp)⟩

-- With at most one of u,v, the third agent needs two of a,b,z.
lemma two_common {S : Finset (Fin 10)} (lo : 109 ≤ a 2 S) (c8 : 8 ∉ S) (c9 : 9 ∉ S)
    (miss : 0 ∉ S ∨ 1 ∉ S) :
    (2 ∈ S ∧ 3 ∈ S) ∨ (2 ∈ S ∧ 4 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S) := by
  by_cases h2 : 2 ∈ S
  · by_cases h3 : 3 ∈ S
    · exact Or.inl ⟨h2,h3⟩
    refine Or.inr (Or.inl ⟨h2,?_⟩)
    rcases miss with h0 | h1
    · exact cover {0,3,4,8,9} (by decide) lo 4 (by simp [c8,c9,h0,h3])
    · exact cover {1,3,4,8,9} (by decide) lo 4 (by simp [c8,c9,h1,h3])
  refine Or.inr (Or.inr ?_)
  rcases miss with h0 | h1
  · exact ⟨cover {0,2,3,8,9} (by decide) lo 3 (by simp [c8,c9,h0,h2]),
      cover {0,2,4,8,9} (by decide) lo 4 (by simp [c8,c9,h0,h2])⟩
  · exact ⟨cover {1,2,3,8,9} (by decide) lo 3 (by simp [c8,c9,h1,h2]),
      cover {1,2,4,8,9} (by decide) lo 4 (by simp [c8,c9,h1,h2])⟩

-- If agent 2 holds the main good of i, a deletion leaves value 1502 to i.
-- Agent i must take h and the last common good, preventing j from covering h.
lemma main_good {Y : Slots} (out : Out Y) (sat : ∀ i, Sat Y i)
    (i j : Fin 4) (u : Fin 10) (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
    (i8 : 8 ∉ Y i) (i9 : 9 ∉ Y i) (j8 : 8 ∉ Y j) (j9 : 9 ∉ Y j)
    (hu3 : u ≠ 3) (hu4 : u ≠ 4)
    (large2 : 1502 ≤ a i {u,2}) (large3 : 1502 ≤ a i {u,3})
    (small : a i (univ \ {u,2,3,4,8,9}) < 1502)
    (high : 1321 ≤ a j {7}) (low : a j (univ \ {2,3,4,7,8,9}) ≤ 1216)
    (pairs : (2 ∈ Y 2 ∧ 3 ∈ Y 2) ∨ (2 ∈ Y 2 ∧ 4 ∈ Y 2) ∨
      (3 ∈ Y 2 ∧ 4 ∈ Y 2))
    (hu : u ∈ Y 2) (h7 : 7 ∈ Y i) : False := by
  have nu := out 2 i hi.symm u hu
  have big : 1502 ≤ a i (Y i) := by
    rcases pairs with ⟨h2,h3⟩ | ⟨h2,h4⟩ | ⟨h3,h4⟩
    · exact demand (sat i) 2 hi h3 {u,2}
        (by simp [insert_subset_iff,hu,h2,hu3]) large2
    · exact demand (sat i) 2 hi h4 {u,2}
        (by simp [insert_subset_iff,hu,h2,hu4]) large2
    · exact demand (sat i) 2 hi h4 {u,3}
        (by simp [insert_subset_iff,hu,h3,hu4]) large3
  have clash (x : Fin 10) (hx : x ≠ 7) (hx' : x ∈ Y i)
      (n2 : 2 ∉ Y j) (n3 : 3 ∉ Y j) (n4 : 4 ∉ Y j) : False := by
    have l : 1321 ≤ a j (Y j) := demand (sat j) i hij.symm hx' {7}
      (by simp [h7,Ne.symm hx]) high
    have r : a j (Y j) ≤ 1216 := below {2,3,4,7,8,9} low
      (by simp [j8,j9,n2,n3,n4,out i j hij 7 h7])
    exact (by decide : ¬ 1321 ≤ 1216) (l.trans r)
  rcases pairs with ⟨h2,h3⟩ | ⟨h2,h4⟩ | ⟨h3,h4⟩
  · have h4 := cover {u,2,3,4,8,9} small big 4 (by
      simp [i8,i9,nu,out 2 i hi.symm 2 h2,out 2 i hi.symm 3 h3])
    exact clash 4 (by decide) h4 (out 2 j hj.symm 2 h2)
      (out 2 j hj.symm 3 h3) (out i j hij 4 h4)
  · have h3 := cover {u,2,3,4,8,9} small big 3 (by
      simp [i8,i9,nu,out 2 i hi.symm 2 h2,out 2 i hi.symm 4 h4])
    exact clash 3 (by decide) h3 (out 2 j hj.symm 2 h2)
      (out i j hij 3 h3) (out 2 j hj.symm 4 h4)
  · have h2 := cover {u,2,3,4,8,9} small big 2 (by
      simp [i8,i9,nu,out 2 i hi.symm 3 h3,out 2 i hi.symm 4 h4])
    exact clash 2 (by decide) h2 (out i j hij 2 h2)
      (out 2 j hj.symm 3 h3) (out 2 j hj.symm 4 h4)

lemma alone {Y : Slots} {i j : Fin 4} (s : Sat Y i) (ne : i ≠ j) (h7 : 7 ∈ Y j)
    (high : 1321 ≤ a i {7}) (low : a i (Y i) ≤ 1216)
    (x : Fin 10) (hx : x ≠ 7) : x ∉ Y j := by
  intro hg
  have h : 1321 ≤ a i (Y i) := demand s j ne hg {7} (by simp [h7,Ne.symm hx]) high
  exact (by decide : ¬ 1321 ≤ 1216) (h.trans low)

lemma impossible (Y : Slots) (out : Out Y) (sat : ∀ i, Sat Y i)
    (h8 : 8 ∈ Y 3) (h9 : 9 ∈ Y 3)
    (full : ∀ g, g ∈ Y 0 ∨ g ∈ Y 1 ∨ g ∈ Y 2 ∨ g ∈ Y 3) : False := by
  have lo0 : 1212 ≤ a 0 (Y 0) := demand (sat 0) 3 (by decide) h9 {8} (by simp [h8]) (by decide)
  have a8 := out 3 0 (by decide) 8 h8
  have a9 := out 3 0 (by decide) 9 h9
  have lo1 : 1212 ≤ a 1 (Y 1) := demand (sat 1) 3 (by decide) h9 {8} (by simp [h8]) (by decide)
  have b8 := out 3 1 (by decide) 8 h8
  have b9 := out 3 1 (by decide) 9 h9
  have lo2 : 109 ≤ a 2 (Y 2) := demand (sat 2) 3 (by decide) h9 {8} (by simp [h8]) (by decide)
  have c8 := out 3 2 (by decide) 8 h8
  have c9 := out 3 2 (by decide) 9 h9
  have need0 (h : 0 ∉ Y 0) : 7 ∈ Y 0 :=
    cover {0,7,8,9} (by decide) lo0 7 (by simp [h,a8,a9])
  have need1 (h : 1 ∉ Y 1) : 7 ∈ Y 1 :=
    cover {1,7,8,9} (by decide) lo1 7 (by simp [h,b8,b9])
  have miss : 0 ∉ Y 2 ∨ 1 ∉ Y 2 := by
    by_cases h0 : 0 ∈ Y 2
    · right
      intro h1
      exact out 0 1 (by decide) 7 (need0 (out 2 0 (by decide) 0 h0))
        (need1 (out 2 1 (by decide) 1 h1))
    exact Or.inl h0
  have pairs := two_common lo2 c8 c9 miss
  have n0 : 0 ∉ Y 2 := by
    intro hu
    exact main_good out sat 0 1 0 (by decide) (by decide) (by decide) a8 a9 b8 b9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs hu (need0 (out 2 0 (by decide) 0 hu))
  have n1 : 1 ∉ Y 2 := by
    intro hv
    exact main_good out sat 1 0 1 (by decide) (by decide) (by decide) b8 b9 a8 a9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pairs hv (need1 (out 2 1 (by decide) 1 hv))
  -- All three common goods must be together, so the holder of h is alone.
  have c2 := cover {0,1,2,8,9} (by decide) lo2 2 (by simp [n0,n1,c8,c9])
  have c3 := cover {0,1,3,8,9} (by decide) lo2 3 (by simp [n0,n1,c8,c9])
  have c4 := cover {0,1,4,8,9} (by decide) lo2 4 (by simp [n0,n1,c8,c9])
  have up2 : a 2 (Y 2) ≤ 114 := below {0,1,8,9} (by decide) (by simp [n0,n1,c8,c9])
  have a2 := out 2 0 (by decide) 2 c2
  have a3 := out 2 0 (by decide) 3 c3
  have a4 := out 2 0 (by decide) 4 c4
  have b2 := out 2 1 (by decide) 2 c2
  have b3 := out 2 1 (by decide) 3 c3
  have b4 := out 2 1 (by decide) 4 c4
  have up0 (h : 7 ∉ Y 0) : a 0 (Y 0) ≤ 1216 :=
    below {2,3,4,7,8,9} (by decide) (by simp [a8,a9,a2,a3,a4,h])
  have up1 (h : 7 ∉ Y 1) : a 1 (Y 1) ≤ 1216 :=
    below {2,3,4,7,8,9} (by decide) (by simp [b8,b9,b2,b3,b4,h])
  rcases full 7 with a7 | b7 | c7 | d7
  · have b7 := out 0 1 (by decide) 7 a7
    have a0 := alone (sat 1) (by decide) a7 (by decide) (up1 b7) 0 (by decide)
    have d0 : 0 ∉ Y 3 := by
      intro hg
      have w : 2413 ≤ a 0 (Y 0) := demand (sat 0) 3 (by decide) h9 {0,8}
        (by simp [insert_subset_iff,h8,hg]) (by decide)
      have z : a 0 (Y 0) ≤ 1321 := by
        apply below {0,1,2,3,4,5,6,8,9} (by decide)
        intro g h
        exact alone (sat 1) (by decide) a7 (by decide) (up1 b7) g
          (by rintro rfl; revert h; decide)
      exact (by decide : ¬ 2413 ≤ 1321) (w.trans z)
    have b0 : 0 ∈ Y 1 := by
      rcases full 0 with hh|hh|hh|hh <;> first | exact hh | exact (a0 hh).elim | exact (n0 hh).elim | exact (d0 hh).elim
    have b1 := cover {1,2,3,4,7,8,9} (by decide) lo1 1 (by simp [b8,b9,b2,b3,b4,b7])
    have b6 := cover {2,3,4,6,7,8,9} (by decide) lo1 6 (by simp [b8,b9,b2,b3,b4,b7])
    have l : 122 ≤ a 2 (Y 2) := demand (sat 2) 1 (by decide) b6 {0,1}
      (by simp [insert_subset_iff,b0,b1]) (by decide)
    exact (by decide : ¬ 122 ≤ 114) (l.trans up2)
  · have a7 := out 1 0 (by decide) 7 b7
    have b1 := alone (sat 0) (by decide) b7 (by decide) (up0 a7) 1 (by decide)
    have d1 : 1 ∉ Y 3 := by
      intro hg
      have w : 2413 ≤ a 1 (Y 1) := demand (sat 1) 3 (by decide) h9 {1,8}
        (by simp [insert_subset_iff,h8,hg]) (by decide)
      have z : a 1 (Y 1) ≤ 1321 := by
        apply below {0,1,2,3,4,5,6,8,9} (by decide)
        intro g h
        exact alone (sat 0) (by decide) b7 (by decide) (up0 a7) g
          (by rintro rfl; revert h; decide)
      exact (by decide : ¬ 2413 ≤ 1321) (w.trans z)
    have a1 : 1 ∈ Y 0 := by
      rcases full 1 with hh|hh|hh|hh <;> first | exact hh | exact (b1 hh).elim | exact (n1 hh).elim | exact (d1 hh).elim
    have a0 := cover {0,2,3,4,7,8,9} (by decide) lo0 0 (by simp [a8,a9,a2,a3,a4,a7])
    have a5 := cover {2,3,4,5,7,8,9} (by decide) lo0 5 (by simp [a8,a9,a2,a3,a4,a7])
    have l : 122 ≤ a 2 (Y 2) := demand (sat 2) 0 (by decide) a5 {0,1}
      (by simp [insert_subset_iff,a0,a1]) (by decide)
    exact (by decide : ¬ 122 ≤ 114) (l.trans up2)
  · have a7 := out 2 0 (by decide) 7 c7
    exact alone (sat 0) (by decide) c7 (by decide) (up0 a7) 2 (by decide) c2
  · have a7 := out 3 0 (by decide) 7 d7
    exact alone (sat 0) (by decide) d7 (by decide) (up0 a7) 8 (by decide) h8

end EfxFresh
namespace EfxFresh
open Finset
def w (i : Fin 4) (g : Fin 10) : ℕ := 1024 * v i g + 2^g.val
def t (i : Fin 4) (S : Finset (Fin 10)) : ℕ := ∑ g ∈ S, w i g
noncomputable def u (i : Fin 4) (g : Fin 10) : ℝ := w i g
lemma val (i : Fin 4) (S : Finset (Fin 10)) :
    additive_valuation (u i) S = (t i S : ℝ) := by
  simp [additive_valuation,u,t]
lemma lt (i : Fin 4) (S T : Finset (Fin 10)) (h : t i S < t i T) :
    additive_valuation (u i) S < additive_valuation (u i) T := by
  rw [val, val]
  exact_mod_cast h

def code (S : Finset (Fin 10)) : ℕ := ∑ g ∈ S, (2:ℕ)^g.val
lemma form (i : Fin 4) (S : Finset (Fin 10)) : t i S = 1024 * a i S + code S := by
  simp only [t,w,a,code,sum_add_distrib,mul_sum]
lemma bound (S : Finset (Fin 10)) : code S < 1024 :=
  lt_of_le_of_lt (show code S ≤ code univ from sum_le_sum_of_subset (subset_univ S)) (by decide)
lemma lower (i : Fin 4) {S T : Finset (Fin 10)}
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
  apply Finset.image_injective (show Function.Injective (fun x : Fin 10 => x.val) from Fin.val_injective)
  apply Finset.geomSum_injective (n := 2) (by norm_num)
  change (∑ g ∈ S.image Fin.val, (2:ℕ)^g) = ∑ g ∈ T.image Fin.val, (2:ℕ)^g
  rw [sum_image (fun _ _ _ _ h => Fin.ext h),sum_image (fun _ _ _ _ h => Fin.ext h)]
  exact he

lemma forced_loss (σ : Fin 10 → Fin 4) (h : is_efx_goods u σ) :
    20 * additive_valuation (u 3) (bundle_of σ 3) < 11 * additive_valuation (u 3) (Y0 3) := by
  have ha : a 3 (bundle_of σ 3) < 109 := by
    by_contra! hn
    obtain ⟨h8,h9⟩ := force hn
    have hs (i : Fin 4) : Sat (bundle_of σ) i :=
      fun j hij g hg => lower i (h i j hij g hg)
    refine impossible (bundle_of σ) ?_ hs h8 h9 ?_
    · intro i j hij g hg hg'
      simp only [bundle_of,mem_filter] at hg hg'
      exact hij (hg.2.symm.trans hg'.2)
    · intro g
      have own : g ∈ bundle_of σ (σ g) := by simp [bundle_of]
      have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases all (σ g) with e|e|e|e <;> simp only [e] at own <;> tauto
  rw [val,val]
  have ht : 20 * t 3 (bundle_of σ 3) < 11 * t 3 (Y0 3) := by
    have : t 3 (Y0 3) = 205568 := by decide
    rw [this,form]
    have := bound (bundle_of σ 3)
    omega
  exact_mod_cast ht
end EfxFresh
open EfxFresh

theorem efx_four_envy_free_floor_failure :
    ∃ (u : Fin 4 → Fin 10 → ℝ) (X : Fin 4 → Finset (Fin 10)),
      (∀ i g, 0 < u i g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) ∧
      (∃ σ, is_efx_goods u σ) ∧
      ∀ σ, is_efx_goods u σ →
        20 * additive_valuation (u 3) (bundle_of σ 3) < 11 * additive_valuation (u 3) (X 3) := by
  refine ⟨u,Y0,?_,inj,?_,⟨7,?_⟩,?_,?_,forced_loss⟩
  · have hp : ∀ i g, 0 < w i g := by decide
    intro i g
    unfold EfxFresh.u
    exact_mod_cast hp i g
  · decide
  · decide
  · have he : ∀ i j, i ≠ j → t i (Y0 j) < t i (Y0 i) := by decide
    exact fun i j hij => lt i _ _ (he i j hij)
  · refine ⟨![(2 : Fin 4),2,3,3,3,3,3,1,0,3],?_⟩
    unfold EfxFresh.u
    rw [is_efx_goods_nat_cast_iff]
    decide
