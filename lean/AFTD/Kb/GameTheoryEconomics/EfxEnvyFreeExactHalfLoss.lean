import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFourEnvyFreeFloorFailure
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_envy_free_exact_half_loss

Topic: fair_division   Node: 19c5b2a3a32b

Provenance: original. Related work: OP-7, IN-3602. Extension of the strict envy-free counterexample for four agents to every larger agent count. Compare arXiv:2612.45371, Theorem 11 for three agents and arXiv:2002.05119, Tables 3 and 4 with partial EFX starts.

For each integer n at least 4 there are valuations with nonnegative real-valued item weights (codomain ℝ) for n agents on 2n+2 goods, a disjoint partial allocation X omitting exactly one good, and a designated agent d. Utilities are the additive sum of item weights. Each agent strictly prefers her own bundle in X to every other bundle in X. Some complete EFX assignment gives d exactly half her utility in X. Every complete EFX assignment gives d at most half her utility in X. EFX tests every deletion, including deletion of a zero-valued item. All goods may be redistributed.
-/

set_option autoImplicit false

namespace EfxHalf
open Finset

variable {R G : Type} {n m : ℕ}

def score (w : R → G → ℕ) (i : R) (S : Finset G) : ℕ :=
  ∑ g ∈ S, w i g

def sep (Y : R → Finset G) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j

def allGoods (Y : R → Finset G) : Prop :=
  ∀ g, ∃ i, g ∈ Y i

def sat [DecidableEq G] (w : R → G → ℕ) (Y : R → Finset G) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ Y j, score w i ((Y j).erase g) ≤ score w i (Y i)

private lemma reindex_mem {A B : Type} [DecidableEq B] (b : A ≃ B) (S : Finset A)
    (g : A) : b g ∈ S.image b ↔ g ∈ S := by
  constructor
  · intro h
    obtain ⟨h', hh', heq⟩ := mem_image.mp h
    rw [← b.injective heq]
    exact hh'
  · exact fun h => mem_image_of_mem b h

private lemma reindex_score (a : R ≃ Fin n) (b : G ≃ Fin m)
    (w : R → G → ℕ) (u : Fin n → Fin m → ℝ)
    (h : ∀ i g, u (a i) (b g) = (w i g : ℝ)) (i : R) (S : Finset G) :
    additive_valuation (u (a i)) (S.image b) = (score w i S : ℝ) := by
  unfold additive_valuation score
  rw [Finset.sum_image b.injective.injOn, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun g _ => h i g)

private lemma reindex_forward (a : R ≃ Fin n) (b : G ≃ Fin m)
    (Y : R → Finset G) (hs : sep Y) (ha : allGoods Y) :
    ∃ σ : Fin m → Fin n, ∀ i, bundle_of σ (a i) = (Y i).image b := by
  have own : ∀ g, ∃ i, g ∈ Y i := ha
  choose f hf using own
  let σ : Fin m → Fin n := fun g => a (f (b.symm g))
  refine ⟨σ, fun i => ?_⟩
  ext g
  obtain ⟨x, rfl⟩ := b.surjective g
  rw [reindex_mem]
  simp only [bundle_of, mem_filter, mem_univ, true_and, σ, Equiv.symm_apply_apply]
  constructor
  · intro h
    rw [← a.injective h]
    exact hf x
  · intro h
    apply congrArg a
    by_contra ne
    exact hs (f x) i ne x (hf x) h

private lemma reindex_backward [DecidableEq G] (a : R ≃ Fin n) (b : G ≃ Fin m)
    (σ : Fin m → Fin n) :
    ∃ Y : R → Finset G, sep Y ∧ allGoods Y ∧
      ∀ i, bundle_of σ (a i) = (Y i).image b := by
  let Y (i : R) := (bundle_of σ (a i)).image b.symm
  have rep (i : R) : bundle_of σ (a i) = (Y i).image b := by
    simp [Y, Finset.image_image, Function.comp_def]
  have own (i : R) (g : G) : g ∈ Y i ↔ σ (b g) = a i := by
    rw [← reindex_mem b (Y i) g, ← rep]
    simp [bundle_of]
  refine ⟨Y, ?_, ?_, rep⟩
  · intro i j ne g hi hj
    exact ne (a.injective (((own i g).mp hi).symm.trans ((own j g).mp hj)))
  · intro g
    refine ⟨a.symm (σ (b g)), ?_⟩
    rw [own, Equiv.apply_symm_apply]

private lemma reindex_efx [DecidableEq G] (a : R ≃ Fin n) (b : G ≃ Fin m)
    (w : R → G → ℕ) (u : Fin n → Fin m → ℝ)
    (h : ∀ i g, u (a i) (b g) = (w i g : ℝ))
    (Y : R → Finset G) (σ : Fin m → Fin n)
    (rep : ∀ i, bundle_of σ (a i) = (Y i).image b) :
    is_efx_goods u σ ↔ sat w Y := by
  have val := reindex_score a b w u h
  constructor
  · intro hs i j ne g hg
    have hm : b g ∈ bundle_of σ (a j) := by
      rw [rep]
      exact mem_image_of_mem b hg
    have le := hs (a i) (a j) (fun eq => ne (a.injective eq)) (b g) hm
    rw [rep j, rep i, ← Finset.image_erase b.injective, val, val] at le
    exact_mod_cast le
  · intro hs i j
    obtain ⟨r, rfl⟩ := a.surjective i
    obtain ⟨s, rfl⟩ := a.surjective j
    intro ne g
    obtain ⟨x, rfl⟩ := b.surjective g
    intro hg
    rw [rep s, reindex_mem] at hg
    rw [rep s, rep r, ← Finset.image_erase b.injective, val, val]
    exact_mod_cast hs r s (fun eq => ne (congrArg a eq)) x hg

set_option maxHeartbeats 600000 in
theorem transfer [DecidableEq R] [DecidableEq G]
    (a : R ≃ Fin n) (b : G ≃ Fin m) (w : R → G → ℕ) (X : R → Finset G) (d : R)
    (hd : sep X)
    (hu : ∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z)
    (he : ∀ i j, i ≠ j → score w i (X j) < score w i (X i))
    (hw : ∃ Y, sep Y ∧ allGoods Y ∧ sat w Y ∧ 2 * score w d (Y d) = score w d (X d))
    (loss : ∀ Y, sep Y → allGoods Y → sat w Y → 2 * score w d (Y d) ≤ score w d (X d)) :
    ∃ (u : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (d : Fin n),
      (∀ i g, 0 ≤ u i g) ∧ is_partial_allocation X ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) ∧
      (∃ σ, is_efx_goods u σ ∧
        2 * additive_valuation (u d) (bundle_of σ d) = additive_valuation (u d) (X d)) ∧
      ∀ σ, is_efx_goods u σ →
        2 * additive_valuation (u d) (bundle_of σ d) ≤ additive_valuation (u d) (X d) := by
  let u (i : Fin n) (g : Fin m) : ℝ := w (a.symm i) (b.symm g)
  let Z (i : Fin n) := (X (a.symm i)).image b
  have huv (i : R) (g : G) : u (a i) (b g) = (w i g : ℝ) := by simp [u]
  have hZ (i : R) : Z (a i) = (X i).image b := by simp [Z]
  have hm (i : R) (g : G) : b g ∈ Z (a i) ↔ g ∈ X i := by
    rw [hZ, reindex_mem]
  have val := reindex_score a b w u huv
  refine ⟨u, Z, a d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i g
    exact Nat.cast_nonneg _
  · intro i j
    obtain ⟨r, rfl⟩ := a.surjective i
    obtain ⟨s, rfl⟩ := a.surjective j
    intro ne
    apply Finset.disjoint_left.mpr
    intro g
    obtain ⟨x, rfl⟩ := b.surjective g
    intro hr hs
    exact hd r s (fun eq => ne (congrArg a eq)) x ((hm r x).mp hr) ((hm s x).mp hs)
  · obtain ⟨z, hz⟩ := hu
    refine ⟨b z, fun g => ?_⟩
    obtain ⟨x, rfl⟩ := b.surjective g
    constructor
    · intro h
      apply congrArg b
      apply (hz x).mp
      exact fun i hi => h (a i) ((hm i x).mpr hi)
    · intro h i
      obtain ⟨r, rfl⟩ := a.surjective i
      exact fun hg => (hz x).mpr (b.injective h) r ((hm r x).mp hg)
  · intro i j
    obtain ⟨r, rfl⟩ := a.surjective i
    obtain ⟨s, rfl⟩ := a.surjective j
    intro ne
    rw [hZ s, hZ r, val, val]
    exact_mod_cast he r s (fun eq => ne (congrArg a eq))
  · obtain ⟨Y, hsep, hall, hsat, hhalf⟩ := hw
    obtain ⟨σ, rep⟩ := reindex_forward a b Y hsep hall
    refine ⟨σ, (reindex_efx a b w u huv Y σ rep).mpr hsat, ?_⟩
    rw [rep d, hZ d, val, val]
    exact_mod_cast hhalf
  · intro σ hσ
    obtain ⟨Y, hsep, hall, rep⟩ := reindex_backward a b σ
    have hsat := (reindex_efx a b w u huv Y σ rep).mp hσ
    rw [rep d, hZ d, val, val]
    exact_mod_cast loss Y hsep hall hsat

end EfxHalf
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
namespace EfxHalf
open Finset Sum
abbrev R (k : ℕ) := Fin 4 ⊕ Fin k
abbrev G (k : ℕ) := Fin 10 ⊕ Fin k × Bool
variable {k : ℕ}
def old (S : Finset (Fin 10)) : Finset (G k) := S.image inl
def key (i : Fin k) (t : Bool) : G k := inr (i,t)
def pair (i : Fin k) : Finset (G k) := {key i true,key i false}
def lift (Z : EfxFresh.Slots) : R k → Finset (G k)
  | inl i => old (Z i)
  | inr i => pair i
def base (i : Fin 4) (g : Fin 10) : ℕ :=
  if i = 3 then if g = 8 ∨ g = 9 then 1 else 0 else EfxFresh.v i g
def top (i : Fin 4) : ℕ := if i = 3 then 0 else EfxFresh.v i 8
def weight : R k → G k → ℕ
  | inl i, inl g => base i g
  | inl i, inr (_,b) => if b then top i else 0
  | inr _, inl g => if g = 8 then 3 else 0
  | inr i, inr (j,_) => if i = j then 2 else 0
def cost (i : Fin 4) (T : Finset (Fin 10)) := ∑ g ∈ T, base i g
abbrev val (i : R k) := score weight i
def done : EfxFresh.Slots := ![{8},{7},{0,1},{2,3,4,5,6,9}]
lemma inj : Function.Injective (inl : Fin 10 → G k) := fun _ _ h => Sum.inl.inj h
@[simp] lemma mo {g : Fin 10} {S} : (inl g : G k) ∈ old S ↔ g ∈ S := by
  simp [old]
@[simp] lemma mp {g : Fin 10} {i : Fin k} : inl g ∉ pair i := by simp [pair,key]
@[simp] lemma ro {g : Fin k × Bool} {S} : inr g ∉ old S := by simp [old]
lemma oo (i : Fin 4) (S : Finset (Fin 10)) : val (inl i : R k) (old S) = cost i S := by
  unfold val score old
  rw [sum_image inj.injOn]
  rfl
lemma op (i : Fin 4) (j : Fin k) : val (inl i) (pair j) = top i := by
  simp [val,score,pair,key,weight]
lemma po (i : Fin k) (S : Finset (Fin 10)) : val (inr i) (old S) ≤ 3 := by
  unfold val score old
  rw [sum_image inj.injOn]
  simp [weight,Finset.sum_ite_eq']
  split <;> decide
lemma pp (i j : Fin k) : val (inr i) (pair j) = if i = j then 4 else 0 := by
  by_cases h : i = j <;> simp [val,score,pair,key,weight,h]
lemma separate (Z : EfxFresh.Slots) (hz : EfxFresh.Out Z) : sep (lift (k:=k) Z) := by
  intro i j ne g hg hh
  rcases i with i|i <;> rcases j with j|j <;> rcases g with g|⟨g,b⟩ <;>
    simp [lift] at ne hg hh
  · exact hz i j ne g hg hh
  · simp [pair,key] at hg hh
    rcases hg with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [ne] at hh
lemma ownPair (i : Fin k) (t : Bool) : inr (i,t) ∈ pair i := by cases t <;> simp [pair,key]
lemma spare : ∃ z, ∀ g, (∀ i, g ∉ lift (k:=k) EfxFresh.Y0 i) ↔ g = z := by
  refine ⟨inl 7,?_⟩
  rintro (g | ⟨i,t⟩)
  · have h : ∀ x, (∀ i, x ∉ EfxFresh.Y0 i) ↔ x = 7 := by decide
    simp [Sum.forall,lift,h]
  · exact iff_of_false (fun h => h (inr i) (ownPair i t)) (by simp)
lemma complete : allGoods (lift (k:=k) done) := by
  rintro (g | ⟨i,t⟩)
  · obtain ⟨i,hi⟩ := (by decide : ∀ g, ∃ i, g ∈ done i) g
    exact ⟨inl i, mo.mpr hi⟩
  · exact ⟨inr i,ownPair i t⟩
lemma ef (i j : R k) (ne : i ≠ j) :
    val i (lift EfxFresh.Y0 j) < val i (lift EfxFresh.Y0 i) := by
  rcases i with i|i <;> rcases j with j|j <;> simp only [lift,oo,op,pp]
  · exact (by decide : ∀ i j, i ≠ j → cost i (EfxFresh.Y0 j) < cost i (EfxFresh.Y0 i))
      i j (fun h => ne (congrArg inl h))
  · exact (by decide : ∀ i, top i < cost i (EfxFresh.Y0 i)) i
  · simpa using lt_of_le_of_lt (po i (EfxFresh.Y0 j)) (by decide : 3 < 4)
  · simp [show i ≠ j from fun h => ne (congrArg inr h)]
lemma ok : sat weight (lift (k:=k) done) := by
  intro i j ne g hg
  change val i _ ≤ val i _
  by_cases h : (∃ i' j' : Fin 4, i = inl i' ∧ j = inl j')
  · obtain ⟨i,j,rfl,rfl⟩ := h
    rcases g with g|g
    · have e : (old (k:=k) (done j)).erase (inl g) = old ((done j).erase g) := by
        ext (x|x) <;> simp
      simp only [lift,e,oo]
      exact (by decide : ∀ i j, i ≠ j → ∀ g ∈ done j,
        cost i ((done j).erase g) ≤ cost i (done i))
        i j (fun p => ne (congrArg inl p)) g (mo.mp hg)
    · exact (ro hg).elim
  apply le_trans (b:=val i (lift done j)) (sum_le_sum_of_subset (erase_subset _ _))
  rcases i with i|i <;> rcases j with j|j <;> simp only [lift,oo,op,pp]
  · exact (h ⟨i,j,rfl,rfl⟩).elim
  · exact (by decide : ∀ i, top i ≤ cost i (done i)) i
  · simpa using le_trans (po i (done j)) (by decide : 3 ≤ 4)
  · split <;> simp
end EfxHalf
namespace EfxFresh
open Finset
lemma projected (Y : Slots) (out : Out Y) (sat : ∀ i, Sat Y i)
    (h8 : 8 ∈ Y 3) (h9 : 9 ∈ Y 3)
    (full : ∀ g, g ≠ 8 → g ≠ 9 → g ∈ Y 0 ∨ g ∈ Y 1 ∨ g ∈ Y 2 ∨
      (1212 + v 0 g ≤ a 0 (Y 0) ∧ 1212 + v 1 g ≤ a 1 (Y 1))) : False := by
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
  rcases full 7 (by decide) (by decide) with a7 | b7 | c7 | d7
  · have b7 := out 0 1 (by decide) 7 a7
    have a0 := alone (sat 1) (by decide) a7 (by decide) (up1 b7) 0 (by decide)
    have d0 : ¬ (1212 + v 0 0 ≤ a 0 (Y 0) ∧ 1212 + v 1 0 ≤ a 1 (Y 1)) := by
      intro hg
      have w : 2413 ≤ a 0 (Y 0) := hg.1
      have z : a 0 (Y 0) ≤ 1321 := by
        apply below {0,1,2,3,4,5,6,8,9} (by decide)
        intro g h
        exact alone (sat 1) (by decide) a7 (by decide) (up1 b7) g
          (by rintro rfl; revert h; decide)
      exact (by decide : ¬ 2413 ≤ 1321) (w.trans z)
    have b0 : 0 ∈ Y 1 := by
      rcases full 0 (by decide) (by decide) with hh|hh|hh|hh <;> first | exact hh | exact (a0 hh).elim | exact (n0 hh).elim | exact (d0 hh).elim
    have b1 := cover {1,2,3,4,7,8,9} (by decide) lo1 1 (by simp [b8,b9,b2,b3,b4,b7])
    have b6 := cover {2,3,4,6,7,8,9} (by decide) lo1 6 (by simp [b8,b9,b2,b3,b4,b7])
    have l : 122 ≤ a 2 (Y 2) := demand (sat 2) 1 (by decide) b6 {0,1}
      (by simp [insert_subset_iff,b0,b1]) (by decide)
    exact (by decide : ¬ 122 ≤ 114) (l.trans up2)
  · have a7 := out 1 0 (by decide) 7 b7
    have b1 := alone (sat 0) (by decide) b7 (by decide) (up0 a7) 1 (by decide)
    have d1 : ¬ (1212 + v 0 1 ≤ a 0 (Y 0) ∧ 1212 + v 1 1 ≤ a 1 (Y 1)) := by
      intro hg
      have w : 2413 ≤ a 1 (Y 1) := hg.2
      have z : a 1 (Y 1) ≤ 1321 := by
        apply below {0,1,2,3,4,5,6,8,9} (by decide)
        intro g h
        exact alone (sat 0) (by decide) b7 (by decide) (up0 a7) g
          (by rintro rfl; revert h; decide)
      exact (by decide : ¬ 2413 ≤ 1321) (w.trans z)
    have a1 : 1 ∈ Y 0 := by
      rcases full 1 (by decide) (by decide) with hh|hh|hh|hh <;> first | exact hh | exact (b1 hh).elim | exact (n1 hh).elim | exact (d1 hh).elim
    have a0 := cover {0,2,3,4,7,8,9} (by decide) lo0 0 (by simp [a8,a9,a2,a3,a4,a7])
    have a5 := cover {2,3,4,5,7,8,9} (by decide) lo0 5 (by simp [a8,a9,a2,a3,a4,a7])
    have l : 122 ≤ a 2 (Y 2) := demand (sat 2) 0 (by decide) a5 {0,1}
      (by simp [insert_subset_iff,a0,a1]) (by decide)
    exact (by decide : ¬ 122 ≤ 114) (l.trans up2)
  · have a7 := out 2 0 (by decide) 7 c7
    exact alone (sat 0) (by decide) c7 (by decide) (up0 a7) 2 (by decide) c2
  · have z : a 0 (Y 0) ≤ 1216 := up0 (by
      intro h
      have gt : 2533 ≤ a 1 (Y 1) := d7.2
      exact (by decide : ¬ 2533 ≤ 1216) (gt.trans (up1 (out 0 1 (by decide) 7 h))))
    have gt : 2533 ≤ a 0 (Y 0) := d7.1
    exact (by decide : ¬ 2533 ≤ 1216) (gt.trans z)

end EfxFresh
namespace EfxHalf
open Finset Sum
variable {k : ℕ}
def D : R k := inl 3
lemma sumD (S : Finset (G k)) : val D S =
    (if inl 8 ∈ S then 1 else 0) + (if inl 9 ∈ S then 1 else 0) := by
  have f (g : G k) : weight D g =
      (if g = inl 8 then 1 else 0) + (if g = inl 9 then 1 else 0) := by
    rcases g with g|⟨x,t⟩
    · by_cases e : g = 8
      · subst g; simp [weight,D,base]
      simp [D,weight,base,e]
    · cases t <;> simp [D,weight,top]
  simp only [val,score,f,sum_add_distrib,sum_ite_eq']
lemma sumK (i : Fin k) (S : Finset (G k)) : val (inr i) S =
    (if inl 8 ∈ S then 3 else 0) +
    (if key i true ∈ S then 2 else 0) + (if key i false ∈ S then 2 else 0) := by
  have f (g : G k) : weight (inr i) g =
      (if g = inl 8 then 3 else 0) +
      (if g = key i true then 2 else 0) + (if g = key i false then 2 else 0) := by
    rcases g with g|⟨j,b⟩
    · simp [weight,key]
    · cases b <;> simp [weight,key,eq_comm]
  simp only [val,score,f,sum_add_distrib,sum_ite_eq']
variable {Y : R k → Finset (G k)}
lemma lock (dis : sep Y) (ok : sat weight Y) (h8 : inl 8 ∈ Y D) (h9 : inl 9 ∈ Y D)
    (i : Fin k) (t : Bool) : key i t ∈ Y (inr i) := by
  have a := ok (inr i) D (by simp [D]) (inl 9) h9
  change val (inr i) _ ≤ val (inr i) _ at a
  have hn := dis D (inr i) (by simp [D]) _ h8
  have b : 3 ≤ val (inr i) (Y (inr i)) := by
    apply le_trans _ a
    rw [sumK, if_pos (by simp [h8])]
    omega
  rw [sumK,if_neg hn] at b
  cases t <;> split_ifs at b <;> first | assumption | omega
def pull (Y : R k → Finset (G k)) (i : Fin 4) : Finset (Fin 10) :=
  univ.filter (fun g => inl g ∈ Y (inl i))
@[simp] lemma get {i : Fin 4} {g : Fin 10} : g ∈ pull Y i ↔ inl g ∈ Y (inl i) := by
  simp [pull]
lemma read (i : Fin 4) (hi : i ≠ 3) (S : Finset (Fin 10)) :
    val (inl i : R k) (old S) = EfxFresh.a i S := by
  rw [oo]; simp [cost,base,hi,EfxFresh.a]
lemma loss (Y : R k → Finset (G k)) (dis : sep Y) (all : allGoods Y) (hy : sat weight Y) :
    2 * val D (Y D) ≤ val (D : R k) (lift EfxFresh.Y0 D) := by
  have hx : val (D : R k) (lift EfxFresh.Y0 D) = 2 := by
    change val (inl 3 : R k) (old (EfxFresh.Y0 3)) = 2
    rw [oo]; decide
  rw [hx,sumD]
  by_contra! hn
  have h8 : inl 8 ∈ Y D := by split_ifs at hn <;> first | assumption | omega
  have h9 : inl 9 ∈ Y D := by split_ifs at hn <;> first | assumption | omega
  have lk := lock dis hy h8 h9
  have repr (i : Fin 4) : Y (inl i) = old (pull Y i) := by
    ext g
    rcases g with g|⟨j,t⟩
    · simp
    · exact iff_of_false (dis (inr j) (inl i) (by simp) _ (lk j t)) ro
  have out : EfxFresh.Out (pull Y) := by
    intro i j ne g hi hj
    exact dis (inl i) (inl j) (by simp [ne]) _ (get.mp hi) (get.mp hj)
  have b8 : 8 ∈ pull Y 3 := get.mpr h8
  have b9 : 9 ∈ pull Y 3 := get.mpr h9
  refine EfxFresh.projected (pull Y) out ?_ b8 b9 ?_
  · intro i j ne g hg
    by_cases e : i = 3
    · subst i
      have l : 200 ≤ EfxFresh.a 3 (pull Y 3) :=
        le_trans (by decide : 200 ≤ EfxFresh.a 3 {8,9}) (EfxFresh.mono 3 (by simp [insert_subset_iff,b8,b9]))
      refine le_trans ?_ l
      apply EfxFresh.below {8,9} (by decide)
      simp [-get,out 3 j ne _ b8,out 3 j ne _ b9]
    have h := hy (inl i) (inl j) (by simp [ne]) (inl g) (get.mp hg)
    have erase : (old (k:=k) (pull Y j)).erase (inl g) = old ((pull Y j).erase g) := by
      ext (x|x) <;> simp
    change val (inl i) _ ≤ val (inl i) _ at h
    rw [repr,repr,erase,read i e,read i e] at h
    exact h
  intro g g8 g9
  obtain ⟨j,hg⟩ := all (inl g)
  have force (x y : G k) (hx : x ∈ Y j) (hy' : y ∈ Y j)
      (hne : ∀ i : Fin 4, i ≠ 3 → inl i ≠ j)
      (hxy : x ≠ y) (hxg : x ≠ inl g) (hyg : y ≠ inl g)
      (wt : ∀ i : Fin 4, i ≠ 3 → weight (inl i) x = top i)
      (i : Fin 4) (hi : i ≠ 3) :
      top i + EfxFresh.v i g ≤ EfxFresh.a i (pull Y i) := by
    have h := hy (inl i) j (hne i hi) y hy'
    change val (inl i) _ ≤ val (inl i) _ at h
    rw [repr i,read i hi] at h
    refine le_trans ?_ h
    have sub : ({x,inl g} : Finset (G k)) ⊆ (Y j).erase y := by
      simp [insert_subset_iff,hx,hg,hxy,Ne.symm hyg]
    apply le_trans _ (sum_le_sum_of_subset sub)
    simp [hxg,wt i hi,show weight (k:=k) (inl i) (inl g) = EfxFresh.v i g from by simp [weight,base,hi]]
  rcases j with j|j
  · have cases : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases cases j with rfl|rfl|rfl|rfl
    · exact Or.inl (get.mpr hg)
    · exact Or.inr (Or.inl (get.mpr hg))
    · exact Or.inr (Or.inr (Or.inl (get.mpr hg)))
    · have f := force (inl 8) (inl 9) h8 h9 (by simp) (by simp)
        (by simpa using Ne.symm g8) (by simpa using Ne.symm g9) (by intro i hi; simp [weight,top,base,hi])
      exact Or.inr (Or.inr (Or.inr ⟨f 0 (by decide),f 1 (by decide)⟩))
  · have f := force (key j true) (key j false) (lk j true) (lk j false)
      (by simp) (by simp [key]) (by simp [key]) (by simp [key]) (by simp [key,weight])
    exact Or.inr (Or.inr (Or.inr ⟨f 0 (by decide),f 1 (by decide)⟩))
end EfxHalf
open EfxHalf

theorem efx_envy_free_exact_half_loss (n : ℕ) (hn : 4 ≤ n) :
    ∃ (u : Fin n → Fin (2 * n + 2) → ℝ) (X : Fin n → Finset (Fin (2 * n + 2))) (d : Fin n),
      (∀ i g, 0 ≤ u i g) ∧ is_partial_allocation X ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) ∧
      (∃ σ, is_efx_goods u σ ∧
        2 * additive_valuation (u d) (bundle_of σ d) = additive_valuation (u d) (X d)) ∧
      ∀ σ, is_efx_goods u σ →
        2 * additive_valuation (u d) (bundle_of σ d) ≤ additive_valuation (u d) (X d) := by
  let k := n - 4
  let a : R k ≃ Fin n := Fintype.equivFinOfCardEq (by simp [R,k]; omega)
  let b : G k ≃ Fin (2 * n + 2) := Fintype.equivFinOfCardEq (by simp [G,k]; omega)
  refine transfer a b weight (lift EfxFresh.Y0) D (separate _ ?_) spare ef
    ⟨lift done,separate _ ?_,complete,ok,?_⟩ loss
  · unfold EfxFresh.Out; decide
  · unfold EfxFresh.Out; decide
  · change 2 * val (Sum.inl 3 : R k) (old (done 3)) = val (Sum.inl 3) (old (EfxFresh.Y0 3))
    rw [oo,oo]; decide
