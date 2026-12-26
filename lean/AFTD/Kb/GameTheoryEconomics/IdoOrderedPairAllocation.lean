import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.FiniteUnenviedPermutation
import AFTD.Kb.GameTheoryEconomics.IsIdenticallyOrdered
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ido_ordered_pair_allocation

Topic: fair_division   Node: d64414359a1d

Provenance: helper lemma. Helper for the 4/5 endpoint of OP-3131, arXiv:2612.06515, Theorem 4.1 at β = 1. Uses the ordered insertion argument and the exchange in Lemma 4.3 for two goods.

For at least two agents with nonnegative additive valuations in common decreasing order there is an EFX allocation in which, for every two-good bundle and every agent valuation, each bundle contains a good at least as valuable as the larger good of the pair or is worth at least twice the smaller good.
-/

namespace IDOStep
open Finset
variable {m n : ℕ} {u : Fin n → Fin m → ℝ} {k : ℕ}
    {X : Fin n → Finset (Fin m)}

def ready (u : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (j : Fin n) : Prop :=
  ∀ i, (∑ x ∈ X j, u i x) ≤ ∑ x ∈ X i, u i x

theorem choose_ready (hu : ∀ i g, 0 ≤ u i g) (hr : is_identically_ordered u)
    (hex : ∃ j, ready u X j) :
    ∃ j, ready u X j ∧ ∀ a, X j = {a} → ∀ i,
      (∃ h ∈ X i, h ≤ a) ∨ 2 ≤ (X i).card := by
  classical
  by_cases hem : ∃ i, X i = ∅
  · obtain ⟨j,hj⟩ := hem
    refine ⟨j, ?_, ?_⟩
    · intro i
      rw [hj, sum_empty]
      exact sum_nonneg fun x _ => hu i x
    · intro a ha
      simp [hj] at ha
  obtain ⟨j,hj⟩ := hex
  by_cases hsj : ∃ x, X j = {x}
  · obtain ⟨x,hx⟩ := hsj
    let S := univ.filter fun y => ∃ l, X l = {y}
    have memS : ∀ y, y ∈ S ↔ ∃ l, X l = {y} := by simp [S]
    have hxs := (memS x).mpr ⟨j,hx⟩
    have hne : S.Nonempty := ⟨_,hxs⟩
    obtain ⟨l,hl⟩ := (memS _).mp (max'_mem S hne)
    refine ⟨l, ?_, ?_⟩
    · intro i
      refine le_trans ?_ (hj i)
      rw [hl, hx, sum_singleton, sum_singleton]
      exact hr i (le_max' S x hxs)
    · intro a ha i
      by_cases hi : 2 ≤ (X i).card
      · exact Or.inr hi
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (show X i ≠ ∅ from
        fun h => hem ⟨i,h⟩))
      obtain ⟨y,hy⟩ := card_eq_one.mp (show (X i).card = 1 by omega)
      have he : S.max' hne = a := singleton_inj.mp (hl.symm.trans ha)
      refine Or.inl ⟨y,by simp [hy],?_⟩
      rw [← he]
      exact le_max' S y ((memS y).mpr ⟨i,hy⟩)
  · exact ⟨j,hj,fun a ha => (hsj ⟨a,ha⟩).elim⟩

structure Good (u : Fin n → Fin m → ℝ) (k : ℕ) (X : Fin n → Finset (Fin m)) : Prop where
  placed : ∀ g : Fin m, (∃ j, g ∈ X j) ↔ g.val < k
  sep : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  efx : ∀ i j g, g ∈ X j → (∑ x ∈ (X j).erase g, u i x) ≤ ∑ x ∈ X i, u i x
  pair : ∀ i j t a b, a ≠ b → X j = {a,b} → u t b ≤ u t a →
    (∃ h ∈ X i, u t a ≤ u t h) ∨ 2 * u t b ≤ ∑ x ∈ X i, u t x

theorem perm_good (hX : Good u k X) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, (∑ x ∈ X i, u i x) ≤ ∑ x ∈ X (p i), u i x) :
    Good u k (fun i => X (p i)) := by
  constructor
  · intro g
    rw [← hX.placed g]
    exact ⟨fun ⟨i,hi⟩ => ⟨p i,hi⟩, fun ⟨j,hj⟩ => ⟨p.symm j,by simpa using hj⟩⟩
  · exact fun i j hij => hX.sep _ _ (p.injective.ne hij)
  · exact fun i j g hg => (hX.efx i (p j) g hg).trans (hp i)
  · exact fun i j => hX.pair (p i) (p j)

theorem pair_insert {A : Finset (Fin m)} {v : Fin m → ℝ} (hr : Antitone v)
    {g a b : Fin m} (hnew : g ∉ A) (hold : ∀ x ∈ A, x ≤ g)
    (hab : a ≠ b) (h : insert g A = {a,b}) (hle : v b ≤ v a) :
    ∃ z, A = {z} ∧ v a ≤ v z ∧ v b ≤ v g := by
  have hg : g ∈ ({a,b} : Finset (Fin m)) := h ▸ mem_insert_self g A
  have her := congrArg (fun s : Finset (Fin m) => s.erase g) h
  rw [erase_insert hnew] at her
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl
  · have hA : A = {b} := by simpa [hab] using her
    exact ⟨b,hA,hr (hold b (by simp [hA])),hle⟩
  · rw [pair_comm a g] at her
    have hA : A = {a} := by simpa [hab.symm] using her
    exact ⟨a,hA,le_rfl,le_rfl⟩


theorem insert_good (hu : ∀ i g, 0 ≤ u i g) (hr : is_identically_ordered u)
    (hX : Good u k X) (hk : k < m) (s : Fin n) (hs : ready u X s)
    (hbase : ∀ a, X s = {a} → ∀ i, (∃ h ∈ X i, h ≤ a) ∨ 2 ≤ (X i).card) :
    ∃ Y, Good u (k + 1) Y := by
  classical
  let g : Fin m := ⟨k,hk⟩
  let Y := fun i => if i = s then insert g (X i) else X i
  have hold : ∀ i, ∀ x ∈ X i, x ≤ g := by
    intro i x hx
    exact Fin.le_def.mpr (Nat.le_of_lt ((hX.placed _).mp ⟨i,hx⟩))
  have hnew : ∀ i, g ∉ X i := fun i h =>
    Nat.lt_irrefl k ((hX.placed g).mp ⟨i,h⟩)
  have hmem : ∀ i x, x ∈ Y i ↔ x ∈ X i ∨ x = g ∧ i = s := by
    intro i x
    by_cases h : i = s <;> simp [Y,h,or_comm]
  have hsub : ∀ i, X i ⊆ Y i := fun i x hx => (hmem i x).mpr (.inl hx)
  have hmon : ∀ i t, (∑ x ∈ X i, u t x) ≤ ∑ x ∈ Y i, u t x :=
    fun i t => sum_le_sum_of_subset_of_nonneg (hsub i) fun x _ _ => hu t x
  refine ⟨Y, ?_⟩
  constructor
  · intro x
    constructor
    · rintro ⟨i,hi⟩
      rcases (hmem i x).mp hi with hx | ⟨rfl,_⟩
      · exact Nat.lt_succ_of_lt ((hX.placed x).mp ⟨i,hx⟩)
      · exact Nat.lt_succ_self _
    · intro hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | h
      · obtain ⟨i,hi⟩ := (hX.placed x).mpr h
        exact ⟨i,hsub i hi⟩
      · exact ⟨s,(hmem s x).mpr (.inr ⟨Fin.ext h,rfl⟩)⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases (hmem i x).mp hi with hi | ⟨hi,his⟩ <;>
      rcases (hmem j x).mp hj with hj | ⟨hj,hjs⟩
    · exact disjoint_left.mp (hX.sep i j hij) hi hj
    · exact hnew i (hj ▸ hi)
    · exact hnew j (hi ▸ hj)
    · exact hij (his.trans hjs.symm)
  · intro i j x hx
    refine le_trans ?_ (hmon i i)
    by_cases hj : j = s
    · subst j
      have hxg : u i g ≤ u i x := by
        rcases (hmem s x).mp hx with hx | ⟨rfl,_⟩
        · exact hr i (hold s x hx)
        · exact le_rfl
      have ht := sum_erase_add (Y s) (u i) hx
      have hy : Y s = insert g (X s) := by simp [Y]
      rw [hy, sum_insert (hnew s)] at ht
      rw [hy]
      linarith only [hs i, hxg, ht]
    · have hy : Y j = X j := by simp [Y,hj]
      rw [hy] at hx ⊢
      exact hX.efx i j x hx
  · intro i j t a b hab heq hle
    suffices aux : (∃ h ∈ X i, u t a ≤ u t h) ∨ 2 * u t b ≤ ∑ x ∈ X i, u t x by
      rcases aux with ⟨h,hh,ht⟩ | h
      · exact Or.inl ⟨h,hsub i hh,ht⟩
      · exact Or.inr (h.trans (hmon i t))
    by_cases hj : j = s
    · subst j
      have hy : Y s = insert g (X s) := by simp [Y]
      rw [hy] at heq
      obtain ⟨z,hz,ha,hb⟩ := pair_insert (hr t) (hnew s) (hold s) hab heq hle
      rcases hbase z hz i with ⟨h,hh,hleh⟩ | hi
      · exact Or.inl ⟨h,hh,ha.trans (hr t hleh)⟩
      · right
        obtain ⟨x,hx,y,hy',hxy⟩ := one_lt_card.mp hi
        have sub : ({x,y} : Finset (Fin m)) ⊆ X i := insert_subset hx (singleton_subset_iff.mpr hy')
        have hs' := sum_le_sum_of_subset_of_nonneg (f := u t) sub (fun z _ _ => hu t z)
        simp only [sum_pair hxy] at hs'
        linarith only [hb, hr t (hold i x hx), hr t (hold i y hy'), hs']
    · have hy : Y j = X j := by simp [Y,hj]
      rw [hy] at heq
      exact hX.pair i j t a b hab heq hle

theorem build (hn : 2 ≤ n) (hu : ∀ i g, 0 ≤ u i g) (hr : is_identically_ordered u)
    (k : ℕ) (hk : k ≤ m) : ∃ X, Good u k X := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => ∅, ?_⟩
    constructor
    · simp
    · simp
    · simp
    · intros i j t a b hab h
      have hm : a ∈ ({a,b} : Finset (Fin m)) := mem_insert_self _ _
      rw [← h] at hm
      exact (notMem_empty a hm).elim
  | succ k ih =>
    obtain ⟨X,hX⟩ := ih (by omega)
    let : NeZero n := ⟨by omega⟩
    obtain ⟨p,hp,hex⟩ := finite_unenvied_permutation (fun i j => ∑ x ∈ X j, u i x)
    obtain ⟨s,hs,hb⟩ := choose_ready (X := fun i => X (p i)) hu hr hex
    exact insert_good hu hr (perm_good hX p hp) hk s hs hb

end IDOStep

theorem ido_ordered_pair_allocation {m n : ℕ} (hn : 2 ≤ n) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (hr : is_identically_ordered u) :
    ∃ σ : Fin m → Fin n, is_efx_goods u σ ∧
      ∀ i j t a b, a ≠ b → bundle_of σ j = {a,b} → u t b ≤ u t a →
        (∃ h ∈ bundle_of σ i, u t a ≤ u t h) ∨
          2 * u t b ≤ ∑ x ∈ bundle_of σ i, u t x := by
  classical
  obtain ⟨X,hX⟩ := IDOStep.build hn hu hr m le_rfl
  have owns : ∀ g : Fin m, ∃ i, g ∈ X i := fun g => (hX.placed g).mpr g.isLt
  choose σ hσ using owns
  have hb (i : Fin n) : bundle_of σ i = X i := by
    ext g
    simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact hσ g
    · intro hg
      by_contra h
      exact Finset.disjoint_left.mp (hX.sep _ _ h) (hσ g) hg
  refine ⟨σ, ?_, ?_⟩
  · intro i j _ g hg
    rw [hb j] at hg
    rw [hb i, hb j]
    exact hX.efx i j g hg
  · intro i j t a b
    rw [hb i, hb j]
    exact hX.pair i j t a b
