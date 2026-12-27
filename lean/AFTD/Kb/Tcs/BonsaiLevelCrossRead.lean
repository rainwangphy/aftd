import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiLevelStopMatch
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiLeafChainWindow

/-!
# bonsai_level_cross_read

Topic: combinatorics   Node: 053f26c0a4e3

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Read branch counts one row at a time.

Let ancestor orders A,B on Fin n have at most L leaves apiece. At a depth d>L suppose every vertex within L levels strictly above d has outdegree one in each order. If row i≥3 of the hook form difference vanishes, the two orders have equal sums at depth d of the numbers of i-vertex ideals in descendant subtrees that meet at least two child subtrees.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFar
open Finset Polynomial BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {n d L i j m : ℕ} {A B : Fin n → Fin n → Prop} {x y r : Fin n}

/- Ideals of a subtree. -/

lemma cross_ideals_mul (ha : is_bonsai_ancestor_order A) {U V : Finset (Fin n)}
    (a : BonsaiLeaf.apart A U V) (dj : Disjoint U V) :
    BonsaiIdeals.ideals A (U ∪ V) = BonsaiIdeals.ideals A U * BonsaiIdeals.ideals A V := by
  rw [← BonsaiIdeals.recover ha, ← BonsaiIdeals.recover ha, ← BonsaiIdeals.recover ha,
    BonsaiLeaf.mul_form a dj, card_union_of_disjoint dj, map_mul,
    coeff_mul_add_eq_of_natDegree_le (BonsaiIdeals.forest_degree ha U)
      (BonsaiIdeals.forest_degree ha V)]

lemma cross_ideals_kids (ha : is_bonsai_ancestor_order A) (x : Fin n)
    (U : Finset (Fin n)) (hs : U ⊆ kids A x) :
    BonsaiIdeals.ideals A (U.biUnion (lower A)) = ∏ y ∈ U, I A y := by
  induction U using Finset.induction_on with
  | empty =>
    have e : (∅ : Finset (Fin n)).biUnion (lower A) = ∅ := by simp
    rw [e, ← BonsaiIdeals.recover ha, BonsaiLeaf.empty]
    simp
  | @insert y U hy ih =>
    have ky := hs (mem_insert_self y U)
    have hu : U ⊆ kids A x := fun _ h => hs (mem_insert_of_mem h)
    have a : BonsaiLeaf.apart A (lower A y) (U.biUnion (lower A)) := by
      intro z hz t ht
      obtain ⟨w, hw, hwt⟩ := mem_biUnion.mp ht
      have ne : y ≠ w := fun e => hy (e.symm ▸ hw)
      have de := (mem_kids.mp ky).1.trans (mem_kids.mp (hu hw)).1.symm
      exact ⟨fun e => ne (ancestor_eq ha (ha.2.2.1 _ _ _ (lo.mp hz) e) (lo.mp hwt) de),
        fun e => ne (ancestor_eq ha (lo.mp hz) (ha.2.2.1 _ _ _ (lo.mp hwt) e) de)⟩
    have dj : Disjoint (lower A y) (U.biUnion (lower A)) :=
      disjoint_left.mpr fun z hz ht => (a z hz z ht).1 (ha.1 z)
    rw [biUnion_insert, cross_ideals_mul ha a dj, ih hu, prod_insert hy] <;> rfl

lemma I_eq (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    I A x = 1 + X * ∏ y ∈ kids A x, I A y := by
  have hx : x ∈ lower A x := lo.mpr (ha.1 x)
  change BonsaiIdeals.ideals A (lower A x) = _
  rw [BonsaiIdeals.tree_ideals ha hx (fun _ h => lo.mp h), lower_kids ha x,
      cross_ideals_kids ha x _ (Subset.refl _), add_comm]

/- Every site has the same high coefficients as a shifted subtree form. -/

def crossForm (A : Fin n → Fin n → Prop) (x : Fin n) : BonsaiLeaf.Plane :=
  BonsaiLeaf.blank (side A x).card * BonsaiLeaf.form A (lower A x)

lemma cross_size (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    (side A x).card + (lower A x).card + dep A x = n+1 := by
  have e : lower A x ∩ upper A x = {x} := by
    ext y
    simp only [mem_inter, lo, up, mem_singleton]
    exact ⟨fun h => ha.2.1 y x h.2 h.1, fun h => by subst y; exact ⟨ha.1 x, ha.1 x⟩⟩
  have u : side A x ∪ (lower A x ∪ upper A x) = univ := by
    ext y
    simp only [mem_union, sd, lo, up, mem_univ, iff_true]
    tauto
  have dj : Disjoint (side A x) (lower A x ∪ upper A x) := by
    apply disjoint_left.mpr
    intro y hy h
    exact (mem_union.mp h).elim (fun p => (sd.mp hy).1 (lo.mp p))
      (fun p => (sd.mp hy).2 (up.mp p))
  have q := card_union_add_card_inter (lower A x) (upper A x)
  rw [e, card_singleton] at q
  have s := card_union_of_disjoint dj
  rw [u, card_univ, Fintype.card_fin] at s
  unfold dep
  omega

lemma cross_miss (ha : is_bonsai_ancestor_order A) (x : Fin n)
    {T : Finset (Fin n)} (st : T ⊆ lower A x) (nt : T.Nonempty) :
    BonsaiLeaf.miss A univ T = side A x ∪ BonsaiLeaf.miss A (lower A x) T ∧
    Disjoint (side A x) (BonsaiLeaf.miss A (lower A x) T) := by
  refine ⟨?_, disjoint_left.mpr fun _ h ht => (sd.mp h).1 (lo.mp (mem_filter.mp ht).1)⟩
  ext z
  simp only [BonsaiLeaf.miss, mem_filter, mem_univ, true_and, mem_union, sd, lo]
  constructor
  · intro h
    by_cases a : A x z
    · exact .inr ⟨a,h⟩
    obtain ⟨w, hw⟩ := nt
    exact .inl ⟨a, fun b => h w hw (ha.2.2.1 _ _ _ b (lo.mp (st hw)))⟩
  · rintro (h|h)
    · exact fun y hy => noncross ha (sd.mpr h) (lo.mp (st hy))
    · exact h.2

lemma cross_site (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    BonsaiLeaf.site A univ x =
      crossForm A x - BonsaiLeaf.blank ((side A x).card + (lower A x).card) := by
  have e (T : Finset (Fin n)) (ht : T ∈ (lower A x).powerset) :
      (if T = ∅ then (0 : BonsaiLeaf.Plane) else
        if ∀ y ∈ T, A x y then BonsaiLeaf.term A univ T else 0) =
      BonsaiLeaf.blank (side A x).card * BonsaiLeaf.term A (lower A x) T -
        if T = ∅ then BonsaiLeaf.blank ((side A x).card + (lower A x).card) else 0 := by
    have s := mem_powerset.mp ht
    rcases T.eq_empty_or_nonempty with rfl | nt
    · simp [BonsaiLeaf.blank, BonsaiLeaf.term, BonsaiLeaf.miss, pow_add]
    obtain ⟨eq, dj⟩ := cross_miss ha x s nt
    rw [if_neg nt.ne_empty, if_pos (show ∀ y ∈ T, A x y from fun _ h => lo.mp (s h)),
      if_neg nt.ne_empty, sub_zero]
    simp only [BonsaiLeaf.term, BonsaiLeaf.blank, eq, card_union_of_disjoint dj, pow_add, map_mul]
    ring
  rw [BonsaiLeaf.enlarge (U := lower A x) (subset_univ _) (fun _ _ a => lo.mpr a),
    sum_congr rfl e, sum_sub_distrib, ← Finset.mul_sum]
  simp [crossForm, BonsaiLeaf.form]

/- Read one entry after sorting by total degree. -/

def crossEntry (p : BonsaiLeaf.Plane) (m i : ℕ) : ℤ :=
  ((BonsaiIdeals.stretch p).coeff m).coeff i

lemma cross_sub (p q : BonsaiLeaf.Plane) (m i : ℕ) :
    crossEntry (p-q) m i = crossEntry p m i - crossEntry q m i := by
  simp only [crossEntry, map_sub, coeff_sub]

lemma cross_sum {α : Type} (s : Finset α) (f : α → BonsaiLeaf.Plane) (m i : ℕ) :
    crossEntry (∑ x ∈ s, f x) m i = ∑ x ∈ s, crossEntry (f x) m i := by
  simp only [crossEntry, map_sum, finsetSum_coeff]

lemma cross_X (p : BonsaiLeaf.Plane) (m i : ℕ) :
    crossEntry (X*p) (m+1) (i+1) = crossEntry p m i := by
  unfold crossEntry
  rw [map_mul, BonsaiIdeals.stretchX, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_X_mul]

lemma cross_C (p : BonsaiLeaf.Base) (m : ℕ) (hi : 0 < i) :
    crossEntry (C p) m i = 0 := by
  unfold crossEntry
  rw [BonsaiIdeals.entry, coeff_C, if_neg hi.ne', coeff_zero]
  simp

lemma cross_site_read (ha : is_bonsai_ancestor_order A) (x : Fin n) (m : ℕ)
    (hi : 0 < i) : crossEntry (BonsaiLeaf.site A univ x) m i =
      crossEntry (crossForm A x) m i := by
  rw [cross_site ha, cross_sub, BonsaiLeaf.blank, cross_C _ _ hi, sub_zero]

lemma cross_stretch (A : Fin n → Fin n → Prop) (x : Fin n) :
    BonsaiIdeals.stretch (crossForm A x) =
      X^(side A x).card * BonsaiIdeals.stretch (BonsaiLeaf.form A (lower A x)) := by
  rw [crossForm, BonsaiLeaf.blank, map_mul, BonsaiIdeals.stretchC, Polynomial.map_pow,
    Polynomial.map_X]

lemma cross_top (ha : is_bonsai_ancestor_order A) (x : Fin n)
    (e : m + dep A x = n+1) (i : ℕ) :
    crossEntry (crossForm A x) m i = (I A x).coeff i := by
  have sz := cross_size ha x
  unfold crossEntry I
  rw [cross_stretch, show m = (lower A x).card + (side A x).card by omega,
      coeff_X_pow_mul, BonsaiIdeals.recover ha]

lemma cross_off (ha : is_bonsai_ancestor_order A) (hl : (BonsaiLeaf.tips A univ).card ≤ L)
    (x : Fin n) (e : m + dep A x + L < n+1 ∨ n+1 < m + dep A x) (i : ℕ) :
    crossEntry (crossForm A x) m i = 0 := by
  have ht : BonsaiLeaf.tips A (lower A x) ⊆ BonsaiLeaf.tips A univ := by
    intro y hy
    obtain ⟨ly, tip⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, fun z _ a =>
      tip z (lo.mpr (ha.2.2.1 _ _ _ (lo.mp ly) a)) a⟩
  have sz := cross_size ha x
  unfold crossEntry
  rw [cross_stretch, coeff_X_pow_mul']
  split
  · rename_i le
    have z : (BonsaiIdeals.stretch (BonsaiLeaf.form A (lower A x))).coeff
        (m-(side A x).card) = 0 := by
      by_contra ne
      have := BonsaiIdeals.forest_band ha ((card_le_card ht).trans hl) ne
      omega
    rw [z, coeff_zero]
  · rw [coeff_zero]

lemma cross_unary (ha : is_bonsai_ancestor_order A) (x : Fin n)
    (hy : kids A x = {y}) (m i : ℕ) :
    crossEntry (crossForm A x) (m+1) (i+1) = crossEntry (crossForm A y) m i := by
  have ky : y ∈ kids A x := by rw [hy]; simp
  have de := (mem_kids.mp ky).1
  have hx : x ∈ lower A x := lo.mpr (ha.1 x)
  have eq : (lower A x).erase x = lower A y := by
    rw [lower_kids ha, hy, singleton_biUnion]
  have sides : (side A x).card = (side A y).card := by
    have s := cross_size ha x
    have t := cross_size ha y
    have e := card_erase_add_one hx
    rw [eq] at e
    omega
  have step : crossForm A x =
      X * crossForm A y + C (X^(side A y).card * ((X-1) * X^(lower A y).card)) := by
    unfold crossForm
    rw [BonsaiLeaf.tree_form ha hx (fun _ h => lo.mp h), sides, eq]
    simp only [BonsaiLeaf.blank, map_mul]
    ring
  rw [step]
  have h : crossEntry (C (X^(side A y).card * ((X-1) * X^(lower A y).card))) (m+1) (i+1) = 0 :=
    cross_C _ _ (Nat.succ_pos _)
  have add (p q : BonsaiLeaf.Plane) :
      crossEntry (p+q) (m+1) (i+1) = crossEntry p (m+1) (i+1) + crossEntry q (m+1) (i+1) := by
    simp only [crossEntry, map_add, coeff_add]
  rw [add, h, add_zero, cross_X]

lemma cross_R (A : Fin n → Fin n → Prop) (x : Fin n) (hi : 0 < i) :
    (R A x).coeff (i+1) = (I A x).coeff (i+1) - ∑ y ∈ kids A x, (I A y).coeff i := by
  simp only [R, coeff_sub, coeff_X_mul, finsetSum_coeff]
  simp [coeff_one, coeff_X, hi.ne', show i+1 ≠ 1 by omega]

lemma cross_local (ha : is_bonsai_ancestor_order A)
    (hl : (BonsaiLeaf.tips A univ).card ≤ L) (hi : 0 < i) (md : m+d = n)
    (a : ∀ x, dep A x < d → d ≤ dep A x + L → ¬stop A x) (x : Fin n) :
    crossEntry (crossForm A x) (m+1) (i+1) -
      ∑ y ∈ kids A x, crossEntry (crossForm A y) m i =
    if dep A x = d then (R A x).coeff (i+1) else 0 := by
  by_cases e : dep A x = d
  · rw [if_pos e, cross_top (m := m+1) ha x (by omega), cross_R A x hi]
    congr 1
    apply sum_congr rfl
    intro y hy
    have := (mem_kids.mp hy).1
    exact cross_top ha y (by omega) i
  rw [if_neg e]
  by_cases near : dep A x < d ∧ d ≤ dep A x + L
  · have one : (kids A x).card = 1 := by
      by_contra ne
      exact a x near.1 near.2 ne
    obtain ⟨y, hy⟩ := card_eq_one.mp one
    rw [cross_unary ha x hy, hy, sum_singleton, sub_self]
  have z : ∑ y ∈ kids A x, crossEntry (crossForm A y) m i = 0 := by
    apply sum_eq_zero
    intro y hy
    have := (mem_kids.mp hy).1
    exact cross_off ha hl y (by omega) i
  rw [z, sub_zero]
  exact cross_off ha hl x (by omega) (i+1)

lemma cross_sum_kids (ha : is_bonsai_ancestor_order A) (hr : ∀ y, A r y) (f : Fin n → ℤ) :
    ∑ x : Fin n, f x = f r + ∑ x : Fin n, ∑ y ∈ kids A x, f y := by
  have dep_r : dep A r = 1 :=
    mem_level.mp (show r ∈ level A 1 by rw [root_level ha hr]; simp)
  have e : univ.erase r = univ.biUnion (kids A) := by
    ext y
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, true_and, mem_kids]
    constructor
    · intro ne
      have lt := dep_lt ha (hr y) ne.symm
      obtain ⟨x, ⟨dx, hx⟩, _⟩ := ancestor_at ha y (dep A y-1) (by omega) (by omega)
      exact ⟨x, by omega, hx⟩
    · rintro ⟨x, dx, _⟩ h
      have := dep_pos ha x
      subst y
      omega
  have dj : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) (kids A) := by
    intro x _ y _ ne
    exact disjoint_kids ha ne
  rw [← add_sum_erase _ f (mem_univ r), e, sum_biUnion dj]

lemma cross_read_one (ha : is_bonsai_ancestor_order A)
    (hl : (BonsaiLeaf.tips A univ).card ≤ L) (ld : L < d)
    (hi : 0 < i) (md : m + d = n)
    (a : ∀ x, dep A x < d → d ≤ dep A x + L → ¬stop A x) :
    crossEntry ((X-1)*BonsaiLeaf.H A univ) (m+1) (i+1) = -(total A d).coeff (i+1) := by
  obtain ⟨r, hr⟩ := ha.2.2.2.1
  have dep_r : dep A r = 1 :=
    mem_level.mp (show r ∈ level A 1 by rw [root_level ha hr]; simp)
  have zero : crossEntry (crossForm A r) m i = 0 := cross_off ha hl r (by omega) i
  rw [sub_mul, one_mul, cross_sub, cross_X, BonsaiLeaf.H, cross_sum, cross_sum]
  simp_rw [cross_site_read ha _ m hi, cross_site_read ha _ (m+1) (Nat.succ_pos i)]
  rw [cross_sum_kids ha hr (fun x => crossEntry (crossForm A x) m i), zero, zero_add,
      ← neg_sub, ← sum_sub_distrib]
  simp_rw [cross_local ha hl hi md a]
  rw [total, finsetSum_coeff, level, sum_filter]

lemma read_cross (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (BonsaiLeaf.tips A univ).card ≤ L) (hr : (BonsaiLeaf.tips B univ).card ≤ L)
    (ld : L < d) (hi : 3 ≤ i)
    (a : ∀ x, dep A x < d → d ≤ dep A x + L → ¬stop A x)
    (b : ∀ x, dep B x < d → d ≤ dep B x + L → ¬stop B x)
    (blankrow : ∀ j, ((BonsaiWindow.formDiff A B).coeff i).coeff j = 0) :
    (total A d).coeff i = (total B d).coeff i := by
  by_cases hd : d ≤ n
  · obtain _ | i := i
    · omega
    have pos : 0 < i := by omega
    have e : crossEntry (BonsaiWindow.formDiff A B) (n-d+1) (i+1) = 0 := by
      unfold crossEntry
      rw [BonsaiIdeals.entry]
      split
      · exact blankrow _
      · rfl
    rw [BonsaiWindow.formDiff, mul_sub, cross_sub,
        cross_read_one ha hl ld pos (Nat.sub_add_cancel hd) a,
        cross_read_one hb hr ld pos (Nat.sub_add_cancel hd) b] at e
    exact neg_injective (sub_eq_zero.mp e)
  have empty (C : Fin n → Fin n → Prop) : level C d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hd ((mem_level.mp hx) ▸ dep_le C x)
  simp [total, empty]

end
end BonsaiFar

open Finset BonsaiFar in
theorem bonsai_level_cross_read {n i d L : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (BonsaiLeaf.tips A univ).card ≤ L) (hr : (BonsaiLeaf.tips B univ).card ≤ L)
    (ld : L < d) (hi : 3 ≤ i)
    (a : ∀ x, dep A x < d → d ≤ dep A x + L → ¬stop A x)
    (b : ∀ x, dep B x < d → d ≤ dep B x + L → ¬stop B x)
    (blankrow : ∀ j, ((BonsaiWindow.formDiff A B).coeff i).coeff j = 0) :
    (total A d).coeff i = (total B d).coeff i := by
  exact BonsaiFar.read_cross ha hb hl hr ld hi a b blankrow
