import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookLeafBalance
import AFTD.Kb.Tcs.BonsaiHookNextCounts
import AFTD.Kb.Tcs.BonsaiAlternatingHooks
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Deficit
import AFTD.Kb.Tcs.V
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# bonsai_hooks_recognize_height_two

Topic: combinatorics   Node: 6765fcdd7937

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 and Corollary 7.7. The paper checks through order 26. Compare experiment 65633 for upper hooks and the expected total number of records.

For every natural n, take two inclusive ancestor orders A and B on Fin n. Suppose every vertex in A has at most three inclusive ancestors. If their rational bonsai hook moments agree for all natural k with 2 ≤ k ≤ n, then there exists a permutation e of Fin n such that A x y holds exactly when B (e x) (e y) holds, for all x,y. There is no height assumption on B.
-/

namespace BonsaiSmallRows

open Finset
variable {n k : ℕ} {A B : Fin n → Fin n → Prop}

private theorem blocks {ι : Type} [Finite ι] (X Y : ι → Finset (Fin n))
    (hx : ∀ i j t, t ∈ X i → t ∈ X j → i=j)
    (hy : ∀ i j t, t ∈ Y i → t ∈ Y j → i=j)
    (hc : ∀ i, (X i).card = (Y i).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i t, t ∈ X i ↔ e t ∈ Y i := by
  classical
  let P := Σ i, ↥(X i)
  let a (x : P) := x.2.val
  let b (x : P) := ((X x.1).equivOfCardEq (hc x.1) x.2).val
  have ha : Function.Injective a := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change x.val = y.val at h
    have hij := hx i j x.val x.property (h.symm ▸ y.property)
    subst j
    rw [Subtype.ext h]
  have hb : Function.Injective b := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change ((X i).equivOfCardEq (hc i) x).val = ((X j).equivOfCardEq (hc j) y).val at h
    have hij := hy i j _ ((X i).equivOfCardEq (hc i) x).property
      (h.symm ▸ ((X j).equivOfCardEq (hc j) y).property)
    subst j
    rw [((X i).equivOfCardEq (hc i)).injective (Subtype.ext h)]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  refine ⟨e,fun i t => ⟨fun h => ?_,fun h => ?_⟩⟩
  · change e (a ⟨i,t,h⟩) ∈ Y i
    rw [he]
    exact ((X i).equivOfCardEq (hc i) ⟨t,h⟩).property
  · obtain ⟨x,hx'⟩ := ((X i).equivOfCardEq (hc i)).surjective ⟨e t,h⟩
    have et := he ⟨i,x⟩
    change e x.val = ((X i).equivOfCardEq (hc i) x).val at et
    rw [hx'] at et
    have eq : x.val = t := e.injective et
    exact eq ▸ x.property

private noncomputable abbrev d (A : Fin n → Fin n → Prop) (x : Fin n) := (bonsai_descendants A x).card

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ bonsai_descendants A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem one (hA : is_bonsai_ancestor_order A) {x : Fin n} (h : d A x = 1) :
    bonsai_descendants A x = {x} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (self hA x))
    (by rw [card_singleton]; exact h.le)).symm

private theorem full (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ x, A r x) (x : Fin n) :
    d A x = n ↔ x=r := by
  have hu : bonsai_descendants A r = univ := by ext; simp [bonsai_descendants_mem,hr]
  constructor
  · intro h
    exact bonsai_descendants_injective hA (eq_of_subset_of_card_le
      (by rw [hu]; exact subset_univ _) (by rw [hu,card_univ,Fintype.card_fin]; exact h.ge))
  · rintro rfl
    unfold d
    rw [hu,card_univ,Fintype.card_fin]

private theorem count_full (hA : is_bonsai_ancestor_order A) : bonsai_fringe_count A n = 1 := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have he : (univ.filter (fun x => d A x = n)) = {r} := by ext x; simp [full hA hr]
  change (univ.filter (fun x => d A x = n)).card = 1
  rw [he,card_singleton]

private noncomputable def buckets (A : Fin n → Fin n → Prop) (k : ℕ) (i : Fin (n+1)) :=
  univ.filter (fun x => (i.val < k ∨ i.val = n) ∧ d A x = i.val)

private theorem bucket_disj (A : Fin n → Fin n → Prop) (k : ℕ) (i j : Fin (n+1)) (t : Fin n)
    (hi : t ∈ buckets A k i) (hj : t ∈ buckets A k j) : i = j :=
  Fin.ext ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)

private theorem match_sizes (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hc : ∀ j, j < k → bonsai_fringe_count A j = bonsai_fringe_count B j) :
    ∃ e : Equiv.Perm (Fin n), ∀ x j, j < k ∨ j=n → (d A x = j ↔ d B (e x) = j) := by
  have he (i : Fin (n+1)) : (buckets A k i).card = (buckets B k i).card := by
    by_cases hh : i.val < k ∨ i.val=n
    · simp only [buckets,hh,true_and]
      change bonsai_fringe_count A i.val = bonsai_fringe_count B i.val
      rcases hh with h|h
      · exact hc _ h
      · rw [h,count_full hA,count_full hB]
    · simp [buckets,hh]
  obtain ⟨e,heq⟩ := blocks _ _ (bucket_disj A k) (bucket_disj B k) he
  refine ⟨e,fun x j hj => ?_⟩
  by_cases h : j ≤ n
  · simpa [buckets,hj] using heq ⟨j,by omega⟩ x
  · have hx : d A x ≤ n := by simpa [d] using card_le_univ (bonsai_descendants A x)
    have hy : d B (e x) ≤ n := by simpa [d] using card_le_univ (bonsai_descendants B (e x))
    omega

private noncomputable def pieces (A : Fin n → Fin n → Prop) (k : ℕ) :
    Fin n ⊕ Fin n → Finset (Fin n)
  | .inl x => if k ≤ 1 ∨ d A x ≠ 1 then {x} else ∅
  | .inr x => if d A x < k then (bonsai_descendants A x).erase x else ∅

private theorem piece_disj (hA : is_bonsai_ancestor_order A)
    (h : ∀ x y, d A x < k → A x y → x ≠ y → d A y = 1) :
    ∀ i j t, t ∈ pieces A k i → t ∈ pieces A k j → i=j := by
  have left (x t : Fin n) (ht : t ∈ pieces A k (.inl x)) :
      (k ≤ 1 ∨ d A x ≠ 1) ∧ t=x := by
    by_cases he : k ≤ 1 ∨ d A x ≠ 1
    · exact ⟨he,by simpa [pieces,he] using ht⟩
    · simp [pieces,he] at ht
  have right (x t : Fin n) (ht : t ∈ pieces A k (.inr x)) :
      d A x < k ∧ t≠x ∧ A x t ∧ d A t = 1 ∧ 1 < k := by
    have hp : d A x < k ∧ t≠x ∧ A x t := by
      by_cases he : d A x < k
      · exact ⟨he,by simpa [pieces,he,bonsai_descendants_mem] using ht⟩
      · simp [pieces,he] at ht
    have h0 : 0 < d A x := card_pos.mpr ⟨_,self hA x⟩
    exact ⟨hp.1,hp.2.1,hp.2.2,h _ _ hp.1 hp.2.2 (Ne.symm hp.2.1),by omega⟩
  rintro (x|x) (y|y) t ht hu
  · exact congrArg Sum.inl ((left _ _ ht).2.symm.trans (left _ _ hu).2)
  · obtain ⟨hx,rfl⟩ := left _ _ ht
    obtain ⟨_,_,_,_,_⟩ := right _ _ hu
    omega
  · obtain ⟨hy,rfl⟩ := left _ _ hu
    obtain ⟨_,_,_,_,_⟩ := right _ _ ht
    omega
  · obtain ⟨hx,htx,hxt,_,_⟩ := right _ _ ht
    obtain ⟨hy,hty,hyt,_,_⟩ := right _ _ hu
    by_cases he : x=y
    · rw [he]
    exfalso
    rcases hA.2.2.2.2 x y t hxt hyt with hxy|hyx
    · have hz := (bonsai_descendants_mem _ _ _).mpr hyt
      rw [one hA (h _ _ hx hxy he),mem_singleton] at hz
      exact hty hz
    · have hz := (bonsai_descendants_mem _ _ _).mpr hxt
      rw [one hA (h _ _ hy hyx (Ne.symm he)),mem_singleton] at hz
      exact htx hz

private theorem align (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hc : ∀ j, j < k → bonsai_fringe_count A j = bonsai_fringe_count B j)
    (ha : ∀ x y, d A x < k → A x y → x ≠ y → d A y = 1)
    (hb : ∀ x y, d B x < k → B x y → x ≠ y → d B y = 1) :
    ∃ f : Equiv.Perm (Fin n), ∀ x,
      d A x < k ∨ d B (f x) < k ∨ d A x = n ∨ d B (f x) = n →
      ∀ y, A x y ↔ B (f x) (f y) := by
  classical
  obtain ⟨e,he⟩ := match_sizes hA hB hc
  let g : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumCongr e e
  let keep (D : Fin n → Fin n → Prop) (x : Fin n) := k ≤ 1 ∨ d D x ≠ 1
  have same (x : Fin n) : keep A x ↔ keep B (e x) := by
    unfold keep
    by_cases h : k ≤ 1
    · simp [h]
    · rw [Ne,Ne,he x 1 (Or.inl (by omega))]
  have eq (x : Fin n) (hx : d A x < k ∨ d B (e x) < k ∨ d A x = n ∨ d B (e x) = n) :
      d A x = d B (e x) := by
    rcases hx with h|h|h|h
    · exact ((he x _ (Or.inl h)).mp rfl).symm
    · exact (he x _ (Or.inl h)).mpr rfl
    · exact h.trans ((he x _ (Or.inr rfl)).mp h).symm
    · exact ((he x _ (Or.inr rfl)).mpr h).trans h.symm
  have cardeq (i : Fin n ⊕ Fin n) : (pieces A k i).card = (pieces B k (g i)).card := by
    rcases i with x|x
    · change _ = (pieces B k (.inl (e x))).card
      have hs := same x
      unfold keep at hs
      simp only [pieces,hs]
      split <;> simp
    · change _ = (pieces B k (.inr (e x))).card
      by_cases h : d A x < k ∨ d B (e x) < k
      · have heq := eq x (by tauto)
        have h1 : d A x < k := by omega
        have h2 : d B (e x) < k := by omega
        simp only [pieces,if_pos h1,if_pos h2,card_erase_of_mem (self hA x),
          card_erase_of_mem (self hB (e x))]
        exact congrArg (fun z => z-1) heq
      · push Not at h
        simp [pieces,not_lt.mpr h.1,not_lt.mpr h.2]
  obtain ⟨f,hf⟩ := blocks (pieces A k) (fun i => pieces B k (g i))
    (piece_disj hA ha) (fun _ _ _ hu hv => g.injective (piece_disj hB hb _ _ _ hu hv)) cardeq
  have fix (x : Fin n) (h : keep A x) : f x = e x := by
    have hh := (hf (.inl x) x).mp (by simp [pieces,show k ≤ 1 ∨ d A x ≠ 1 from h])
    change f x ∈ pieces B k (.inl (e x)) at hh
    have h1 : k ≤ 1 ∨ d B (e x) ≠ 1 := (same x).mp h
    simpa [pieces,h1] using hh
  refine ⟨f,fun x hx y => ?_⟩
  by_cases hp : keep A x
  · rw [fix x hp] at hx ⊢
    have hsize := eq x hx
    by_cases hs : d A x < k
    · have hs' : d B (e x) < k := by omega
      by_cases ex : y=x
      · subst y; rw [fix x hp]; exact iff_of_true (hA.1 _) (hB.1 _)
      have hy : f y ≠ e x := by rw [← fix x hp]; exact f.injective.ne ex
      have ht := hf (.inr x) y
      change y ∈ pieces A k (.inr x) ↔ f y ∈ pieces B k (.inr (e x)) at ht
      simpa [pieces,hs,hs',ex,hy,bonsai_descendants_mem] using ht
    · obtain ⟨r,hr⟩ := hA.2.2.2.1
      obtain ⟨s,hs'⟩ := hB.2.2.2.1
      have ax := (full hA hr x).mp (by omega)
      have bx := (full hB hs' (e x)).mp (by omega)
      exact iff_of_true (ax.symm ▸ hr y) (bx.symm ▸ hs' (f y))
  · have ka : d A x = 1 := by unfold keep at hp; omega
    have kb : d B (f x) = 1 := by
      obtain ⟨z,hz⟩ := e.surjective (f x)
      by_contra hn
      have hq : keep A z := (same z).mpr (Or.inr (by rw [hz]; exact hn))
      have hzx : z=x := f.injective ((fix z hq).trans hz)
      exact hp (hzx ▸ hq)
    rw [← bonsai_descendants_mem A,← bonsai_descendants_mem B,one hA ka,one hB kb]
    simp


private noncomputable def mids (A : Fin n → Fin n → Prop) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun x => 2 ≤ d A x ∧ d A x < k)

private noncomputable def heads (A : Fin n → Fin n → Prop) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun x => d A x = k)

private theorem deficit (hA : is_bonsai_ancestor_order A) (hk : 2 ≤ k) :
    ∃ q : ℕ, bonsai_fringe_leaf_total A k + q = bonsai_fringe_count A k * (k-1) ∧
      q ≤ (mids A k).card ∧
      (q = 0 ↔ ∀ x y, d A x = k → A x y → x ≠ y → d A y = 1) := by
  classical
  let D := bonsai_descendants A
  let I (x : Fin n) := ((D x).erase x).filter (fun y => d A y ≠ 1)
  let J (x : Fin n) := (D x).filter (fun y => d A y = 1)
  let H := heads A k
  let V := H.biUnion I
  have mem (x : Fin n) : x ∈ H ↔ d A x = k := by simp [H,heads]
  have row (x : Fin n) (hx : x ∈ H) : (J x).card + (I x).card = k-1 := by
    have h := (mem x).mp hx
    have hj : J x = ((D x).erase x).filter (fun y => d A y = 1) := by
      ext y
      simp only [J,mem_filter,mem_erase]
      by_cases e : y=x
      · subst y; simp [h,show k ≠ 1 by omega]
      · simp [e]
    rw [hj]
    unfold I
    rw [card_filter_add_card_filter_not,card_erase_of_mem (self hA _)]
    exact congrArg (fun z => z-1) h
  have dis : (H : Set (Fin n)).PairwiseDisjoint I := by
    intro x hx y hy hne
    refine disjoint_left.mpr ?_
    intro z zx zy
    have hz : ¬ Disjoint (D x) (D y) :=
      not_disjoint_iff.mpr ⟨z,(mem_erase.mp (mem_filter.mp zx).1).2,(mem_erase.mp (mem_filter.mp zy).1).2⟩
    have he := ((mem x).mp hx).trans ((mem y).mp hy).symm
    apply hne
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA hz with h|h
    · exact eq_of_subset_of_card_le h he.ge
    · exact (eq_of_subset_of_card_le h he.le).symm
  refine ⟨V.card,?_,card_le_card ?_,?_⟩
  · change (∑ x ∈ H, (J x).card) + (H.biUnion I).card = H.card * (k-1)
    rw [card_biUnion dis,← sum_add_distrib]
    exact sum_const_nat row
  · intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨he,hn⟩ := mem_filter.mp hy
    obtain ⟨hne,hxy⟩ := mem_erase.mp he
    have h1 : 0 < d A y := card_pos.mpr ⟨_,self hA _⟩
    have hd := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hxy),
        fun e => hne (bonsai_descendants_injective hA e)⟩)
    exact mem_filter.mpr ⟨mem_univ _,by omega,hd.trans_eq ((mem x).mp hx)⟩
  · rw [card_eq_zero]
    constructor
    · intro hv x y hx hxy hne
      by_contra h
      have hi : y ∈ V := mem_biUnion.mpr ⟨x,(mem x).mpr hx,mem_filter.mpr
        ⟨mem_erase.mpr ⟨hne.symm,(bonsai_descendants_mem _ _ _).mpr hxy⟩,h⟩⟩
      exact notMem_empty _ (hv ▸ hi)
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
      obtain ⟨he,hn⟩ := mem_filter.mp hy
      obtain ⟨hne,hxy⟩ := mem_erase.mp he
      exact hn (h _ _ ((mem x).mp hx) ((bonsai_descendants_mem _ _ _).mp hxy) hne.symm)

private theorem sep (hA : is_bonsai_ancestor_order A)
    (ha : ∀ x y, d A x < n → A x y → x ≠ y → d A y = 1)
    {x y : Fin n} (hx : d A x < n) (hx' : 2 ≤ d A x)
    (hy : d A y < n) (hy' : 2 ≤ d A y) (hne : x ≠ y) :
    Disjoint (bonsai_descendants A x) (bonsai_descendants A y) := by
  refine disjoint_left.mpr ?_
  intro z h h'
  rcases hA.2.2.2.2 x y z ((bonsai_descendants_mem _ _ _).mp h)
    ((bonsai_descendants_mem _ _ _).mp h') with hxy|hyx
  · have := ha _ _ hx hxy hne; omega
  · have := ha _ _ hy hyx hne.symm; omega

private theorem room (hA : is_bonsai_ancestor_order A)
    (ha : ∀ x y, d A x < n → A x y → x ≠ y → d A y = 1)
    {x : Fin n} (hx : d A x = k) (hk : 2 ≤ k) (hkn : k < n) :
    2 * (mids A k).card + k ≤ n := by
  let M := mids A k
  let D := bonsai_descendants A
  have dis : (M : Set (Fin n)).PairwiseDisjoint D := by
    intro y hy z hz hne
    obtain ⟨h1,h2⟩ := (mem_filter.mp hy).2
    obtain ⟨h3,h4⟩ := (mem_filter.mp hz).2
    exact sep hA ha (h2.trans hkn) h1 (h4.trans hkn) h3 hne
  have dj : Disjoint (M.biUnion D) (D x) := by
    refine disjoint_left.mpr ?_
    intro z hz
    obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hz
    obtain ⟨h1,h2⟩ := (mem_filter.mp hy).2
    have hne : y ≠ x := fun h => by rw [h,hx] at h2; omega
    exact disjoint_left.mp (sep hA ha (h2.trans hkn) h1 (hx.trans_lt hkn)
      (hk.trans hx.ge) hne) hz
  have bound := card_le_univ (M.biUnion D ∪ D x)
  rw [card_union_of_disjoint dj,card_biUnion dis,Fintype.card_fin] at bound
  have small : (∑ _ ∈ M, 2) ≤ ∑ y ∈ M, (D y).card :=
    sum_le_sum fun _ hy => (mem_filter.mp hy).2.1
  rw [sum_const,smul_eq_mul,mul_comm] at small
  change 2 * M.card + k ≤ n
  exact le_trans (Nat.add_le_add small hx.ge) bound

private theorem force_zero (m q : ℕ) (hq : 2*q ≤ m+1)
    (z : ℤ) (he : ((m:ℤ)+2)*z = 2*q) : q = 0 := by
  by_contra hh
  have hz : 0 < z := pos_of_mul_pos_right (by rw [he]; omega) (by omega : (0:ℤ) ≤ m+2)
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ z by omega) (show (0:ℤ) ≤ m+2 by omega)]

private theorem step {m : ℕ} (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (ha : ∀ x y, d A x < n → A x y → x ≠ y → d A y = 1)
    (hk : 0 < k) (hm : k+1 ≤ m) (hn : n = k+m+1)
    (hmaxA : ∀ x, d A x < n → d A x ≤ m)
    (hmaxB : ∀ x, d B x < n → d B x ≤ m)
    (e : Equiv.Perm (Fin n))
    (hes : ∀ x, d A x < k ∨ d B (e x) < k → ∀ y, A x y ↔ B (e x) (e y))
    (he : bonsai_hook_moment A m = bonsai_hook_moment B m)
    (hc : bonsai_fringe_count A k = bonsai_fringe_count B k) :
    ∀ x y, d B x = k → B x y → x ≠ y → d B y = 1 := by
  by_cases h : k = 1
  · intro x y hx hxy he'
    have ht := (bonsai_descendants_mem _ _ _).mpr hxy
    rw [one hB (hx.trans h),mem_singleton] at ht
    exact (he' ht.symm).elim
  have hk2 : 2 ≤ k := by omega
  obtain ⟨a,eqA,_,zeroA⟩ := deficit hA hk2
  obtain ⟨b,eqB,bnd,zeroB⟩ := deficit hB hk2
  have za : a = 0 := zeroA.mpr (fun _ _ hx => ha _ _ (by omega))
  rw [za,add_zero,hc] at eqA
  apply zeroB.mp
  by_cases bh : bonsai_fringe_count A k = 0
  · rw [← hc,bh,zero_mul] at eqB; omega
  have drow (x : Fin n) (h : d A x < k ∨ d B (e x) < k) : d A x = d B (e x) := by
    exact card_equiv e fun y => by
      rw [bonsai_descendants_mem,bonsai_descendants_mem]
      exact hes x h y
  have mid : (mids A k).card = (mids B k).card := by
    apply card_equiv e
    intro x
    simp only [mids,mem_filter,mem_univ,true_and]
    by_cases h : d A x < k ∨ d B (e x) < k
    · rw [drow x h]
    · omega
  have bound : 2*b ≤ m+1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (heads A k).card from Nat.pos_of_ne_zero bh)
    have hh := room hA ha ((mem_filter.mp hx).2) hk2 (by omega)
    omega
  have empty (C : Fin n → Fin n → Prop) (hC : ∀ x, d C x < n → d C x ≤ m) :
      bonsai_fringe_count C (m+1) = 0 ∧ bonsai_fringe_leaf_total C (m+1) = 0 := by
    have hh : univ.filter (fun x => (bonsai_descendants C x).card = m+1) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      have hh : d C x = m+1 := (mem_filter.mp hx).2
      have := hC x (by omega)
      omega
    simp [bonsai_fringe_count,bonsai_fringe_leaf_total,hh]
  obtain ⟨ha1,ha2⟩ := empty A hmaxA
  obtain ⟨hb1,hb2⟩ := empty B hmaxB
  have hbal := bonsai_hook_leaf_balance hA hB hn hk2 hm
    (fun x h => Nat.le_succ_of_le (hmaxA x h)) (fun x h => Nat.le_succ_of_le (hmaxB x h))
    e hes hc (ha1.trans hb1.symm) he
  dsimp only at hbal
  rw [ha1,ha2,hb1,hb2] at hbal
  push_cast at hbal
  have hdiff : (bonsai_fringe_leaf_total A k : ℤ) = (bonsai_fringe_leaf_total B k : ℤ) + b :=
    by exact_mod_cast eqA.trans eqB.symm
  refine force_zero m b bound
    ((bonsai_fringe_count A (k+1):ℤ) - bonsai_fringe_count B (k+1) +
      m * ((bonsai_fringe_count A m:ℤ) - bonsai_fringe_count B m)) ?_
  linarith

private theorem total (A : Fin n → Fin n → Prop) :
    ∑ j ∈ range (n+1), bonsai_fringe_count A j = n := by
  have hm : Set.MapsTo (d A) (↑(univ : Finset (Fin n))) (↑(range (n+1))) := by
    intro x _
    have h : d A x ≤ n := by simpa [d] using card_le_univ (bonsai_descendants A x)
    exact mem_range.mpr (by omega)
  simpa [bonsai_fringe_count,d] using (card_eq_sum_card_fiberwise hm).symm

private theorem hist (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (ha : ∀ x y, d A x < n → A x y → x ≠ y → d A y = 1)
    (hh : ∀ m : ℕ, 0 < m → m < n → n ≤ 2*m → bonsai_hook_moment A m = bonsai_hook_moment B m)
    (t : ℕ) : ∀ k m : ℕ, m ≤ t → 0 < k → k ≤ m → n = k+m →
      (∀ x, d A x < n → d A x ≤ m) → (∀ x, d B x < n → d B x ≤ m) →
      (∀ j, j < k → bonsai_fringe_count A j = bonsai_fringe_count B j) →
      (∀ x y, d B x < k → B x y → x ≠ y → d B y = 1) →
      ∀ j, j ≤ n → bonsai_fringe_count A j = bonsai_fringe_count B j := by
  classical
  induction t with
  | zero => intro k m ht hk hkm; omega
  | succ t ih =>
    intro k m ht hk hkm hn hmaxA hmaxB hc hb
    obtain ⟨e,he⟩ := align hA hB hc (fun x y hx => ha x y (by omega)) hb
    have outside (x : Fin n) (hx : d A x < k ∨ m < d A x ∨ d B (e x) < k ∨ m < d B (e x)) :
        ∀ y, A x y ↔ B (e x) (e y) := by
      refine he x ?_
      have ax : d A x ≤ n := by simpa [d] using card_le_univ (bonsai_descendants A x)
      have bx : d B (e x) ≤ n := by simpa [d] using card_le_univ (bonsai_descendants B (e x))
      have := hmaxA x
      have := hmaxB (e x)
      omega
    obtain ⟨hl,hu⟩ := bonsai_hook_next_counts hA hB hn hk hkm e outside
      (hh m (by omega) (by omega) (by omega))
    by_cases hit : (∃ x, d A x = m) ∨ m ≤ k+1
    · have le (j : ℕ) (hj : j ∈ range (n+1)) : bonsai_fringe_count A j ≤ bonsai_fringe_count B j := by
        rw [mem_range] at hj
        by_cases h : j < k
        · exact (hc j h).le
        by_cases h1 : j = k
        · exact h1.symm ▸ hl.le
        by_cases h2 : j = m
        · exact h2.symm ▸ hu.le
        by_cases h3 : j = n
        · rw [h3,count_full hA,count_full hB]
        have hz : bonsai_fringe_count A j = 0 := by
          refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
          intro y hy
          have hdy : d A y = j := (mem_filter.mp hy).2
          have hjm := hmaxA y (by omega)
          obtain ⟨x,hx⟩ := hit.resolve_right (by omega)
          have dj := sep hA ha (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)
            (fun hne => by rw [hne] at hx; omega)
          have tt := card_le_univ (bonsai_descendants A x ∪ bonsai_descendants A y)
          rw [card_union_of_disjoint dj,Fintype.card_fin] at tt
          change d A x + d A y ≤ n at tt
          omega
        rw [hz]
        exact Nat.zero_le _
      intro j hj
      have hj' : j ∈ range (n+1) := mem_range.mpr (by omega)
      by_contra hne
      have lt := sum_lt_sum le ⟨j,hj',lt_of_le_of_ne (le j hj') hne⟩
      rw [total,total] at lt
      omega
    · push Not at hit
      have hb0 : bonsai_fringe_count B m = 0 := by
        rw [← hu]
        exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          (fun x hx => hit.1 x (mem_filter.mp hx).2))
      have mb (x : Fin n) (hx : d B x < n) : d B x ≤ m-1 := by
        have hne : d B x ≠ m := by
          intro he
          have hpos : 0 < bonsai_fringe_count B m :=
            card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,he⟩⟩
          omega
        have := hmaxB x hx
        omega
      have ma (x : Fin n) (hx : d A x < n) : d A x ≤ m-1 := by
        have := hmaxA x hx
        have := hit.1 x
        omega
      have hp := step hA hB ha hk (m:=m-1) (by omega) (by omega) ma mb e
        (fun x hx => he x (by tauto)) (hh (m-1) (by omega) (by omega) (by omega)) hl
      refine ih (k+1) (m-1) (by omega) (by omega) (by omega) (by omega) ma mb ?_ ?_
      · intro j hj
        rcases lt_or_eq_of_le (show j ≤ k by omega) with h|rfl
        · exact hc j h
        · exact hl
      · intro x y hx
        rcases lt_or_eq_of_le (show d B x ≤ k by omega) with h|h
        · exact hb x y h
        · exact hp x y h



private noncomputable def dep (A : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  {u | A u v}.ncard

private theorem small_of_depth (hA : is_bonsai_ancestor_order A)
    (h : ∀ v, dep A v ≤ 3) : ∀ x y, d A x < n → A x y → x ≠ y → d A y = 1 := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  intro x y hx hxy he
  have rx : x ≠ r := fun h => Nat.ne_of_lt hx ((full hA hr _).mpr h)
  have ry : y ≠ r := fun h => rx (hA.2.1 _ _ (by rwa [h] at hxy) (hr _))
  have hh : bonsai_descendants A y = {y} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (self hA _))
    intro z hz
    rw [mem_singleton]
    by_contra zy
    have hyz := (bonsai_descendants_mem _ _ _).mp hz
    have hxz := hA.2.2.1 _ _ _ hxy hyz
    have zx : z ≠ x := fun heq => he (hA.2.1 _ _ hxy (by rwa [heq] at hyz))
    have zr : z ≠ r := fun heq => ry (hA.2.1 _ _ (by rwa [heq] at hyz) (hr _))
    have hsub : ({z,y,x,r} : Finset (Fin n)) ⊆ univ.filter (fun u => A u z) := by
      simp [insert_subset_iff,hA.1,hr,hxz,hyz]
    have card := card_le_card hsub
    have ce : dep A z = (univ.filter (fun u => A u z)).card := by
      rw [dep,← Set.ncard_coe_finset]
      congr 1; ext; simp
    rw [← ce] at card
    simp [zy,zx,zr,ry,he.symm,rx] at card
    have := h z
    omega
  rw [d,hh,card_singleton]

private theorem count_depth (A : Fin n → Fin n → Prop) :
    ∑ v, dep A v = ∑ j ∈ range (n+1), bonsai_fringe_count A j * j := by
  classical
  have depf (v : Fin n) : dep A v = (univ.filter (fun u => A u v)).card := by
    rw [dep,← Set.ncard_coe_finset]
    congr 1; ext; simp
  have he : ∑ v, dep A v = ∑ u, d A u := by
    simp only [depf,d,bonsai_descendants,card_filter]
    exact sum_comm
  rw [he,← sum_fiberwise_of_maps_to (g:=d A) (t:=range (n+1)) _ (d A)]
  · apply sum_congr rfl
    intro j _
    exact sum_const_nat fun _ hx => (mem_filter.mp hx).2
  · intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa [d] using card_le_univ (bonsai_descendants A x)))

private theorem depths (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v) :
    dep A r = 1 ∧ ∀ v, v ≠ r → 2 ≤ dep A v := by
  classical
  constructor
  · have he : {u | A u r} = {r} := by
      ext x; exact ⟨fun h => hA.2.1 x r h (hr x),fun h => by
        change x = r at h; rw [h]; exact hr r⟩
    simp [dep,he]
  · intro v hv
    have hs : ({v,r} : Set (Fin n)) ⊆ {u | A u v} := by
      intro x h
      rcases h with rfl|h
      · exact hA.1 _
      · change x = r at h; rw [h]; exact hr _
    simpa [dep,hv] using Set.ncard_le_ncard hs

private theorem height_transfer (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (ha : ∀ v, dep A v ≤ 3) (hc : ∀ j, j ≤ n → bonsai_fringe_count A j = bonsai_fringe_count B j)
    (hh : ∀ k, k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) :
    ∀ v, dep B v ≤ 3 := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  obtain ⟨s,hs⟩ := hB.2.2.2.1
  let p (a : ℕ) : ℚ := a + 6*(1/(a:ℚ))
  have hsums : ∑ v, p (dep A v) = ∑ v, p (dep B v) := by
    have dsum : ∑ v, dep A v = ∑ v, dep B v := by
      rw [count_depth,count_depth]
      exact sum_congr rfl fun j hj => by rw [hc j (Nat.le_of_lt_succ (mem_range.mp hj))]
    have hsum : (∑ v, (1:ℚ) / dep A v) = ∑ v, (1:ℚ) / dep B v := by
      unfold dep
      rw [← bonsai_alternating_hooks hA,← bonsai_alternating_hooks hB]
      exact sum_congr rfl fun j hj => by rw [hh j (Nat.le_of_lt_succ (mem_range.mp hj))]
    unfold p
    rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,dsum,← mul_sum,← mul_sum,hsum]
  have val (v : Fin n) : p (dep A v) = 5 + if v=r then 2 else 0 := by
    by_cases h : v=r
    · subst v; rw [(depths hA hr).1]; norm_num [p]
    rw [if_neg h]
    have hb := (depths hA hr).2 v h
    have hc' := ha v
    interval_cases dep A v <;> norm_num [p]
  have strict (a : ℕ) (h : 3 < a) : 5 < p a := by
    have ha' : (3:ℚ) < a := by exact_mod_cast h
    have hp : (0:ℚ) < a := by linarith
    unfold p
    field_simp
    nlinarith
  have low (v : Fin n) : (5:ℚ) + (if v=s then 2 else 0) ≤ p (dep B v) := by
    by_cases h : v=s
    · subst v; rw [(depths hB hs).1]; norm_num [p]
    rw [if_neg h,add_zero]
    rcases le_or_gt (dep B v) 3 with hle|hlt
    · have h2 := (depths hB hs).2 v h
      interval_cases dep B v <;> norm_num [p]
    exact (strict _ hlt).le
  intro v
  by_contra! hv
  have hn : v ≠ s := by intro he; rw [he,(depths hB hs).1] at hv; omega
  have ht := sum_lt_sum (s:=univ) (fun w _ => low w)
    ⟨v,mem_univ _,by rw [if_neg hn,add_zero]; exact strict _ hv⟩
  rw [← hsums] at ht
  simp_rw [val] at ht
  simp [sum_add_distrib] at ht

private theorem low_hook {C : Fin n → Fin n → Prop} (hC : is_bonsai_ancestor_order C)
    {k : ℕ} (hk : k < 2) : bonsai_hook_moment C k = k * n := by
  classical
  interval_cases k
  · simp [bonsai_hook_moment]
  · unfold bonsai_hook_moment
    have hcard : ((univ : Finset (Fin n)).powersetCard 1).card = n := by simp
    have one (S : Finset (Fin n)) (hs : S ∈ univ.powersetCard 1) :
        ({u : Fin n | ∀ v ∈ S, C u v}.ncard : ℚ) / ({u : Fin n | ∃ v ∈ S, C u v}.ncard : ℚ) = 1 := by
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hs).2
      have hp : 0 < {u | C u v}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v,hC.1 v⟩
      have hn : ({u | C u v}.ncard : ℚ) ≠ 0 := by positivity
      simpa using div_self hn
    rw [sum_congr rfl one,sum_const,hcard]
    simp

end BonsaiSmallRows

theorem bonsai_hooks_recognize_height_two (n : ℕ) (A B : Fin n → Fin n → Prop)
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (ha : ∀ v, {u : Fin n | A u v}.ncard ≤ 3)
    (hh : ∀ k : ℕ, 2 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  have h (j : ℕ) (hj : j ≤ n) : bonsai_hook_moment A j = bonsai_hook_moment B j := by
    rcases lt_or_ge j 2 with hl|hl
    · rw [BonsaiSmallRows.low_hook hA hl,BonsaiSmallRows.low_hook hB hl]
    exact hh _ hl hj
  have hc0 (C : Fin n → Fin n → Prop) (hC : is_bonsai_ancestor_order C) :
      bonsai_fringe_count C 0 = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,BonsaiSmallRows.self hC x⟩) (Finset.mem_filter.mp hx).2
  have sa := BonsaiSmallRows.small_of_depth hA ha
  have hc : ∀ j, j ≤ n → bonsai_fringe_count A j = bonsai_fringe_count B j := by
    by_cases h2 : 2 ≤ n
    · apply BonsaiSmallRows.hist hA hB sa (fun m _ hm _ => h m hm.le) n 1 (n-1)
        (by omega) (by omega) (by omega) (by omega)
      · intro x hx; omega
      · intro x hx; omega
      · intro j hj
        rw [show j=0 by omega,hc0 _ hA,hc0 _ hB]
      · intro x y hx
        exact False.elim ((Nat.not_lt.mpr (Finset.card_pos.mpr ⟨_,BonsaiSmallRows.self hB x⟩)) hx)
    intro j hj
    rcases (show j = 0 ∨ j = n by omega) with h0|h0
    · rw [h0,hc0 _ hA,hc0 _ hB]
    · rw [h0,BonsaiSmallRows.count_full hA,BonsaiSmallRows.count_full hB]
  have sb := BonsaiSmallRows.small_of_depth hB (BonsaiSmallRows.height_transfer hA hB ha hc h)
  obtain ⟨e,he⟩ := BonsaiSmallRows.align (k:=n) hA hB (fun j hj => hc _ hj.le) sa sb
  refine ⟨e,fun x => he x ?_⟩
  have hx : BonsaiSmallRows.d A x ≤ n := by
    simpa [BonsaiSmallRows.d] using Finset.card_le_univ (bonsai_descendants A x)
  omega
