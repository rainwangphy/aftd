import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookLeafBalance
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiFringeLeafTotal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# bonsai_hook_large_recovery

Topic: combinatorics   Node: feaca631e9e7

Provenance: helper lemma. OP-3598, comparison by inclusive subtree sizes. Experiment 65688 checks the large multiplicity and the size-three exception.

For n = k + m + 1, 2 ≤ k and k+1 ≤ m, compare two rooted ancestor orders with no proper descendant subtree larger than m+1. Suppose a permutation matches all rows of size below k on either side, counts at k and m+1 agree, and the m-th hooks agree. Then the multiplicities at m agree. Writing Δ for first minus second, c for the count by size and L for the total number of leaves in subtrees of that size, (m+2)(Δc(k+1)+ΔL(m+1)) equals 2(ΔL(k)+ΔL(m+1)). If k = 3, then Δc(4) = ΔL(3) = −ΔL(m+1), and the absolute difference of c(4) is bounded by c(m+1).
-/

namespace BonsaiOuter
open Finset
variable {n k m : ℕ} {A B : Fin n → Fin n → Prop}

private noncomputable abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private noncomputable abbrev heads (A : Fin n → Fin n → Prop) (j : ℕ) :=
  univ.filter (fun x => (D A x).card = j)
private noncomputable abbrev leaves (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  S.filter (fun x => (D A x).card = 1)

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem leaf (hA : is_bonsai_ancestor_order A) (z : Fin n) :
    0 < (leaves A (D A z)).card := by
  obtain ⟨x,hxz,hx⟩ := exists_min_image (D A z) (fun y => (D A y).card) ⟨z,self hA z⟩
  have hsing : D A x = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      apply bonsai_descendants_injective hA
      exact eq_of_subset_of_card_le
        (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy))
        (hx y (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hxz) hy))
    · rintro rfl; exact self hA _
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxz,by rw [hsing,card_singleton]⟩⟩

private theorem leaf_bounds (hA : is_bonsai_ancestor_order A) (hk : 2 ≤ k) :
    bonsai_fringe_count A k ≤ bonsai_fringe_leaf_total A k ∧
    bonsai_fringe_leaf_total A k + bonsai_fringe_count A k ≤ k * bonsai_fringe_count A k := by
  let U := heads A k
  let c (x : Fin n) := (leaves A (D A x)).card
  change (U.card ≤ ∑ x ∈ U, c x) ∧ _
  constructor
  · simpa using (sum_le_sum (s:=U) (f:=fun _ => 1) (g:=c) fun x _ => leaf hA x)
  · change (∑ x ∈ U, c x) + U.card ≤ k * U.card
    have h : (∑ x ∈ U, (c x + 1)) ≤ ∑ _ ∈ U, k := by
      refine sum_le_sum ?_
      intro x hx
      have he : (D A x).card = k := (mem_filter.mp hx).2
      have hne : x ∉ leaves A (D A x) := by simp [leaves,he,show k ≠ 1 by omega]
      have hs : insert x (leaves A (D A x)) ⊆ D A x :=
        insert_subset (self hA x) (filter_subset _ _)
      have := card_le_card hs
      rw [card_insert_of_notMem hne,he] at this
      exact this
    simpa [sum_add_distrib,mul_comm] using h

private theorem proper (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    (x : Fin n) : (D A x).card < n ↔ x ≠ r := by
  have hu : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  constructor
  · rintro hx rfl; rw [hu,card_univ,Fintype.card_fin] at hx; omega
  · intro hx
    have hne : D A x ≠ D A r := fun h => hx (bonsai_descendants_injective hA h)
    rw [hu] at hne
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)

private theorem excludes (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    {x : Fin n} (hx : (D A x).card < n) : r ∉ D A x :=
  fun h => (proper hA hr _).mp hx (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp h) (hr _))

private theorem under (hA : is_bonsai_ancestor_order A)
    (hn : n = k + m + 1) (hk : 2 ≤ k) {z : Fin n} (hz : (D A z).card = m+1)
    {j : ℕ} (hj : k ≤ j) (hjm : j ≤ m) : j * bonsai_fringe_count A j ≤ m := by
  let U := heads A j
  have mem (x : Fin n) (hx : x ∈ U) : (D A x).card = j := (mem_filter.mp hx).2
  have hd : (U : Set (Fin n)).PairwiseDisjoint (D A) := by
    intro x hx y hy hxy
    by_contra h
    have hc := (mem x hx).trans (mem y hy).symm
    apply hxy
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA h with h|h
    · exact eq_of_subset_of_card_le h hc.ge
    · exact (eq_of_subset_of_card_le h hc.le).symm
  have sub : U.biUnion (D A) ⊆ (D A z).erase z := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
    have cx := mem x hx
    have lt : (D A x).card < (D A z).card := by omega
    have hne : z ∉ D A x := fun h => (not_le.mpr lt)
      (card_le_card (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)))
    refine mem_erase.mpr ⟨fun he => hne (he ▸ hxt),?_⟩
    have hit : ¬ Disjoint (D A x) (D A z) := by
      intro h
      obtain ⟨r,hr⟩ := hA.2.2.2.1
      have nr : r ∉ D A x ∪ D A z := by
        rw [mem_union]
        exact not_or.mpr ⟨excludes hA hr (by omega),excludes hA hr (by omega)⟩
      have ub := card_le_univ (insert r (D A x ∪ D A z))
      rw [card_insert_of_notMem nr,card_union_of_disjoint h,Fintype.card_fin] at ub
      omega
    rcases bonsai_descendants_comparable hA hit with h|h
    · exact h hxt
    · exact False.elim (not_le.mpr lt (card_le_card h))
  have b := card_le_card sub
  rw [card_biUnion hd, sum_congr rfl mem,sum_const,smul_eq_mul,mul_comm,
    card_erase_of_mem (self hA z),hz] at b
  exact b

private theorem large (hA : is_bonsai_ancestor_order A)
    (hn : n = k + m + 1) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+1)
    (hb : bonsai_fringe_count A (m+1) ≠ 0) :
    bonsai_fringe_count A (m+1) = 1 ∧
    k * bonsai_fringe_count A k ≤ m ∧ (k+1) * bonsai_fringe_count A (k+1) ≤ m ∧
    bonsai_fringe_leaf_total A (m+1) < bonsai_fringe_count A 1 ∧
    bonsai_fringe_count A 1 + 1 ≤ bonsai_fringe_leaf_total A (m+1) + k := by
  have hc : bonsai_fringe_count A (m+1) = 1 := by
    have h := bonsai_fringe_packing hA (k:=m+1) (by omega)
    by_contra hh
    have := Nat.mul_le_mul_left (m+1) (show 2 ≤ bonsai_fringe_count A (m+1) by omega)
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (heads A (m+1)).card = 1 from hc)
  have cz : (D A z).card = m+1 :=
    (mem_filter.mp (show z ∈ heads A (m+1) by rw [hz]; simp)).2
  refine ⟨hc,under hA hn hk cz le_rfl (by omega),under hA hn hk cz (by omega) hm,?_⟩
  have cl : bonsai_fringe_leaf_total A (m+1) = (leaves A (D A z)).card := by
    change (∑ x ∈ heads A (m+1), (leaves A (D A x)).card) = _
    rw [hz,sum_singleton]
  let V := (D A z)ᶜ
  have cv : V.card = k := by unfold V; rw [card_compl,Fintype.card_fin,cz]; omega
  have sum : (leaves A (D A z)).card + (leaves A V).card = bonsai_fringe_count A 1 := by
    unfold leaves V
    rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      disjoint_compl_right),← filter_union,union_compl]
    rfl
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have rv : r ∈ V := mem_compl.mpr (excludes hA hr (by omega))
  have hi : (leaves A V).card < k := by
    have nr : r ∉ leaves A V := fun h => (proper hA hr r).mp
      (by rw [(mem_filter.mp h).2]; omega) rfl
    have b := card_le_card (insert_subset rv (filter_subset (fun x => (D A x).card = 1) V))
    rw [card_insert_of_notMem nr,cv] at b
    exact b
  have lo : 0 < (leaves A V).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (V.erase r).card by
      rw [card_erase_of_mem rv,cv]; omega)
    obtain ⟨xr,xv⟩ := mem_erase.mp hx
    have sep : Disjoint (D A x) (D A z) := by
      by_contra h
      rcases bonsai_descendants_comparable hA h with sub|sub
      · exact mem_compl.mp xv (sub (self hA x))
      · have eq : D A z = D A x :=
          eq_of_subset_of_card_le sub (by rw [cz]; exact hmax _ ((proper hA hr x).mpr xr))
        exact mem_compl.mp xv (by rw [eq]; exact self hA _)
    obtain ⟨y,hy⟩ := card_pos.mp (leaf hA x)
    obtain ⟨hy,cy⟩ := mem_filter.mp hy
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_compl.mpr (disjoint_left.mp sep hy),cy⟩⟩
  omega

private theorem empty (h : bonsai_fringe_count A k = 0) :
    bonsai_fringe_leaf_total A k = 0 := by
  change (∑ x ∈ heads A k, (leaves A (D A x)).card) = _
  rw [card_eq_zero.mp (show (heads A k).card = 0 from h),sum_empty]

private theorem same_leaves (hk : 2 ≤ k) (e : Equiv.Perm (Fin n))
    (h : ∀ x, (D A x).card < k ∨ (D B (e x)).card < k → ∀ y, A x y ↔ B (e x) (e y)) :
    bonsai_fringe_count A 1 = bonsai_fringe_count B 1 := by
  apply card_equiv e
  intro x
  change x ∈ heads A 1 ↔ e x ∈ heads B 1
  simp only [heads,mem_filter,mem_univ,true_and]
  by_cases u : (D A x).card < k ∨ (D B (e x)).card < k
  · have c : (D A x).card = (D B (e x)).card := by
      apply card_equiv e
      intro y
      rw [bonsai_descendants_mem,bonsai_descendants_mem]
      exact h x u y
    rw [c]
  · omega

private theorem no_large {k m c x l : ℤ} (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hp : k*c ≤ m+k) (hq : (k+1)*x ≤ m+k)
    (hl : c ≤ l) : (m+2)*x + 2*(k*c-c-l) < m*(m+2) := by
  have hl' : k*c-c-l ≤ m+k := by omega
  by_cases big : 6 ≤ m
  · have b : 2*x ≤ m := by
      by_contra! h
      have := mul_lt_mul_of_pos_left h (by omega : 0 < k+1)
      nlinarith [(show 0 ≤ (k-2)*(m-2) from mul_nonneg (by omega) (by omega))]
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ m+2 by omega)]
  have h3 : 3 ≤ m := by omega
  have h5 : m ≤ 5 := by omega
  have hk5 : k ≤ 4 := by omega
  interval_cases m <;> interval_cases k <;> norm_num at * <;> omega

private theorem has_large {k m c x l : ℤ} (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hp : k*c ≤ m) (hq : (k+1)*x ≤ m)
    (hl : c ≤ l) : (m+2)*x + 2*(k*c-c-l) + m*(k-1) < m*(m+1) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have b : x ≤ 1 := le_of_mul_le_mul_left (by simpa using hq : (k+1)*x ≤ (k+1)*1)
      (by omega)
    have a : c ≤ 1 := by
      by_contra! g
      nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) (by omega : 0 ≤ k)]
    nlinarith
  · have b : x ≤ m-k-1 := by
      by_contra! g
      have j : m-k ≤ x := by omega
      nlinarith [mul_le_mul_of_nonneg_left j (by omega : 0 ≤ k+1)]
    have t : 2*x < m := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b (by omega : 0 ≤ m)]

private theorem compare {C H W X Y p q : ℤ} (hpq : p < q)
    (h : H + C*p - X = W + C*q - Y)
    (hW : 0 ≤ W) (hX : 0 ≤ X) (hC : 0 < C) (hh : H + Y < C) : False := by
  have le := mul_le_mul_of_nonneg_left (show p+1 ≤ q by omega) hC.le
  linarith

private theorem direction (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : n = k + m + 1) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (ma : ∀ x, (D A x).card < n → (D A x).card ≤ m+1)
    (mb : ∀ x, (D B x).card < n → (D B x).card ≤ m+1)
    (hc : bonsai_fringe_count A k = bonsai_fringe_count B k)
    (hd : bonsai_fringe_count A (m+1) = bonsai_fringe_count B (m+1))
    (ht : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (he : ((m : ℤ)+2) * bonsai_fringe_count A (k+1) +
        m * ((m : ℤ)+2 - bonsai_fringe_count A (m+1)) * bonsai_fringe_count A m -
        2 * bonsai_fringe_leaf_total A k + m * bonsai_fringe_leaf_total A (m+1) =
      ((m : ℤ)+2) * bonsai_fringe_count B (k+1) +
        m * ((m : ℤ)+2 - bonsai_fringe_count B (m+1)) * bonsai_fringe_count B m -
        2 * bonsai_fringe_leaf_total B k + m * bonsai_fringe_leaf_total B (m+1)) :
    bonsai_fringe_count B m ≤ bonsai_fringe_count A m := by
  by_contra! hz
  have hpq : (bonsai_fringe_count A m:ℤ) < bonsai_fringe_count B m := by exact_mod_cast hz
  obtain ⟨la,_⟩ := leaf_bounds hA hk
  obtain ⟨_,lb⟩ := leaf_bounds hB hk
  have l : (bonsai_fringe_count A k:ℤ) ≤ bonsai_fringe_leaf_total A k := by exact_mod_cast la
  have u : (bonsai_fringe_leaf_total B k:ℤ) + bonsai_fringe_count B k ≤
      k * (bonsai_fringe_count B k:ℤ) := by exact_mod_cast lb
  let E := fun C : Fin n → Fin n → Prop =>
    ((m:ℤ)+2)*(bonsai_fringe_count C (k+1):ℤ) + 2*((k:ℤ)*bonsai_fringe_count C k -
      bonsai_fringe_count C k - bonsai_fringe_leaf_total C k)
  have ub : 0 ≤ E B := by
    unfold E
    have : 0 ≤ ((m:ℤ)+2)*(bonsai_fringe_count B (k+1):ℤ) := by positivity
    linarith
  by_cases big : bonsai_fringe_count A (m+1) = 0
  · have big' := hd.symm.trans big
    rw [empty big,empty big',big,big'] at he
    push_cast at he
    have h1 : k * bonsai_fringe_count A k ≤ m+k := by
      have := bonsai_fringe_packing hA (k:=k) (by omega)
      omega
    have h2 : (k+1) * bonsai_fringe_count A (k+1) ≤ m+k := by
      have := bonsai_fringe_packing hA (k:=k+1) (by omega)
      omega
    have h3 : E A < (m:ℤ)*(m+2) := no_large (by omega) (by omega)
      (by positivity) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2) l
    refine compare (C:=(m:ℤ)*(m+2)) (H:=E A) (X:=0) (Y:=0) hpq ?_ ub le_rfl
      (by have : (0:ℤ) < m := by omega
          positivity) (by simpa using h3)
    unfold E
    rw [hc]
    linarith
  · have big' : bonsai_fringe_count B (m+1) ≠ 0 := by rwa [← hd]
    obtain ⟨h,pa,qa,sa,_⟩ := large hA hn hk hm ma big
    obtain ⟨h',_,_,_,sb⟩ := large hB hn hk hm mb big'
    rw [h,h'] at he
    push_cast at he
    have h3 : E A + (m:ℤ)*(k-1) < (m:ℤ)*(m+1) :=
      has_large (by omega) (by omega) (by positivity) (by positivity)
        (by exact_mod_cast pa) (by exact_mod_cast qa) l
    let L := fun C : Fin n → Fin n → Prop =>
      (m:ℤ)*((bonsai_fringe_count C 1:ℤ) - bonsai_fringe_leaf_total C (m+1))
    have ht1 : 0 ≤ L A := mul_nonneg (by omega) (by omega)
    have ht2 : L B ≤ (m:ℤ)*(k-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    refine compare (C:=(m:ℤ)*(m+1)) (H:=E A) (Y:=L B) hpq ?_ ub ht1
      (by have : (0:ℤ) < m := by omega
          positivity) (by linarith)
    unfold E L
    rw [hc,ht]
    linarith

private theorem margin (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : n = 3 + m + 1) (hm : 3+1 ≤ m)
    (ma : ∀ x, (D A x).card < n → (D A x).card ≤ m+1)
    (mb : ∀ x, (D B x).card < n → (D B x).card ≤ m+1)
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (hd : bonsai_fringe_count A (m+1) = bonsai_fringe_count B (m+1))
    (ht : bonsai_fringe_count A 1 = bonsai_fringe_count B 1) :
    2*((bonsai_fringe_leaf_total A 3:ℤ) - bonsai_fringe_leaf_total B 3 +
        ((bonsai_fringe_leaf_total A (m+1):ℤ) - bonsai_fringe_leaf_total B (m+1))) < (m:ℤ)+2 ∧
    (bonsai_fringe_leaf_total A (m+1):ℤ) - bonsai_fringe_leaf_total B (m+1) ≤
      bonsai_fringe_count A (m+1) := by
  obtain ⟨_,la⟩ := leaf_bounds hA (k:=3) (by decide)
  obtain ⟨lb,_⟩ := leaf_bounds hB (k:=3) (by decide)
  by_cases big : bonsai_fringe_count A (m+1) = 0
  · have h1 := empty big
    have h2 := empty (hd.symm.trans big)
    have h3 := bonsai_fringe_packing hA (k:=3) (by omega)
    omega
  · have big' : bonsai_fringe_count B (m+1) ≠ 0 := by rwa [← hd]
    obtain ⟨_,_,_,_,sb⟩ := large hB hn (by decide) hm mb big'
    obtain ⟨_,pa,_,sa,_⟩ := large hA hn (by decide) hm ma big
    omega

private theorem gap {a b x m : ℤ}
    (h : (m+2)*(x+b) = 2*(a+b)) (hu : 2*(a+b) < m+2)
    (hl : 2*(-a+ -b) < m+2) : x=a ∧ a= -b := by
  have h0 : x+b = 0 := by
    have hm : 0 < m+2 := by omega
    rcases lt_trichotomy (x+b) 0 with p|p|p
    · have := mul_le_mul_of_nonneg_left (show x+b ≤ -1 by omega) hm.le
      linarith
    · exact p
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ x+b by omega) hm.le
      linarith
  rw [h0,mul_zero] at h
  omega
end BonsaiOuter

theorem bonsai_hook_large_recovery {n k m : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : n = k + m + 1) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmaxA : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1)
    (hmaxB : ∀ x, (bonsai_descendants B x).card < n → (bonsai_descendants B x).card ≤ m+1)
    (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (bonsai_descendants A x).card < k ∨ (bonsai_descendants B (e x)).card < k →
        ∀ y, A x y ↔ B (e x) (e y))
    (hc : bonsai_fringe_count A k = bonsai_fringe_count B k)
    (hd : bonsai_fringe_count A (m+1) = bonsai_fringe_count B (m+1))
    (he : bonsai_hook_moment A m = bonsai_hook_moment B m) :
    bonsai_fringe_count A m = bonsai_fringe_count B m ∧
    ((m:ℤ)+2) * ((bonsai_fringe_count A (k+1):ℤ) - bonsai_fringe_count B (k+1) +
      ((bonsai_fringe_leaf_total A (m+1):ℤ) - bonsai_fringe_leaf_total B (m+1))) =
      2 * ((bonsai_fringe_leaf_total A k:ℤ) - bonsai_fringe_leaf_total B k +
        ((bonsai_fringe_leaf_total A (m+1):ℤ) - bonsai_fringe_leaf_total B (m+1))) ∧
    (k = 3 →
      ((bonsai_fringe_count A 4:ℤ) - bonsai_fringe_count B 4 =
        (bonsai_fringe_leaf_total A 3:ℤ) - bonsai_fringe_leaf_total B 3) ∧
      ((bonsai_fringe_leaf_total A 3:ℤ) - bonsai_fringe_leaf_total B 3 =
        (bonsai_fringe_leaf_total B (m+1):ℤ) - bonsai_fringe_leaf_total A (m+1)) ∧
      |(bonsai_fringe_count A 4:ℤ) - bonsai_fringe_count B 4| ≤ bonsai_fringe_count A (m+1)) := by
  have hb := bonsai_hook_leaf_balance hA hB hn hk hm hmaxA hmaxB e hsmall hc hd he
  dsimp only at hb
  have hl := BonsaiOuter.same_leaves hk e hsmall
  have eq := le_antisymm
    (BonsaiOuter.direction hB hA hn hk hm hmaxB hmaxA hc.symm hd.symm hl.symm hb.symm)
    (BonsaiOuter.direction hA hB hn hk hm hmaxA hmaxB hc hd hl hb)
  rw [eq,hd] at hb
  refine ⟨eq,by linarith,?_⟩
  intro hk3
  subst k
  obtain ⟨u,lu⟩ := BonsaiOuter.margin hA hB hn hm hmaxA hmaxB hc hd hl
  obtain ⟨v,lv⟩ := BonsaiOuter.margin hB hA hn hm hmaxB hmaxA hc.symm hd.symm hl.symm
  obtain ⟨t1,t2⟩ := BonsaiOuter.gap
    (x:=(bonsai_fringe_count A 4:ℤ) - bonsai_fringe_count B 4)
    (by linarith) u (by linarith)
  rw [abs_le]
  omega
