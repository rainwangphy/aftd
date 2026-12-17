import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFringeLeafTotal
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.BonsaiStrictHook

/-!
# bonsai_hook_leaf_balance

Topic: combinatorics   Node: 5754b627c086

Provenance: helper lemma. OP-3598, next comparison after the two-size hook identity. Exact checks in experiment 65627.

Take two ancestor orders on n = k + m + 1 vertices with 2 ≤ k and k+1 ≤ m, and no proper descendant subtree larger than m+1. Suppose a permutation matches all rows of size below k on either side, the multiplicities c of sizes k and m+1 agree, and hook m agrees. With L the leaf totals by subtree size, the integer (m+2)c(k+1) + m(m+2−c(m+1))c(m) − 2L(k) + mL(m+1) is the same in both trees.
-/

namespace BonsaiLeafBalance
open Finset

variable {n k m : ℕ} {A : Fin n → Fin n → Prop}

private noncomputable def apex (A : Fin n → Fin n → Prop) (j : ℕ) :=
  univ.filter (fun x => (bonsai_descendants A x).card = j)

private noncomputable def tips (A : Fin n → Fin n → Prop) (s : Finset (Fin n)) :=
  s.filter (fun x => (bonsai_descendants A x).card = 1)

private noncomputable def den (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  univ.filter (fun x => ¬ bonsai_descendants A x ⊂ Sᶜ)

private noncomputable def base (A : Fin n → Fin n → Prop) (k : ℕ) (S : Finset (Fin n)) :=
  univ.filter (fun x => ¬ ((bonsai_descendants A x).card < k ∧ bonsai_descendants A x ⊆ Sᶜ))

private noncomputable def scale (m : ℕ) : ℚ := (m : ℚ)*(m+1)*(m+2)

private noncomputable def residue (A : Fin n → Fin n → Prop) (k m : ℕ) : ℚ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, scale m / ((base A k S).card : ℚ)

private theorem inside (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ bonsai_descendants A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem nested (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : y ∈ bonsai_descendants A x) : bonsai_descendants A y ⊆ bonsai_descendants A x :=
  bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)

private theorem disj (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : (bonsai_descendants A x).card = (bonsai_descendants A y).card)
    (hne : x ≠ y) : Disjoint (bonsai_descendants A x) (bonsai_descendants A y) := by
  by_contra hh
  apply hne
  apply bonsai_descendants_injective hA
  rcases bonsai_descendants_comparable hA hh with he|he
  · exact eq_of_subset_of_card_le he h.ge
  · exact (eq_of_subset_of_card_le he h.le).symm

private theorem single (hA : is_bonsai_ancestor_order A) {x : Fin n}
    (h : (bonsai_descendants A x).card = 1) : bonsai_descendants A x = {x} :=
  eq_of_subset_of_card_le (singleton_subset_iff.mpr (inside hA x))
    (by rw [h,card_singleton]) |>.symm

private theorem root_eq {r : Fin n} (hr : ∀ x, A r x) :
    bonsai_descendants A r = univ := by ext y; simp [bonsai_descendants_mem,hr]

private theorem small_not_root (hA : is_bonsai_ancestor_order A)
    {r x : Fin n} (hr : ∀ u, A r u) (h : (bonsai_descendants A x).card < n) :
    r ∉ bonsai_descendants A x := by
  intro he
  rw [hA.2.1 x r ((bonsai_descendants_mem _ _ _).mp he) (hr x), root_eq hr, card_univ,
    Fintype.card_fin] at h
  exact Nat.lt_irrefl _ h

private theorem size_n {r x : Fin n} (hA : is_bonsai_ancestor_order A)
    (hr : ∀ u, A r u) (h : n ≤ (bonsai_descendants A x).card) : x = r :=
  bonsai_descendants_injective hA (eq_of_subset_of_card_le
    (by rw [root_eq hr]; exact subset_univ _) (by rw [root_eq hr,card_univ,Fintype.card_fin]; exact h))

private theorem sum_erase (m : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (hV : V.card = m+1) (f : Finset (Fin n) → ℚ) (a b : ℚ)
    (h : ∀ y ∈ V, f (V.erase y) =
      a + (if (bonsai_descendants A y).card = 1 then b else 0)) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m, if S ⊆ V then f S else 0) =
      ((m:ℚ)+1)*a + ((tips A V).card:ℚ)*b := by
  rw [← sum_filter]
  have he : ((univ : Finset (Fin n)).powersetCard m).filter (fun S => S ⊆ V) =
      V.powersetCard m := by ext S; simp [and_comm]
  rw [he]
  have hsum : (∑ y ∈ V, f (V.erase y)) = ∑ S ∈ V.powersetCard m, f S := by
    refine sum_bij (fun y _ => V.erase y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hy,hV]; omega⟩
    · intro x hx y _ heq
      exact (erase_inj V hx).mp heq
    · intro S hS
      obtain ⟨hs,hm⟩ := mem_powersetCard.mp hS
      obtain ⟨y,hy,hi⟩ := exists_eq_insert_iff.mpr ⟨hs,by omega⟩
      exact ⟨y,by rw [← hi]; simp,by rw [← hi,erase_insert hy]⟩
  rw [← hsum,sum_congr rfl h,sum_add_distrib,← sum_filter,sum_const,sum_const,hV]
  simp [tips]

private theorem unique_small (hA : is_bonsai_ancestor_order A) (hk : 2 ≤ k)
    {T : Finset (Fin n)} (hT : T.card = k+1) {x y : Fin n}
    (hx : x ∈ apex A k) (hy : y ∈ apex A k)
    (hxs : bonsai_descendants A x ⊆ T) (hys : bonsai_descendants A y ⊆ T) : x = y := by
  by_contra hne
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hc := card_le_card (union_subset hxs hys)
  rw [card_union_of_disjoint (disj hA (hx'.trans hy'.symm) hne),hx',hy'] at hc
  omega

private theorem den_small (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m) {x y : Fin n} (hx : x ∈ apex A k)
    (hy : y ∈ (bonsai_descendants A x)ᶜ) :
    let S := ((bonsai_descendants A x)ᶜ).erase y
    scale m / (den A S).card - scale m / (base A k S).card =
      (m:ℚ) + if (bonsai_descendants A y).card = 1 then 2 else 0 := by
  intro S
  let D := bonsai_descendants A
  have cx : (D x).card = k := (mem_filter.mp hx).2
  have hxy : y ∉ D x := mem_compl.mp hy
  have hs : Sᶜ = insert y (D x) := by unfold S; rw [compl_erase,compl_compl]
  have cs : (Sᶜ).card = k+1 := by rw [hs,card_insert_of_notMem hxy,cx]
  have sm : S.card = m := by rw [card_compl,Fintype.card_fin] at cs; omega
  have ny : y ∉ S := by simp [S]
  have sub : D x ⊆ Sᶜ := by rw [hs]; exact subset_insert _ _
  have xb : x ∉ den A S := by
    simp only [den,mem_filter,mem_univ,true_and,not_not]
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun he => by change D x = Sᶜ at he; rw [he] at cx; omega⟩
  have b : base A k S = insert x (den A S) := by
    ext z
    simp only [base,den,mem_insert,mem_filter,mem_univ,true_and]
    change (¬ ((D z).card < k ∧ D z ⊆ Sᶜ)) ↔ z = x ∨ ¬ D z ⊂ Sᶜ
    constructor
    · intro hz
      by_cases hd : D z ⊂ Sᶜ
      · have he : (D z).card = k := by
          have hle := card_lt_card hd
          have hg : k ≤ (D z).card := le_of_not_gt fun h => hz ⟨h,hd.1⟩
          omega
        exact Or.inl (unique_small hA hk cs (mem_filter.mpr ⟨mem_univ z,he⟩) hx hd.1 sub)
      · exact Or.inr hd
    · rintro (rfl|hd) ⟨hl,ht⟩
      · omega
      · exact hd (Finset.ssubset_iff_subset_ne.mpr ⟨ht,fun h => by rw [h] at hl; omega⟩)
  have iy : (D y ⊂ Sᶜ) ↔ (D y).card = 1 := by
    constructor
    · intro hit
      have hh : Disjoint (D y) (D x) := by
        by_contra h
        rcases bonsai_descendants_comparable hA h with hsub|hsub
        · exact hxy (hsub (inside hA _))
        · have hle := card_lt_card hit
          have he : D x = D y := eq_of_subset_of_card_le hsub (by omega)
          exact hxy (he.symm ▸ inside hA y)
      have he : D y = {y} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr (inside hA _))
        intro z hz
        have hz' := hit.1 hz
        rw [hs,mem_insert] at hz'
        exact mem_singleton.mpr (hz'.resolve_right (disjoint_left.mp hh hz))
      rw [he,card_singleton]
    · intro h
      have hs' : D y = {y} := single hA h
      rw [hs']
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [hs]; simp,fun he => by have := congrArg Finset.card he; rw [card_singleton,cs] at this; omega⟩
  have p (z : Fin n) : z ∈ den A S ↔ z ∈ S ∨ (z=y ∧ (D y).card ≠ 1) := by
    simp only [den,mem_filter,mem_univ,true_and]
    change (¬ D z ⊂ Sᶜ) ↔ _
    by_cases hz : z ∈ S
    · exact iff_of_true (fun hd => mem_compl.mp (hd.1 (inside hA z)) hz) (Or.inl hz)
    by_cases he : z = y
    · subst z; simp [iy,ny]
    have hz' := mem_compl.mpr hz
    rw [hs,mem_insert] at hz'
    have hit : D z ⊆ D x := nested hA (hz'.resolve_left he)
    have ht : D z ⊂ Sᶜ := Finset.ssubset_iff_subset_ne.mpr ⟨hit.trans sub,
      fun h => by have := card_le_card hit; rw [h] at this; omega⟩
    simp [ht,hz,he]
  rw [b,card_insert_of_notMem xb]
  have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  by_cases hl : (D y).card = 1
  · have hd : den A S = S := by ext z; simp [p,hl]
    rw [hd,sm,if_pos hl]
    unfold scale
    push_cast
    field_simp
    <;> ring
  · have hd : den A S = insert y S := by ext z; simp [p,hl,or_comm]
    rw [hd,card_insert_of_notMem ny,sm,if_neg hl]
    unfold scale
    push_cast
    field_simp
    <;> ring

private theorem den_large (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1)
    {x y : Fin n} (hx : x ∈ apex A (m+1)) (hy : y ∈ bonsai_descendants A x) :
    scale m / (den A ((bonsai_descendants A x).erase y)).card =
      (m:ℚ)*(m+1) + if (bonsai_descendants A y).card = 1 then (m:ℚ) else 0 := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  let D := bonsai_descendants A
  let S := (D x).erase y
  change scale m / (den A S).card = _
  have cx : (D x).card = m+1 := (mem_filter.mp hx).2
  have nr : r ∉ D x := small_not_root hA hr (by change (D x).card < n; omega)
  have rs : r ∉ S := fun h => nr (mem_erase.mp h).2
  have yr : y ≠ r := fun h => nr (h ▸ hy)
  have ny : y ∉ S := notMem_erase _ _
  have cs : S.card = m := by unfold S; rw [card_erase_of_mem hy,cx]; omega
  have cc : (Sᶜ).card = k+1 := by rw [card_compl,Fintype.card_fin,cs]; omega
  have dm (z : Fin n) : z ∈ den A S ↔ ¬ D z ⊂ Sᶜ := by simp [den,D]
  have inc : insert r S ⊆ den A S := by
    intro z hz
    rw [dm]
    rcases mem_insert.mp hz with h|h
    · subst z
      intro ht
      have := card_lt_card ht
      unfold D at this
      rw [root_eq hr,card_univ,Fintype.card_fin,cc] at this
      omega
    · exact fun ht => mem_compl.mp (ht.1 (inside hA _)) h
  have out (z : Fin n) (hz : z ∈ den A S) (h : z ∉ insert r S) : z = y := by
    rw [dm] at hz
    have hrz : z ≠ r := fun he => h (mem_insert.mpr (Or.inl he))
    have hh : (D z).card ≤ m+1 := hmax _ (lt_of_not_ge (fun hu => hrz (size_n hA hr hu)))
    have meet : ¬ Disjoint (D z) (D x) := by
      intro hd
      have sub : D z ⊆ Sᶜ := subset_compl_iff_disjoint_right.mpr
        (Disjoint.mono_right (erase_subset _ _) hd)
      apply hz
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sub,fun he => ?_⟩
      have hh' : r ∈ D z := by rw [he]; exact mem_compl.mpr rs
      exact hrz (hA.2.1 z r ((bonsai_descendants_mem _ _ _).mp hh') (hr z))
    have sub : D z ⊆ D x := by
      rcases bonsai_descendants_comparable hA meet with h1|h1
      · exact h1
      · exact (eq_of_subset_of_card_le h1 (show (D z).card ≤ (D x).card by omega)).symm.subset
    by_contra hne
    exact h (mem_insert_of_mem (mem_erase.mpr ⟨hne,sub (inside hA z)⟩))
  have hit : y ∈ den A S ↔ (D y).card ≠ 1 := by
    rw [dm]
    apply not_congr
    constructor
    · intro h
      have sub : D y ⊆ {y} := by
        intro t ht
        by_contra hne
        exact mem_compl.mp (h.1 ht) (mem_erase.mpr ⟨by simpa using hne,nested hA hy ht⟩)
      rw [eq_of_subset_of_card_le sub (by rw [card_singleton]; exact card_pos.mpr ⟨_,inside hA _⟩),card_singleton]
    · intro he
      have he' : D y = {y} := single hA he
      rw [he']
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_compl.mpr ny),?_⟩
      exact fun hh => by have := congrArg Finset.card hh; rw [cc,card_singleton] at this; omega
  have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  by_cases hl : (D y).card = 1
  · have hd : den A S = insert r S := by
      refine Subset.antisymm ?_ inc
      intro z hz
      by_contra hh
      exact hit.mp ((out z hz hh) ▸ hz) hl
    rw [hd,card_insert_of_notMem rs,cs,if_pos hl]
    unfold scale
    push_cast
    field_simp
    <;> ring
  · have hd : den A S = insert y (insert r S) := by
      refine Subset.antisymm ?_ (insert_subset (hit.mpr hl) inc)
      intro z hz
      exact mem_insert.mpr (or_iff_not_imp_right.mpr (out z hz))
    rw [hd,card_insert_of_notMem (by simp [yr,ny]),card_insert_of_notMem rs,cs,if_neg hl]
    unfold scale
    push_cast
    field_simp
    <;> ring

private theorem big_count (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1)
    (p : Fin n → Prop) [DecidablePred p] (hp : ∀ x, n ≤ (bonsai_descendants A x).card → p x)
    (hpm : ∀ x, p x → m < (bonsai_descendants A x).card) :
    (univ.filter p).card = ((apex A (m+1)).filter p).card + 1 := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cr : (bonsai_descendants A r).card = n := by rw [root_eq hr,card_univ,Fintype.card_fin]
  have nr : r ∉ (apex A (m+1)).filter p := by
    simp [apex,cr,show n ≠ m+1 by omega]
  have he : univ.filter p = insert r ((apex A (m+1)).filter p) := by
    ext x
    simp only [apex,mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · intro h
      by_cases hv : (bonsai_descendants A x).card < n
      · exact Or.inr ⟨le_antisymm (hmax x hv) (hpm x h),h⟩
      · exact Or.inl (size_n hA hr (le_of_not_gt hv))
    · rintro (rfl|hh)
      · exact hp _ cr.ge
      · exact hh.2
  rw [he,card_insert_of_notMem nr]

private theorem point (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1)
    {S : Finset (Fin n)} (hc : S.card = m) :
    scale m * (((univ.filter (fun x => S ⊂ bonsai_descendants A x)).card:ℚ) /
      ((den A S).card:ℚ)) =
      scale m / (base A k S).card +
        (∑ x ∈ apex A k, if S ⊆ (bonsai_descendants A x)ᶜ
          then scale m / (den A S).card - scale m / (base A k S).card else 0) +
        (∑ x ∈ apex A (m+1), if S ⊆ bonsai_descendants A x then scale m / (den A S).card else 0) := by
  classical
  let D := bonsai_descendants A
  have cc : (Sᶜ).card = k+1 := by rw [card_compl,Fintype.card_fin,hc]; omega
  have hh (x : Fin n) : S ⊆ (D x)ᶜ ↔ D x ⊆ Sᶜ := by
    rw [subset_compl_iff_disjoint_left,subset_compl_iff_disjoint_right]
  have lo : (∑ x ∈ apex A k, if S ⊆ (D x)ᶜ
      then scale m / (den A S).card - scale m / (base A k S).card else 0) =
      scale m / (den A S).card - scale m / (base A k S).card := by
    by_cases h : ∃ x ∈ apex A k, D x ⊆ Sᶜ
    · obtain ⟨x,hx,hxs⟩ := h
      rw [sum_eq_single_of_mem x hx, if_pos ((hh x).mpr hxs)]
      intro z hz he
      exact if_neg (fun h' => he (unique_small hA hk cc hz hx ((hh z).mp h') hxs))
    · push Not at h
      have eq : den A S = base A k S := by
        ext z
        simp only [den,base,mem_filter,mem_univ,true_and]
        apply not_congr
        constructor
        · intro hit
          have hl := card_lt_card hit
          have hn' : (bonsai_descendants A z).card ≠ k :=
            fun e => h z (mem_filter.mpr ⟨mem_univ _,e⟩) hit.1
          exact ⟨by omega,hit.1⟩
        · rintro ⟨hl,hsub⟩
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by rw [he] at hl; omega⟩
      simp [eq]
  have hi : (univ.filter (fun x => S ⊂ D x)).card =
      ((apex A (m+1)).filter (fun x => S ⊆ D x)).card + 1 := by
    have hp (x : Fin n) (hs : n ≤ (D x).card) : S ⊂ D x := by
      obtain ⟨r,hr⟩ := hA.2.2.2.1
      have hh' : D x = univ := by rw [size_n hA hr hs]; exact root_eq hr
      rw [hh']
      exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun he => by
        rw [he,card_univ,Fintype.card_fin] at hc; omega⟩
    have ha := big_count hA hn hk hmax (fun x => S ⊂ D x) hp (fun x hx =>
      hc ▸ card_lt_card hx)
    have eq : (apex A (m+1)).filter (fun x => S ⊂ D x) =
        (apex A (m+1)).filter (fun x => S ⊆ D x) := by
      ext x
      simp only [mem_filter,Finset.ssubset_iff_subset_ne]
      by_cases hx : x ∈ apex A (m+1)
      · have cx : (D x).card = m+1 := (mem_filter.mp hx).2
        have hne : S ≠ D x := fun he => by rw [he] at hc; omega
        simp [hne]
      · simp [hx]
    rw [ha,eq]
  unfold D at hi lo
  rw [hi,lo,← sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  ring

private theorem tip_compl (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :
    (tips A Sᶜ).card + (tips A S).card = bonsai_fringe_count A 1 := by
  have decomp : tips A Sᶜ ∪ tips A S = apex A 1 := by
    ext y
    simp [tips,apex]
    tauto
  have hd : Disjoint (tips A Sᶜ) (tips A S) := by
    refine disjoint_left.mpr ?_
    intro z hz hy
    exact (mem_compl.mp (mem_filter.mp hz).1) (mem_filter.mp hy).1
  rw [← card_union_of_disjoint hd,decomp]
  rfl

private theorem lower_sum (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      ∑ x ∈ apex A k, if S ⊆ (bonsai_descendants A x)ᶜ
        then scale m / (den A S).card - scale m / (base A k S).card else 0) =
    ((bonsai_fringe_count A k:ℚ) * (((m:ℚ)+1)*m + 2*bonsai_fringe_count A 1) -
     2 * bonsai_fringe_leaf_total A k) := by
  rw [sum_comm]
  have row (x : Fin n) (hx : x ∈ apex A k) :
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m, if S ⊆ (bonsai_descendants A x)ᶜ
        then scale m / (den A S).card - scale m / (base A k S).card else 0) =
      (((m:ℚ)+1)*m + 2*bonsai_fringe_count A 1) -
        2*((tips A (bonsai_descendants A x)).card:ℚ) := by
    have cx : (bonsai_descendants A x).card = k := (mem_filter.mp hx).2
    have cv : ((bonsai_descendants A x)ᶜ).card = m+1 := by
      rw [card_compl,Fintype.card_fin,cx]; omega
    rw [sum_erase m A _ cv (fun S => scale m / (den A S).card - scale m / (base A k S).card)
      m 2 (fun _ hy => den_small hA hn hk hm hx hy)]
    rw [← tip_compl A (bonsai_descendants A x), Nat.cast_add]
    ring
  rw [sum_congr rfl row,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have he : (bonsai_fringe_leaf_total A k : ℚ) =
      ∑ x ∈ apex A k, ((tips A (bonsai_descendants A x)).card:ℚ) := by
    rw [bonsai_fringe_leaf_total,Nat.cast_sum]; rfl
  rw [he]; rfl

private theorem upper_sum (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      ∑ x ∈ apex A (m+1), if S ⊆ bonsai_descendants A x then scale m / (den A S).card else 0) =
      (bonsai_fringe_count A (m+1):ℚ) * (((m:ℚ)+1)*(m*(m+1))) +
        m * bonsai_fringe_leaf_total A (m+1) := by
  rw [sum_comm]
  have row (x : Fin n) (hx : x ∈ apex A (m+1)) :
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        if S ⊆ bonsai_descendants A x then scale m / (den A S).card else 0) =
      ((m:ℚ)+1)*(m*(m+1)) + ((tips A (bonsai_descendants A x)).card:ℚ)*m :=
    sum_erase m A _ (mem_filter.mp hx).2 (fun S => scale m / (den A S).card)
      _ _ (fun _ hy => den_large hA hn hk hm hmax hx hy)
  rw [sum_congr rfl row,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,mul_comm (m:ℚ) (bonsai_fringe_leaf_total _ _ : ℚ)]
  rw [bonsai_fringe_leaf_total,Nat.cast_sum]
  rfl

private theorem strict_expansion (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1) :
    scale m * bonsai_strict_hook A m = residue A k m +
      ((bonsai_fringe_count A k:ℚ) * (((m:ℚ)+1)*m + 2*bonsai_fringe_count A 1) -
       2 * bonsai_fringe_leaf_total A k) +
      ((bonsai_fringe_count A (m+1):ℚ) * (((m:ℚ)+1)*(m*(m+1))) +
       m * bonsai_fringe_leaf_total A (m+1)) := by
  rw [← lower_sum hA hn hk hm,← upper_sum hA hn hk hm hmax]
  unfold bonsai_strict_hook residue
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro S hs
  exact point hA hn hk hm hmax (mem_powersetCard.mp hs).2

private theorem common_residue {B : Fin n → Fin n → Prop}
    (hk : 2 ≤ k) (m : ℕ) (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (bonsai_descendants A x).card < k ∨ (bonsai_descendants B (e x)).card < k →
        ∀ y, A x y ↔ B (e x) (e y)) :
    bonsai_fringe_count A 1 = bonsai_fringe_count B 1 ∧ residue A k m = residue B k m := by
  have aux (x : Fin n) :
      (bonsai_descendants A x).map e.toEmbedding = bonsai_descendants B (e x) ∨
      (k ≤ (bonsai_descendants A x).card ∧ k ≤ (bonsai_descendants B (e x)).card) := by
    by_cases hh : k ≤ (bonsai_descendants A x).card ∧ k ≤ (bonsai_descendants B (e x)).card
    · exact Or.inr hh
    left
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e.toEmbedding z ∈ _ ↔ _
    rw [mem_map',bonsai_descendants_mem,bonsai_descendants_mem]
    exact hsmall x (by omega) z
  constructor
  · apply card_equiv e
    intro x
    simp only [mem_filter,mem_univ,true_and]
    rcases aux x with h|h
    · rw [← h,card_map]
    · omega
  · unfold residue
    have hF : (univ : Finset (Fin n)).powersetCard m =
        (univ.powersetCard m).map (mapEmbedding e.toEmbedding).toEmbedding := by
      rw [← powersetCard_map,map_univ_equiv]
    conv_rhs => rw [hF,sum_map]
    apply sum_congr rfl
    intro S _
    have hc : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      change e.toEmbedding z ∈ _ ↔ e.toEmbedding z ∈ _
      rw [mem_compl,mem_map',mem_map',mem_compl]
    have ca : (base A k S).card = (base B k (S.map e.toEmbedding)).card := by
      apply card_equiv e
      intro x
      simp only [base,mem_filter,mem_univ,true_and,hc]
      rcases aux x with h|h
      · rw [← h,card_map,map_subset_map]
      · simp [not_lt_of_ge h.1,not_lt_of_ge h.2]
    rw [ca]
    rfl

private noncomputable def weight (A : Fin n → Fin n → Prop) (k m : ℕ) : ℤ :=
  ((m : ℤ)+2) * bonsai_fringe_count A (k+1) +
    m * ((m : ℤ)+2 - bonsai_fringe_count A (m+1)) * bonsai_fringe_count A m -
    2 * bonsai_fringe_leaf_total A k + m * bonsai_fringe_leaf_total A (m+1)

private theorem full_expansion (hA : is_bonsai_ancestor_order A) (hn : n = k + m + 1)
    (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ m+1) :
    scale m * bonsai_hook_moment A m = residue A k m +
      (bonsai_fringe_count A k : ℚ) * (((m:ℚ)+1)*m + 2*bonsai_fringe_count A 1) +
      (bonsai_fringe_count A (m+1):ℚ) * (((m:ℚ)+1)*(m*(m+1))) +
      (weight A k m:ℚ) := by
  have big : (univ.filter (fun x => m < (bonsai_descendants A x).card)).card =
      bonsai_fringe_count A (m+1) + 1 := by
    rw [big_count hA hn hk hmax _ (fun _ hh => by omega) (fun _ hh => hh)]
    have hf : (apex A (m+1)).filter (fun x => m < (bonsai_descendants A x).card) = apex A (m+1) := by
      apply filter_true_of_mem
      intro x hx
      rw [(mem_filter.mp hx).2]
      omega
    rw [hf]; rfl
  have ub : bonsai_fringe_count A (m+1) ≤ 1 := by
    have hp := bonsai_fringe_packing hA (k:=m+1) (by omega)
    by_contra! hh
    have := Nat.mul_le_mul_left (m+1) (show 2 ≤ bonsai_fringe_count A (m+1) by omega)
    omega
  have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [bonsai_hook_two_sizes hA (by omega) (by omega) (by omega),
      big,show n-m = k+1 by omega,mul_add,mul_add,strict_expansion hA hn hk hm hmax]
  have hs : scale m * ((bonsai_fringe_count A (k+1):ℚ) / ((m:ℚ)*(m+1))) =
      ((m:ℚ)+2) * bonsai_fringe_count A (k+1) := by
    unfold scale
    field_simp
  have hl : scale m * ((bonsai_fringe_count A m:ℚ) /
      ((m:ℚ) + ↑(bonsai_fringe_count A (m+1) + 1))) =
      (m:ℚ) * (m+2 - (bonsai_fringe_count A (m+1):ℚ)) * bonsai_fringe_count A m := by
    unfold scale
    rcases (show bonsai_fringe_count A (m+1) = 0 ∨ bonsai_fringe_count A (m+1) = 1 by omega) with h|h
    · rw [h]; push_cast; field_simp; ring
    · rw [h]; push_cast
      field_simp
      <;> ring
  rw [hs,hl]
  unfold weight
  push_cast
  ring

end BonsaiLeafBalance

theorem bonsai_hook_leaf_balance {n k m : ℕ} {A B : Fin n → Fin n → Prop}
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
    let w := fun C : Fin n → Fin n → Prop =>
      ((m : ℤ)+2) * bonsai_fringe_count C (k+1) +
        m * ((m : ℤ)+2 - bonsai_fringe_count C (m+1)) * bonsai_fringe_count C m -
        2 * bonsai_fringe_leaf_total C k + m * bonsai_fringe_leaf_total C (m+1)
    w A = w B := by
  intro w
  obtain ⟨hleaf,hres⟩ := BonsaiLeafBalance.common_residue hk m e hsmall
  have h1 := BonsaiLeafBalance.full_expansion hA hn hk hm hmaxA
  have h2 := BonsaiLeafBalance.full_expansion hB hn hk hm hmaxB
  rw [he,hres,hc,hd,hleaf,h2] at h1
  have eq := add_left_cancel h1
  exact (Int.cast_injective (α:=ℚ) eq).symm
