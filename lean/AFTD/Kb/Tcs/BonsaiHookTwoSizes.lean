import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiStrictHook
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_hook_two_sizes

Topic: combinatorics   Node: de73e0bd6cf1

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

For an ancestor order on n vertices and 0 < m < n with n ≤ 2m, the hook at m equals the strict hook plus the number of subtrees of order n−m divided by m(m+1), plus the number of subtrees of order m divided by m plus the number of strictly larger subtrees. The last denominator is the sum of those two numbers.
-/

open Finset in
theorem bonsai_descendants_mem {n : ℕ} (A : Fin n → Fin n → Prop) (x y : Fin n) :
    y ∈ bonsai_descendants A x ↔ A x y := by
  classical
  simp [bonsai_descendants]

open Finset in
theorem bonsai_descendants_nested {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {x y : Fin n} (h : A x y) :
    bonsai_descendants A y ⊆ bonsai_descendants A x := by
  intro z hz
  exact (bonsai_descendants_mem _ _ _).mpr (hA.2.2.1 _ _ _ h ((bonsai_descendants_mem _ _ _).mp hz))

open Finset in
theorem bonsai_descendants_injective {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) : Function.Injective (bonsai_descendants A) := by
  intro x y he
  have self (u : Fin n) := (bonsai_descendants_mem A u u).mpr (hA.1 u)
  apply hA.2.1
  · rw [← bonsai_descendants_mem A, he]
    exact self _
  · rw [← bonsai_descendants_mem A, ← he]
    exact self _

open Finset in
theorem bonsai_descendants_comparable {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : ¬ Disjoint (bonsai_descendants A x) (bonsai_descendants A y)) :
    bonsai_descendants A x ⊆ bonsai_descendants A y ∨ bonsai_descendants A y ⊆ bonsai_descendants A x := by
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp h
  exact (hA.2.2.2.2 x y z ((bonsai_descendants_mem _ _ _).mp hx)
    ((bonsai_descendants_mem _ _ _).mp hy)).symm.imp
    (bonsai_descendants_nested hA) (bonsai_descendants_nested hA)

open Finset in
private theorem bonsai_cut_point {n m : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hm : 0 < m) (hmn : m < n) (hhalf : n ≤ 2*m)
    {S : Finset (Fin n)} (hS : S.card = m) :
    let D := bonsai_descendants A
    let big := (univ.filter (fun v => m < (D v).card)).card
    let q := (({u : Fin n | ∀ v ∈ S, A u v}.ncard : ℚ) /
              ({u : Fin n | ∃ v ∈ S, A u v}.ncard : ℚ))
    let base := ((univ.filter (fun x => S ⊂ D x)).card : ℚ) /
                ((univ.filter (fun x => ¬ D x ⊂ Sᶜ)).card : ℚ)
    q = base + (∑ x : Fin n, if D x = Sᶜ then (1 : ℚ) / (m * ((m : ℚ)+1)) else 0) +
      (∑ x : Fin n, if D x = S then (1 : ℚ) / ((m : ℚ) + big) else 0) := by
  classical
  intro D big q base
  let I := univ.filter (fun x => S ⊆ D x)
  let J := univ.filter (fun x => ¬ D x ⊆ Sᶜ)
  let I' := univ.filter (fun x => S ⊂ D x)
  let J' := univ.filter (fun x => ¬ D x ⊂ Sᶜ)
  have self (x : Fin n) : x ∈ D x := (bonsai_descendants_mem _ _ _).mpr (hA.1 x)
  have hi : {u : Fin n | ∀ v ∈ S, A u v} = (I : Set (Fin n)) := by
    ext x
    simp [I,D,Finset.subset_iff,bonsai_descendants_mem]
  have hj : {u : Fin n | ∃ v ∈ S, A u v} = (J : Set (Fin n)) := by
    ext x
    simp [J,D,Finset.subset_compl_iff_disjoint_left,Finset.not_disjoint_iff,bonsai_descendants_mem]
  have hq : q = (I.card : ℚ) / J.card := by
    dsimp only [q]
    rw [hi,hj, Set.ncard_coe_finset, Set.ncard_coe_finset]
  change q = (I'.card : ℚ) / J'.card + _ + _
  rw [hq]
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have root (x : Fin n) : r ∈ D x → x = r :=
    fun h => hA.2.1 x r ((bonsai_descendants_mem _ _ _).mp h) (hr x)
  have dr : D r = univ := by ext v; simp [D,bonsai_descendants_mem,hr]
  have small (x : Fin n) (h : (D x).card < n) : r ∉ D x := by
    intro h'
    rw [root x h', dr, card_univ, Fintype.card_fin] at h
    exact lt_irrefl _ h
  have inj : Function.Injective D := bonsai_descendants_injective hA
  have cc : (Sᶜ).card = n-m := by simp [card_compl,hS]
  have eqI (h : ∀ x, D x ≠ S) : I = I' := by
    ext x
    simp [I,I',Finset.ssubset_iff_subset_ne,Ne.symm (h x)]
  have eqJ (h : ∀ x, D x ≠ Sᶜ) : J = J' := by
    ext x
    simp [J,J',Finset.ssubset_iff_subset_ne,h x]
  by_cases hc : ∃ x, D x = Sᶜ
  · obtain ⟨x,hx⟩ := hc
    have rh : r ∈ S := by
      have hh := small x (by rw [hx,cc]; omega)
      simpa [hx] using hh
    have hn (y : Fin n) : D y ≠ S := by
      intro h
      exact small y (by rw [h,hS]; omega) (h.symm ▸ rh)
    have Ii : I = {r} := by
      ext y
      simp only [I,mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hy => root y (hy rh),fun h => by rw [h,dr]; exact subset_univ S⟩
    have Jj : J = S := by
      ext y
      simp only [J,mem_filter,mem_univ,true_and]
      constructor
      · intro h
        by_contra hy
        have he : y ∈ D x := by rw [hx]; exact mem_compl.mpr hy
        exact h (hx ▸ bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp he))
      · exact fun hy h => mem_compl.mp (h (self y)) hy
    have Jj' : J' = insert x J := by
      ext y
      simp [J',J,Finset.ssubset_iff_subset_ne,← hx, inj.eq_iff]
      tauto
    have xj : x ∉ J := by rw [Jj]; exact mem_compl.mp (hx ▸ self x)
    have hsum (y : Fin n) : D y = Sᶜ ↔ y = x := by rw [← hx,inj.eq_iff]
    rw [← eqI hn,Jj',card_insert_of_notMem xj,Jj,hS,Ii,card_singleton]
    simp [hn,hsum]
    have hp : (0:ℚ) < m := by exact_mod_cast hm
    field_simp
    <;> ring
  · push Not at hc
    rw [← eqJ hc]
    by_cases hs : ∃ x, D x = S
    · obtain ⟨x,hx⟩ := hs
      have hsum (y : Fin n) : D y = S ↔ y = x := by rw [← hx, inj.eq_iff]
      have Ii : I = insert x I' := by
        ext y
        simp [I,I',Finset.ssubset_iff_subset_ne,← hx,inj.eq_iff]
        constructor
        · intro h
          by_cases e : y = x
          · exact Or.inl e
          · exact Or.inr ⟨h, Ne.symm e⟩
        · rintro (rfl|h)
          · exact Subset.rfl
          · exact h.1
      have xi : x ∉ I' := by simp [I',hx]
      let U := univ.filter (fun v => m < (D v).card)
      have hmem (y : Fin n) : y ∈ U ↔ m < (D y).card := by simp [U]
      have hsub (y : Fin n) (hy : y ∈ S) : D y ⊆ S := by
        rw [← hx] at hy ⊢
        exact bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy)
      have hd : Disjoint S U := by
        refine disjoint_left.mpr ?_
        intro y hy hu
        exact (not_lt_of_ge ((card_le_card (hsub y hy)).trans hS.le)) ((hmem y).mp hu)
      have Jj : J = S ∪ U := by
        ext y
        simp only [J,mem_filter,mem_univ,true_and,mem_union,hmem]
        rw [subset_compl_iff_disjoint_right]
        constructor
        · intro hy
          rw [← hx] at hy
          rcases bonsai_descendants_comparable hA hy with hp|hp
          · exact Or.inl (hx ▸ hp (self y))
          · by_cases e : D x = D y
            · rw [← inj e]
              exact Or.inl (hx ▸ self x)
            · have ht : (D x).card < (D y).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hp,e⟩)
              rw [hx,hS] at ht
              exact Or.inr ht
        · rintro (hy|hy) hh
          · exact disjoint_left.mp hh (self y) hy
          · have hu := card_le_univ (D y ∪ S)
            rw [card_union_of_disjoint hh, hS, Fintype.card_fin] at hu
            omega
      have jc : J.card = m + big := by
        rw [Jj,card_union_of_disjoint hd,hS]
      rw [Ii,card_insert_of_notMem xi,jc]
      simp [hc,hsum,add_div]
    · push Not at hs
      rw [← eqI hs]
      simp [hc,hs]

theorem bonsai_hook_two_sizes {n m : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hm : 0 < m) (hmn : m < n) (hhalf : n ≤ 2*m) :
    bonsai_hook_moment A m = bonsai_strict_hook A m +
      (bonsai_fringe_count A (n-m) : ℚ) / ((m : ℚ) * (m+1)) +
      (bonsai_fringe_count A m : ℚ) /
        ((m : ℚ) + (Finset.univ.filter (fun x => m < (bonsai_descendants A x).card)).card) := by
  classical
  unfold bonsai_hook_moment bonsai_strict_hook
  let D := bonsai_descendants A
  let big := (Finset.univ.filter (fun x => m < (D x).card)).card
  let F := (Finset.univ : Finset (Fin n)).powersetCard m
  have h1 : (bonsai_fringe_count A (n-m) : ℚ) / ((m : ℚ) * (m+1)) =
      ∑ S ∈ F, ∑ x : Fin n, if D x = Sᶜ then (1 : ℚ) / (m * ((m : ℚ)+1)) else 0 := by
    rw [Finset.sum_comm]
    have hc (x : Fin n) (S : Finset (Fin n)) : D x = Sᶜ ↔ (D x)ᶜ = S :=
      ⟨fun h => by rw [h,compl_compl],fun h => by rw [← h,compl_compl]⟩
    have ht (x : Fin n) : (D x)ᶜ ∈ F ↔ (D x).card = n-m := by
      simp only [F,Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.card_compl,Fintype.card_fin]
      omega
    simp_rw [hc,Finset.sum_ite_eq,ht]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one_div]
    rfl
  have h2 : (bonsai_fringe_count A m : ℚ) / ((m : ℚ) + big) =
      ∑ S ∈ F, ∑ x : Fin n, if D x = S then (1 : ℚ) / ((m : ℚ)+big) else 0 := by
    rw [Finset.sum_comm]
    have ht (x : Fin n) : D x ∈ F ↔ (D x).card = m := by simp [F]
    simp_rw [Finset.sum_ite_eq,ht]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one_div]
    rfl
  rw [h1,h2,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro S hS
  exact bonsai_cut_point hA hm hmn hhalf (Finset.mem_powersetCard.mp hS).2
