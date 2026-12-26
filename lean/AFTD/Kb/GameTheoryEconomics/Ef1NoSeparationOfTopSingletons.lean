import AFTD.Prelude

/-!
# ef1_no_separation_of_top_singletons

Topic: fair_division   Node: 03692f010882

Provenance: original. Related work: OP-4560. Obstruction to a proposed identical-valuation construction starting with the n highest singletons. Generalizes 79694 and 79695.

Let n be at least two, m at least n+2 and H a set of n out of the m items with q in H. All agents value any bundle containing q at 5, the empty bundle at 0, a singleton in H other than q at 2, and any other singleton at 1. A bundle of size at least two avoiding q is worth −1 if it meets H and 3 otherwise. For every complete allocation satisfying EF1, where each ordered comparison allows at most one item deletion from the union, it is impossible that every agent receives exactly one member of H.
-/

open Finset

theorem ef1_no_separation_of_top_singletons {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (H : Finset (Fin m)) (hc : H.card = n) (q : Fin m) (hq : q ∈ H)
    (a : Fin m → Fin n) :
    let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
    let v : Finset (Fin m) → ℝ := fun X =>
      if q ∈ X then 5 else if X = ∅ then 0 else
      if (X ∩ H).Nonempty then (if X.card = 1 then 2 else -1)
      else if X.card = 1 then 1 else 3
    (∀ i j, v (A j) ≤ v (A i) ∨
      ∃ g ∈ A i ∪ A j, v ((A j).erase g) ≤ v ((A i).erase g)) →
      ¬ (∀ i, (A i ∩ H).card = 1) := by
  intro A v hpass hsep
  let j := a q
  have hj : q ∈ A j := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have vj : v (A j) = 5 := if_pos hj
  have other (i : Fin n) (hi : i ≠ j) : q ∉ A i := fun hi' => hi (mem_filter.mp hi').2.symm
  have small (X : Finset (Fin m)) (hx : q ∉ X) : v X < 5 := by
    unfold v
    rw [if_neg hx]
    split_ifs <;> norm_num
  have hsingle (i : Fin n) (hi : i ≠ j) : (A i).card = 1 := by
    have hit : (A i ∩ H).Nonempty := card_pos.mp (by rw [hsep]; omega)
    have ne : A i ≠ ∅ := by intro e; simp [e] at hit
    by_contra h
    have vi : v (A i) = -1 := by simp [v,other i hi,ne,hit,h]
    rcases hpass i j with e|⟨g,hg,e⟩
    · rw [vj] at e; exact (small _ (other i hi)).not_ge e
    rcases mem_union.mp hg with hg|hg
    · have hgj : g ∉ A j := fun hj' => hi
        ((mem_filter.mp hg).2.symm.trans (mem_filter.mp hj').2)
      rw [erase_eq_of_notMem hgj,vj] at e
      exact (small _ (fun he => other i hi (mem_of_mem_erase he))).not_ge e
    have hgi : g ∉ A i := fun hi' => hi
      ((mem_filter.mp hi').2.symm.trans (mem_filter.mp hg).2)
    rw [erase_eq_of_notMem hgi,vi] at e
    have hge : 0 ≤ v ((A j).erase g) := by
      by_cases eq : g = q
      · have he : ¬ ((A j).erase q ∩ H).Nonempty := by
          rintro ⟨x,hx⟩
          obtain ⟨hx,hxH⟩ := mem_inter.mp hx
          have h2 : 1 < (A j ∩ H).card := one_lt_card.mpr
            ⟨x,mem_inter.mpr ⟨mem_of_mem_erase hx,hxH⟩,q,mem_inter.mpr ⟨hj,hq⟩,(mem_erase.mp hx).1⟩
          rw [hsep] at h2; omega
        subst g
        unfold v
        rw [if_neg (notMem_erase _ _)]
        split_ifs <;> norm_num
      have hq' : q ∈ (A j).erase g := mem_erase.mpr ⟨Ne.symm eq,hj⟩
      simp [v,hq']
    exact (by norm_num : ¬ (0:ℝ) ≤ -1) (hge.trans e)
  have hbig : 3 ≤ (A j).card := by
    have hout : univ \ H ⊆ (A j).erase q := by
      intro x hx
      have hh := (mem_sdiff.mp hx).2
      refine mem_erase.mpr ⟨by rintro rfl; exact hh hq,?_⟩
      by_cases h : a x = j
      · exact mem_filter.mpr ⟨mem_univ _,h⟩
      have he : A (a x) ∩ H = A (a x) :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hsingle _ h,hsep])
      have hx' : x ∈ A (a x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact (hh (mem_inter.mp (show x ∈ A (a x) ∩ H by rwa [he])).2).elim
    have hh := card_le_card hout
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_erase_of_mem hj] at hh
    omega
  have ex : ∃ i : Fin n, i ≠ j := by
    have hsize : 1 < (univ : Finset (Fin n)).card := by rw [card_univ,Fintype.card_fin]; omega
    obtain ⟨x,_,y,_,hxy⟩ := one_lt_card.mp hsize
    by_cases e : x = j
    · exact ⟨y,by rintro rfl; exact hxy e⟩
    exact ⟨x,e⟩
  obtain ⟨i,hi⟩ := ex
  have hi' : (A i ∩ H).Nonempty := card_pos.mp (by rw [hsep]; omega)
  have ne : A i ≠ ∅ := by intro e; simp [e] at hi'
  have vi : v (A i) = 2 := by simp [v,other i hi,ne,hi',hsingle i hi]
  rcases hpass i j with e|⟨g,hg,e⟩
  · norm_num [vi,vj] at e
  rcases mem_union.mp hg with hg|hg
  · have hgj : g ∉ A j := fun hj' => hi
      ((mem_filter.mp hg).2.symm.trans (mem_filter.mp hj').2)
    rw [erase_eq_of_notMem hgj,vj] at e
    exact (small _ (fun he => other i hi (mem_of_mem_erase he))).not_ge e
  have hgi : g ∉ A i := fun hi' => hi
    ((mem_filter.mp hi').2.symm.trans (mem_filter.mp hg).2)
  rw [erase_eq_of_notMem hgi,vi] at e
  by_cases eq : g = q
  · subst g
    have he : ¬ ((A j).erase q ∩ H).Nonempty := by
      rintro ⟨x,hx⟩
      obtain ⟨hx,hxH⟩ := mem_inter.mp hx
      have h2 : 1 < (A j ∩ H).card := one_lt_card.mpr
        ⟨x,mem_inter.mpr ⟨mem_of_mem_erase hx,hxH⟩,q,mem_inter.mpr ⟨hj,hq⟩,(mem_erase.mp hx).1⟩
      rw [hsep] at h2; omega
    have h2 : 2 ≤ ((A j).erase q).card := by rw [card_erase_of_mem hj]; omega
    have ne' : (A j).erase q ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    have h1 : ((A j).erase q).card ≠ 1 := by omega
    unfold v at e
    rw [if_neg (notMem_erase _ _),if_neg ne',if_neg he,if_neg h1] at e
    norm_num at e
  have hq' : q ∈ (A j).erase g := mem_erase.mpr ⟨Ne.symm eq,hj⟩
  norm_num [v,hq'] at e
