import AFTD.Prelude

/-!
# cycle_arm_group_partition_balanced_or_dominant

Topic: graphs   Node: 6071ecf5f6b9

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

A list of at least two positive integral arm lengths splits into two nonempty groups of totals a≤b such that b≤2a or the larger group is a singleton.
-/

open Finset

open Finset in
theorem cycle_arm_group_partition_balanced_or_dominant (n : ℕ) (hn : 2≤n)
    (L : Fin n → ℕ) (hL : ∀ i, 0<L i) :
    ∃ I : Finset (Fin n),
      let a := ∑ i ∈ I, L i
      let b := ∑ i ∈ univ \ I, L i
      1≤a ∧ a≤b ∧ (b≤2*a ∨ ∃ i, univ \ I={i}) := by
  classical
  let T := ∑ i,L i
  let W (I : Finset (Fin n)) := ∑ i ∈ I,L i
  have comp (I : Finset (Fin n)) : W (univ \ I)+W I=T := sum_sdiff (subset_univ I)
  have invol (I : Finset (Fin n)) : univ \ (univ \ I)=I := by ext j;simp
  have hT : n≤T := by
    have e := sum_le_sum (s:=univ) (fun i _ => (show 1≤L i from hL i))
    simpa [T] using e
  have choose (I : Finset (Fin n)) (h₁ : T≤3*W I) (h₂ : 3*W I≤2*T) :
      ∃ J : Finset (Fin n), 1≤W J ∧ W J≤W (univ \ J) ∧
        (W (univ \ J)≤2*W J ∨ ∃ i, univ \ J={i}) := by
    have ec := comp I
    by_cases h : W I≤W (univ \ I)
    · exact ⟨I,by omega,h,Or.inl (by omega)⟩
    · refine ⟨univ \ I,by omega,?_,?_⟩ <;> rw [invol]
      · omega
      · exact Or.inl (by omega)
  by_cases heavy : ∃ i,T≤3*L i
  · obtain ⟨i,hi⟩ := heavy
    have wi : W {i}=L i := by simp [W]
    by_cases hh : 3*L i≤2*T
    · exact choose {i} (by omega) (by omega)
    · letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
      obtain ⟨j,hj⟩ := exists_ne i
      have hj' : j∈univ \ ({i}:Finset (Fin n)) := by simp [hj]
      have lo := single_le_sum (fun x _ => Nat.zero_le (L x)) hj'
      have wj : L j≤W (univ \ {i}) := lo
      have pos := hL j
      have e := comp {i}
      refine ⟨univ \ {i},by omega,?_,Or.inr ⟨i,invol _⟩⟩
      change W (univ \ {i})≤W (univ \ (univ \ {i}))
      rw [invol];omega
  · let Q := (univ : Finset (Finset (Fin n))).filter (fun I => T≤3*W I)
    have top : (univ:Finset (Fin n))∈Q := mem_filter.mpr ⟨mem_univ _,by change T≤3*T;omega⟩
    obtain ⟨I,hI,minimal⟩ := exists_min_image Q W ⟨_,top⟩
    have h₁ := (mem_filter.mp hI).2
    have Ine : I.Nonempty := by
      by_contra! h
      have h' : W I=0 := by simp [h,W]
      omega
    obtain ⟨j,hj⟩ := Ine
    have erase := I.sum_erase_add L hj
    change W (I.erase j)+L j=W I at erase
    have pos := hL j
    have hsmall : 3*L j<T := by by_contra! h;exact heavy ⟨j,h⟩
    have less : 3*W (I.erase j)<T := by
      by_contra! he
      have mem : I.erase j∈Q := mem_filter.mpr ⟨mem_univ _,he⟩
      have := minimal _ mem
      omega
    exact choose I h₁ (by omega)
