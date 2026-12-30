import AFTD.Prelude

/-!
# kneser_overlap_exception_separation

Topic: combinatorics   Node: d28202eb6a84

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Necessary separation between the two exceptional endpoint pairs after kneser_endpoint_coupling. The label is zero for the full-section exception and s for the equal-rank star exception.

Let h,p,s,u,v,A be natural numbers, s ≥ 2 and u,v each either zero or s. Let a be a natural cutoff on subsets of an h-set, satisfying a(T) ≤ a(U) + |U minus T|. There are distinct w,x. Replacing an element by an absent w never increases the cutoff. Inserting any absent element when x is absent gives a value at most that from inserting x. Let P,Q be a partition into nonempty parts of all points except w. Suppose a takes value A on P,Q and on each with w inserted, with 2A+1=p+v. For a nonempty Z missing x with at least two points outside Z, suppose inserting x strictly decreases a and that 2(a(Z)+|Z|)+1 differs from p+h by s−u in absolute value. Then D=a(Z)+|Z|−A lies from 2 to h−2 inclusive. If u=v then h ≥ s+4 and h has the parity of s. If u and v differ then h is even and at least four.
-/

open Finset in
theorem kneser_overlap_exception_separation {h p s u v A : ℕ} (hs : 2 ≤ s)
    (hu : u = 0 ∨ u = s) (hv : v = 0 ∨ v = s)
    (a : Finset (Fin h) → ℕ) (w x : Fin h) (hwx : w ≠ x)
    (lip : ∀ T U, a T ≤ a U + (U \ T).card)
    (strong : ∀ T y, y ∈ T → w ∉ T → a (insert w (T.erase y)) ≤ a T)
    (weak : ∀ T y, x ∉ T → y ∉ T → a (insert y T) ≤ a (insert x T))
    (P Q Z : Finset (Fin h)) (hp : P.Nonempty) (hq : Q.Nonempty)
    (part : Disjoint P Q) (cover : P ∪ Q = univ.erase w)
    (hz : Z.Nonempty) (hx : x ∉ Z) (hc : Z.card + 2 ≤ h)
    (flat : a P = A ∧ a Q = A ∧ a (insert w P) = A ∧ a (insert w Q) = A)
    (level : 2*A+1 = p+v)
    (pivot : a (insert x Z) < a Z)
    (rank : 2*(a Z + Z.card) + 1 + (s-u) = p+h ∨
            2*(a Z + Z.card) + 1 = p+h + (s-u)) :
    (A+2 ≤ a Z + Z.card ∧ a Z + Z.card + 2 ≤ A+h) ∧
      ((u = v ∧ s+4 ≤ h ∧ h%2 = s%2) ∨ (u ≠ v ∧ 4 ≤ h ∧ h%2 = 0)) := by
  have pw : w ∉ P := by
    intro he
    have h : w ∈ P ∪ Q := mem_union_left _ he
    rw [cover] at h
    simp at h
  have qw : w ∉ Q := by
    intro he
    have h : w ∈ P ∪ Q := mem_union_right _ he
    rw [cover] at h
    simp at h
  obtain ⟨z,hz⟩ := hz
  have low (R : Finset (Fin h)) (hr : 2 ≤ R.card) (ar : a R = A) (zr : z ∈ R) :
      A+2 ≤ a Z + Z.card := by
    have estimate (T : Finset (Fin h)) (ht : 2 ≤ (T ∩ R).card) :
        A+2 ≤ a T + T.card := by
      have hh := lip R T
      have hcard := card_sdiff_add_card_inter T R
      omega
    by_cases hh : 2 ≤ (Z ∩ R).card
    · exact estimate Z hh
    have hy : (R \ Z).Nonempty := by
      rw [←card_pos]
      have b := card_sdiff_add_card_inter R Z
      rw [inter_comm] at b
      omega
    obtain ⟨y,hy⟩ := hy
    obtain ⟨yr,yz⟩ := mem_sdiff.mp hy
    have sub : ({y,z} : Finset (Fin h)) ⊆ (insert y Z) ∩ R := by
      simp [insert_subset_iff,yr,hz,zr]
    have diff : y ≠ z := fun eq => yz (eq.symm ▸ hz)
    have ge : 2 ≤ ((insert y Z) ∩ R).card := by
      simpa [diff] using card_le_card sub
    have h0 := estimate _ ge
    have h1 := weak Z y hx yz
    rw [card_insert_of_notMem yz] at h0
    omega
  have ll : A+2 ≤ a Z + Z.card := by
    have either : z ∈ insert w P ∨ z ∈ insert w Q := by
      by_cases e : z = w
      · simp [e]
      have hz' : z ∈ P ∪ Q := by rw [cover]; simp [e]
      simpa [e] using hz'
    rcases either with h|h
    · refine low _ ?_ flat.2.2.1 h
      rw [card_insert_of_notMem pw]
      exact Nat.succ_le_succ (card_pos.mpr hp)
    · refine low _ ?_ flat.2.2.2 h
      rw [card_insert_of_notMem qw]
      exact Nat.succ_le_succ (card_pos.mpr hq)
  have up (R : Finset (Fin h)) (ar : a R = A) (wr : w ∉ R) (hw : w ∈ Z)
      (non : 0 < (R \ Z).card) : a Z + 1 ≤ A + (R \ Z).card := by
    obtain ⟨y,hy⟩ := card_pos.mp non
    obtain ⟨yr,yz⟩ := mem_sdiff.mp hy
    have b := lip Z (insert w (R.erase y))
    have c := strong R y yr wr
    have e : insert w (R.erase y) \ Z = (R \ Z).erase y := by
      ext t
      simp only [mem_sdiff,mem_insert,mem_erase]
      constructor
      · rintro ⟨rfl|h,tn⟩
        · exact (tn hw).elim
        exact ⟨h.1,h.2,tn⟩
      rintro ⟨ne,ht,tn⟩
      exact ⟨Or.inr ⟨ne,ht⟩,tn⟩
    rw [e,card_erase_of_mem (mem_sdiff.mpr ⟨yr,yz⟩)] at b
    omega
  have uu : a Z + Z.card + 2 ≤ A+h := by
    have ap := lip Z P
    have aq := lip Z Q
    have d : Disjoint (P \ Z) (Q \ Z) :=
      Disjoint.mono sdiff_subset sdiff_subset part
    have c := card_union_of_disjoint d
    rw [←union_sdiff_distrib,cover] at c
    have e : univ.erase w \ Z = Zᶜ.erase w := by
      ext t
      simp
    rw [e] at c
    obtain ⟨fp,fq,_⟩ := flat
    by_cases hw : w ∈ Z
    · rw [erase_eq_of_notMem (by simpa using hw),card_compl,Fintype.card_fin] at c
      by_cases pe : 0 < (P \ Z).card
      · by_cases qe : 0 < (Q \ Z).card
        · have h1 := up P fp pw hw pe
          have h2 := up Q fq qw hw qe
          omega
        omega
      omega
    · rw [card_erase_of_mem (by simpa using hw),card_compl,Fintype.card_fin] at c
      omega
  exact ⟨⟨ll,uu⟩,by omega⟩
