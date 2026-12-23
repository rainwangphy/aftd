import AFTD.Prelude

/-!
# mms_five_star_bound

Topic: fair_division   Node: cb4d05aa384c

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

An intersecting simple graph on five vertices with at least eight ordered edge incidences has exactly eight and is a full star.
-/

theorem mms_five_star_bound (S : Fin 5 → Finset (Fin 5))
    (hn : ∀ x, x ∉ S x)
    (hs : ∀ x y, y ∈ S x → x ∈ S y)
    (hp : ∀ x y u v, y ∈ S x → v ∈ S u → x = u ∨ x = v ∨ y = u ∨ y = v)
    (hh : 8 ≤ ∑ x, (S x).card) :
    (∑ x, (S x).card) = 8 ∧ ∃ a, ∀ x y, y ∈ S x ↔ (x ≠ y ∧ (x = a ∨ y = a)) := by
  classical
  have hc : ∃ a, ∀ x y, y ∈ S x → x = a ∨ y = a := by
    by_contra! no
    have deg (x : Fin 5) : (S x).card ≤ 2 := by
      obtain ⟨u,v,hv,hxu,hxv⟩ := no x
      have hsub : S x ⊆ ({u,v} : Finset (Fin 5)) := by
        intro y hy
        rcases hp x y u v hy hv with he | he | he | he
        · exact (hxu he.symm).elim
        · exact (hxv he.symm).elim
        · simp [he]
        · simp [he]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    obtain ⟨x,hx⟩ : ∃ x, 1 < (S x).card := by
      by_contra! low
      have lt := Finset.sum_le_sum (s := Finset.univ) (fun x _ => low x)
      simp at lt
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hx
    obtain ⟨u,v,hv,hux,hvx⟩ := no x
    have ha' : a = u ∨ a = v :=
      (hp x a u v ha hv).resolve_left (Ne.symm hux) |>.resolve_left (Ne.symm hvx)
    have hb' : b = u ∨ b = v :=
      (hp x b u v hb hv).resolve_left (Ne.symm hux) |>.resolve_left (Ne.symm hvx)
    have he : b ∈ S a := by
      rcases ha' with e | e <;> rcases hb' with f | f
      · exact (hab (e.trans f.symm)).elim
      · simpa only [e,f] using hv
      · simpa only [e,f] using hs u v hv
      · exact (hab (e.trans f.symm)).elim
    let T : Finset (Fin 5) := {x,a,b}
    have sub : (∑ y, (S y).card) = ∑ y ∈ T, (S y).card := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at hy
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have f := hp y z x a hz ha
      have g := hp y z x b hz hb
      have k := hp y z a b hz he
      rcases hy with ⟨hyx,hya,hyb⟩
      have l : z = x := by
        rcases f with h|h|h|h
        · contradiction
        · contradiction
        · exact h
        · rcases g with l|l|l|l
          · contradiction
          · contradiction
          · exact l
          · exact (hab (h.symm.trans l)).elim
      rcases k with h|h|h|h
      · contradiction
      · contradiction
      · exact hn x (by simpa only [(l.symm.trans h).symm] using ha)
      · exact hn x (by simpa only [(l.symm.trans h).symm] using hb)
    have card : T.card ≤ 3 :=
      Finset.card_le_three
    have lt := Finset.sum_le_sum (s := T) (fun x _ => deg x)
    simp only [Finset.sum_const,smul_eq_mul] at lt
    omega
  obtain ⟨a,ha⟩ := hc
  let D : Fin 5 → Finset (Fin 5) :=
    fun x => if x = a then Finset.univ.erase a else {a}
  have sub (x) : S x ⊆ D x := by
    intro y hy
    by_cases e : x = a
    · subst x
      simpa [D] using (show y ≠ a from fun eq => hn a (eq ▸ hy))
    · simpa [D,e] using (ha x y hy).resolve_left e
  have count : (∑ x, (D x).card) = 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have e : ∑ x ∈ Finset.univ.erase a, (D x).card =
        ∑ _x ∈ Finset.univ.erase a, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [D,(Finset.mem_erase.mp hx).1]
    rw [e]
    simp [D]
  have hle (x) := Finset.card_le_card (sub x)
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hle x)
  refine ⟨by omega,a,?_⟩
  have eq (x) : S x = D x := by
    apply Finset.eq_of_subset_of_card_le (sub x)
    by_contra! gt
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => hle x)
      ⟨x,Finset.mem_univ x,gt⟩
    omega
  intro x y
  rw [eq]
  by_cases e : x = a
  · subst x
    simp [D,ne_comm]
  · by_cases f : y = a
    · subst y
      simp [D,e]
    · simp [D,e,f]
