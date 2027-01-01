import AFTD.Prelude

/-!
# unit_rank_augment_set

Topic: social_choice   Node: 14c7bf3d8de5

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Finite path argument for a rank transfer in a table of triples.

On a finite subset O of Fin n let R and B be natural-valued labels with R injective there. Let a,b be distinct natural numbers absent among the R labels of O. Then there are positive x,r and a subset V of O with x among a,b, r equal to x or to an R label of V, and r absent from the labels B(i)+1 of O. Each R label of V is positive, and each B(i)+1 on V is x or an R label of V. For every integer-valued function f on the naturals, f(x) plus the sum of f(R(i)) on V equals f(r) plus the sum of f(B(i)+1) on V.
-/

theorem unit_rank_augment_set (n : ℕ) (O : Finset (Fin n)) (R B : Fin n → ℕ)
    (inj : Set.InjOn R (↑O)) (a b : ℕ) (ab : a ≠ b)
    (fresh : ∀ i ∈ O, R i ≠ a ∧ R i ≠ b) :
    ∃ x r : ℕ, ∃ V : Finset (Fin n),
      (x = a ∨ x = b) ∧ V ⊆ O ∧ 0 < x ∧ 0 < r ∧
      (r = x ∨ ∃ i ∈ V, R i = r) ∧ (∀ i ∈ O, B i + 1 ≠ r) ∧
      (∀ i ∈ V, 0 < R i ∧ (B i + 1 = x ∨ ∃ j ∈ V, R j = B i + 1)) ∧
      ∀ f : ℕ → ℤ, f x + ∑ i ∈ V, f (R i) = f r + ∑ i ∈ V, f (B i + 1) := by
  classical
  let W (x r : ℕ) (V : Finset (Fin n)) : Prop :=
    (x = a ∨ x = b) ∧ V ⊆ O ∧ (r = x ∨ ∃ i ∈ V, R i = r) ∧
    (∀ i ∈ V, B i + 1 = x ∨ ∃ j ∈ V, R j = B i + 1) ∧
    ∀ f : ℕ → ℤ, f x + ∑ i ∈ V, f (R i) = f r + ∑ i ∈ V, f (B i + 1)
  let poss (r : ℕ) : Prop := ∃ x V, W x r V
  have seed (x) (hx : x = a ∨ x = b) : poss x :=
    ⟨x,∅,hx,Finset.empty_subset _,Or.inl rfl,by simp,by simp⟩
  have extendW (r i) (hr : poss r) (hi : i ∈ O) (eq : B i + 1 = r) : poss (R i) := by
    obtain ⟨x,V,hx,hV,hend,hold,hf⟩ := hr
    have no : i ∉ V := by
      intro ii
      have e := hf (fun z => if z = r then 1 else 0)
      simp only [if_true] at e
      clear hend
      rw [Finset.sum_boole,Finset.sum_boole] at e
      have ip : 0 < (V.filter fun j => B j + 1 = r).card :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ii,eq⟩⟩
      by_cases xr : x = r
      · have empty : (V.filter fun j => R j = r) = ∅ := by
          ext j
          simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
          rintro ⟨jv,jr⟩
          obtain ⟨na,nb⟩ := fresh j (hV jv)
          rcases hx with h|h
          · exact na (jr.trans (xr.symm.trans h))
          · exact nb (jr.trans (xr.symm.trans h))
        rw [empty,Finset.card_empty,if_pos xr] at e
        omega
      · have ub : (V.filter fun j => R j = r).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro j hj l hl
          obtain ⟨jv,je⟩ := Finset.mem_filter.mp hj
          obtain ⟨lv,le⟩ := Finset.mem_filter.mp hl
          exact inj (hV jv) (hV lv) (je.trans le.symm)
        rw [if_neg xr] at e
        omega
    refine ⟨x,insert i V,hx,Finset.insert_subset hi hV,
      Or.inr ⟨i,Finset.mem_insert_self _ _,rfl⟩,?_,?_⟩
    · intro j hj
      have d : B j + 1 = x ∨ ∃ l ∈ V, R l = B j + 1 := by
        rcases Finset.mem_insert.mp hj with h|h
        · rw [h,eq]; exact hend
        exact hold j h
      exact d.imp_right fun ⟨l,lv,le⟩ => ⟨l,Finset.mem_insert_of_mem lv,le⟩
    · intro f
      rw [Finset.sum_insert no,Finset.sum_insert no,eq]
      have := hf f
      omega
  have stop : ∃ r, poss r ∧ 0 < r ∧ ∀ i ∈ O, B i + 1 ≠ r := by
    by_contra! bad
    let U := O.filter fun i => poss (R i)
    let K := insert a (insert b (U.image R))
    have af : a ∉ U.image R := by
      rintro h
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      exact (fresh i (Finset.mem_filter.mp hi).1).1 e
    have bf : b ∉ U.image R := by
      rintro h
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      exact (fresh i (Finset.mem_filter.mp hi).1).2 e
    have eq : K.card = U.card + 1 + 1 := by
      unfold K
      rw [Finset.card_insert_of_notMem (by simp [ab,af]),Finset.card_insert_of_notMem bf,
        Finset.card_image_of_injOn (inj.mono (by exact Finset.filter_subset _ _))]
    have sub : K ⊆ insert 0 (U.image fun i => B i + 1) := by
      intro r hr
      by_cases er : r = 0
      · exact Finset.mem_insert.mpr (Or.inl er)
      have rp : poss r := by
        simp only [K,Finset.mem_insert,Finset.mem_image] at hr
        rcases hr with e|e|⟨i,hi,rfl⟩
        · exact seed _ (Or.inl e)
        · exact seed _ (Or.inr e)
        · exact (Finset.mem_filter.mp hi).2
      obtain ⟨i,hi,e⟩ := bad r rp (by omega)
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,extendW r i rp hi e⟩,e⟩)
    have l := Finset.card_le_card sub
    have u := Finset.card_insert_le 0 (U.image fun i => B i + 1)
    have v := Finset.card_image_le (s:=U) (f:=fun i => B i + 1)
    omega
  obtain ⟨r,⟨x,V,hx,hV,hend,hold,hf⟩,pos,stop'⟩ := stop
  have e := hf (fun z => if z = 0 then 1 else 0)
  simp only [show r ≠ 0 by omega,if_false,Nat.add_one_ne_zero,Finset.sum_const_zero,add_zero] at e
  rw [Finset.sum_boole] at e
  refine ⟨x,r,V,hx,hV,?_,pos,hend,stop',?_,hf⟩
  · split at e <;> omega
  · intro i hi
    refine ⟨?_,hold i hi⟩
    by_contra! h
    have : 0 < (V.filter fun j => R j = 0).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by omega⟩⟩
    split at e <;> omega
