import AFTD.Prelude

/-!
# mms_three_way_offers

Topic: fair_division   Node: 79593aca6d76

Provenance: helper lemma. Orthogonal arrays and switching towards OP-4106, arXiv:2612.31277 §4, in the self-dual block formulation.

Suppose any two trials share at most one label and an object can be requested by at most three labels. One can make initial and alternative offers of this object, each to at most one label per trial. They differ only on a fixed set of at most three trials. In either mode a requesting label misses out in at most one incident trial even when the tie choice varies. Giving a requesting label tie priority in the second mode guarantees it an offer there in at least one mode.
-/

theorem mms_three_way_offers {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (E : V → L → Prop)
    (uniq : ∀ ⦃x y a b⦄, x ≠ y → E x a → E y a → E x b → E y b → a = b)
    (I : Finset L) (small : I.card ≤ 3) :
    ∃ (S : Finset V) (p : V → L → Prop) (q : L → V → L → Prop),
      S.card ≤ 3 ∧
      (∀ x a b, p x a → p x b → a = b) ∧
      (∀ d x a b, q d x a → q d x b → a = b) ∧
      (∀ x ∉ S, ∀ d l, p x l ↔ q d x l) ∧
      (∀ x a, E x a → a ∈ I → p x a ∨ q a x a) ∧
      (∀ x y a, x ≠ y → E x a → E y a → a ∈ I → p x a ∨ p y a) ∧
      (∀ x y a d e, x ≠ y → E x a → E y a → a ∈ I → q d x a ∨ q e y a) := by
  classical
  have sz : Fintype.card I ≤ 3 := by simpa using small
  let c := fun a : L => if h : a ∈ I then
      Fin.castLE sz (Fintype.equivFin I (⟨a,h⟩ : I)) else 0
  have inj (a b) (ha : a ∈ I) (hb : b ∈ I) (he : c a = c b) : a = b := by
    simp only [c,dif_pos ha,dif_pos hb] at he
    have hh := Fin.castLE_injective sz he
    exact congrArg Subtype.val ((Fintype.equivFin I).injective hh)
  let play := fun x a => a ∈ I ∧ E x a
  let out := fun x a => ∃ b, play x b ∧ c b = c a + 1
  let back := fun x a => ∃ b, play x b ∧ c a = c b + 1
  let p := fun x a => play x a ∧ ¬ out x a
  let q := fun d x a => play x a ∧ (¬ back x a ∨ (out x a ∧ a = d))
  let S := Finset.univ.filter fun x => ∃ a b, play x a ∧ play x b ∧ a ≠ b
  have cyc : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  have diff : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hc : S.card ≤ 3 := by
    have ex (x : S) : ∃ k : Fin 3, ∃ a b, play x.1 a ∧ play x.1 b ∧ c a = k ∧ c b = k+1 := by
      obtain ⟨a,b,ha,hb,ne⟩ := (Finset.mem_filter.mp x.2).2
      rcases cyc (c a) (c b) (fun h => ne (inj a b ha.1 hb.1 h)) with h|h
      · exact ⟨_,a,b,ha,hb,rfl,h⟩
      · exact ⟨_,b,a,hb,ha,rfl,h⟩
    choose k a b ha hb ta tb using ex
    have hk : Function.Injective k := by
      intro x y h
      have ea := inj _ _ (ha x).1 (ha y).1 (by rw [ta,ta,h])
      have eb := inj _ _ (hb x).1 (hb y).1 (by rw [tb,tb,h])
      apply Subtype.ext
      by_contra hxy
      have e := uniq hxy (ha x).2 (by rw [ea];exact (ha y).2)
        (hb x).2 (by rw [eb]; exact (hb y).2)
      exact diff (k x) ((ta x).symm.trans ((congrArg c e).trans (tb x)))
    simpa using Fintype.card_le_of_injective _ hk
  refine ⟨S,p,q,hc,?_,?_,?_,?_,?_,?_⟩
  · rintro x a b ⟨ha,na⟩ ⟨hb,nb⟩
    by_contra ne
    rcases cyc (c a) (c b) (fun h => ne (inj a b ha.1 hb.1 h)) with h|h
    · exact na ⟨b,hb,h⟩
    · exact nb ⟨a,ha,h⟩
  · rintro d x a b ⟨ha,na⟩ ⟨hb,nb⟩
    have wins (a b) (ha : play x a) (hb : play x b) (h : c b = c a+1)
        (wa : ¬ back x a ∨ (out x a ∧ a = d))
        (wb : ¬ back x b ∨ (out x b ∧ b = d)) : False := by
      obtain ⟨⟨z,hz,hc⟩,e⟩ := wb.resolve_left (fun n => n ⟨a,ha,h⟩)
      have eq : c a = c z + 1 := by
        rw [hc,h]
        exact (show ∀ i : Fin 3, i = i+1+1+1 by decide) _
      have f := (wa.resolve_left (fun n => n ⟨z,hz,eq⟩)).2
      exact diff (c a) (by rwa [e,← f] at h)
    by_contra ne
    rcases cyc (c a) (c b) (fun h => ne (inj a b ha.1 hb.1 h)) with h|h
    · exact wins a b ha hb h na nb
    · exact wins b a hb ha h nb na
  · intro x hx d l
    by_cases hl : play x l
    · have hout : ¬ out x l := by
        rintro ⟨b,hb,h⟩
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,b,hl,hb,fun e =>
          diff (c l) (by rwa [← e] at h)⟩)
      have hback : ¬ back x l := by
        rintro ⟨b,hb,h⟩
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,b,hl,hb,fun e =>
          diff (c l) (by rwa [← e] at h)⟩)
      simp [p,q,hl,hout,hback]
    · simp [p,q,hl]
  · intro x a e h
    by_cases t : out x a
    · exact Or.inr ⟨⟨h,e⟩,Or.inr ⟨t,rfl⟩⟩
    · exact Or.inl ⟨⟨h,e⟩,t⟩
  · intro x y a ne e f h
    by_cases t : out x a
    · refine Or.inr ⟨⟨h,f⟩,?_⟩
      obtain ⟨b,hb,eb⟩ := t
      rintro ⟨j,hj,ej⟩
      have e' := inj _ _ hb.1 hj.1 (eb.trans ej.symm)
      have u := uniq ne e f hb.2 (by rw [e']; exact hj.2)
      exact diff (c a) (by rwa [← u] at eb)
    · exact Or.inl ⟨⟨h,e⟩,t⟩
  · intro x y a d e ne u v h
    by_cases t : back x a
    · refine Or.inr ⟨⟨h,v⟩,Or.inl ?_⟩
      obtain ⟨b,hb,eb⟩ := t
      rintro ⟨j,hj,ej⟩
      have e' := inj _ _ hb.1 hj.1 (add_right_cancel (eb.symm.trans ej))
      have w := uniq ne u v hb.2 (by rw [e']; exact hj.2)
      exact diff (c a) (by rwa [← w] at eb)
    · exact Or.inl ⟨⟨h,u⟩,Or.inl t⟩
