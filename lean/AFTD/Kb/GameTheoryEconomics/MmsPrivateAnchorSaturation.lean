import AFTD.Prelude

/-!
# mms_private_anchor_saturation

Topic: fair_division   Node: b46890b855b0

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Consider a finite set J of at least three labels and an equally large finite set V of players, in types with decidable equality. Let R a h y be a relation on two labels and a player. Within J and V, at each a and y there is at most one h different from a such that R a h y. Suppose that for every h and every two distinct labels a,e both different from h, some player y in V satisfies R a h y and R e h y. There is a function from labels to players restricting to a bijection from J to V, such that for every h in J its assigned player y satisfies R a h y for every a in J other than h.
-/

theorem mms_private_anchor_saturation {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (J : Finset β) (V : Finset ι) (R : β → β → ι → Prop) :
    3 ≤ J.card → V.card = J.card →
    (∀ a ∈ J, ∀ h ∈ J, ∀ k ∈ J, ∀ y ∈ V, h ≠ a → k ≠ a → R a h y → R a k y → h = k) →
    (∀ h ∈ J, ∀ a ∈ J, ∀ e ∈ J, h ≠ a → h ≠ e → a ≠ e →
      ∃ y ∈ V, R a h y ∧ R e h y) →
    ∃ f : β → ι, Set.BijOn f (↑J) (↑V) ∧ ∀ h ∈ J, ∀ a ∈ J, h ≠ a → R a h (f h) := by
  classical
  intro big size uniq pay
  let G : Finset β → β → ι → Prop := fun T u z =>
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ u ≠ p ∧ u ≠ q ∧ R p u z ∧ R q u z
  have key : ∀ h ∈ J, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, h ≠ a → h ≠ b → h ≠ c → a ≠ b → a ≠ c →
      b ≠ c → ∀ y ∈ V, ∀ z ∈ V, R a h y → R b h y → R a h z → R c h z → y = z := by
    intro h hh a ha b hb c hc h1 h2 h3 ab ac bc y hy z hz r1 r2 r3 r4
    let T : Finset β := {a, b, c}
    have tj : T ⊆ J := by
      intro x m
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl <;> assumption
    have one : ∀ u ∈ J, ∀ v ∈ J, ∀ w ∈ V, G T u w → G T v w → u = v := by
      rintro u hu v hv w hw ⟨p, hp, q, hq, pq, up, uq, rp, rq⟩ ⟨p', hp', q', hq', pq', vp, vq, rp', rq'⟩
      have share : p = p' ∨ p = q' ∨ q = p' ∨ q = q' := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hq hp' hq'
        grind
      rcases share with e | e | e | e
      · subst e; exact uniq p (tj hp) u hu v hv w hw up vp rp rp'
      · subst e; exact uniq p (tj hp) u hu v hv w hw up vq rp rq'
      · subst e; exact uniq q (tj hq) u hu v hv w hw uq vp rq rp'
      · subst e; exact uniq q (tj hq) u hu v hv w hw uq vq rq rq'
    have ma : a ∈ T := by simp [T]
    have mb : b ∈ T := by simp [T]
    have mc : c ∈ T := by simp [T]
    have ex : ∀ u : β, ∃ w, u ∈ J → w ∈ V ∧ G T u w := by
      intro u
      by_cases hu : u ∈ J
      · have two : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ u ≠ p ∧ u ≠ q := by
          by_cases ua : u = a
          · exact ⟨b, mb, c, mc, bc, ua ▸ ab, ua ▸ ac⟩
          by_cases ub : u = b
          · exact ⟨a, ma, c, mc, ac, ua, ub ▸ bc⟩
          exact ⟨a, ma, b, mb, ab, ua, ub⟩
        obtain ⟨p, hp, q, hq, pq, up, uq⟩ := two
        obtain ⟨w, hw, s, t⟩ := pay u hu p (tj hp) q (tj hq) up uq pq
        exact ⟨w, fun _ => ⟨hw, p, hp, q, hq, pq, up, uq, s, t⟩⟩
      · exact ⟨y, fun k => (hu k).elim⟩
    choose g hg using ex
    let f : β → ι := fun u => if u = h then y else g u
    have gy : G T h y := ⟨a, ma, b, mb, ab, h1, h2, r1, r2⟩
    have gz : G T h z := ⟨a, ma, c, mc, ac, h1, h3, r3, r4⟩
    have ok : ∀ u ∈ J, f u ∈ V ∧ G T u (f u) := by
      intro u hu
      by_cases e : u = h
      · subst e
        simpa [f] using And.intro hy gy
      · simpa [f, e] using hg u hu
    have inj : Set.InjOn f J := by
      intro u hu v hv e
      refine one u hu v hv (f u) (ok u hu).1 (ok u hu).2 ?_
      rw [e]
      exact (ok v hv).2
    have im : J.image f = V := by
      apply Finset.eq_of_subset_of_card_le
      · intro w m
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp m
        exact (ok u hu).1
      · rw [Finset.card_image_of_injOn inj, size]
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp (im ▸ hz)
    have eq : u = h := one u hu h hh z hz (e ▸ (ok u hu).2) gz
    subst eq
    simpa [f] using e
  have all : ∀ h : β, ∃ y, h ∈ J → y ∈ V ∧ ∀ a ∈ J, h ≠ a → R a h y := by
    intro h
    by_cases hh : h ∈ J
    · have c2 : 1 < (J.erase h).card := by rw [Finset.card_erase_of_mem hh]; omega
      obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp c2
      obtain ⟨na, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨nb, hb⟩ := Finset.mem_erase.mp hb
      obtain ⟨y, hy, r, s⟩ := pay h hh a ha b hb na.symm nb.symm ab
      refine ⟨y, fun _ => ⟨hy, fun c hc nc => ?_⟩⟩
      by_cases ca : c = a
      · exact ca ▸ r
      by_cases cb : c = b
      · exact cb ▸ s
      obtain ⟨z, hz, t, u⟩ := pay h hh a ha c hc na.symm nc (Ne.symm ca)
      rw [key h hh a ha b hb c hc na.symm nb.symm nc ab (Ne.symm ca) (Ne.symm cb) y hy z hz r s t u]
      exact u
    · obtain ⟨y, _⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨y, fun k => (hh k).elim⟩
  choose f hf using all
  have inj : Set.InjOn f J := by
    intro u hu v hv e
    have c1 : 0 < ((J.erase u).erase v).card := by
      have p := Finset.pred_card_le_card_erase (s := J.erase u) (a := v)
      rw [Finset.card_erase_of_mem hu] at p
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp c1
    obtain ⟨av, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨au, ha⟩ := Finset.mem_erase.mp ha
    refine uniq a ha u hu v hv (f u) (hf u hu).1 au.symm av.symm ((hf u hu).2 a ha au.symm) ?_
    rw [e]
    exact (hf v hv).2 a ha av.symm
  have im : J.image f = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro w m
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp m
      exact (hf u hu).1
    · rw [Finset.card_image_of_injOn inj, size]
  refine ⟨f, ⟨fun u hu => (hf u hu).1, inj, ?_⟩, fun h hh a ha n => (hf h hh).2 a ha n⟩
  intro w hw
  obtain ⟨u, hu, e⟩ := Finset.mem_image.mp (im ▸ hw)
  exact ⟨u, hu, e⟩
