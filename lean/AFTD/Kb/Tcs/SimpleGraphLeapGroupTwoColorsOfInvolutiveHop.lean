import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsHop
import AFTD.Kb.Tcs.SimpleGraphLeapGroup
import AFTD.Kb.Tcs.SimpleGraphLeapGroupWalkSwapOfInvolutiveHop

/-!
# simple_graph_leap_group_two_colors_of_involutive_hop

Topic: graphs   Node: d871f23d3d54

Provenance: helper lemma. Helper for OP-300, arXiv:2610.18463 Question 5.4, IN-2648. Prior family classification in Leap groups of prisms and hypercubes, 2026-11-27, https://the-omega-institute.github.io/trureturing-mdbook/Problems/schachner-udell-2026-question-5-4.html . Here we use a single involutive adjacency-preserving hop for the whole graph.

Let G be a preconnected simple graph on a finite nonempty type V with |V| = 2m, and let c be a proper Boolean coloring. Assume t is an involutive hop preserving adjacency. A permutation belongs to the leap group exactly when it preserves the color of every vertex or changes the color of every vertex. The leap group has order 2 times (m!)².
-/

theorem simple_graph_leap_group_two_colors_of_involutive_hop
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (hc : G.Preconnected)
    (t : Equiv.Perm V) (ht : simple_graph_is_hop G t) (hi : Function.Involutive t)
    (ha : ∀ x y, G.Adj x y → G.Adj (t x) (t y))
    (c : G.Coloring Bool) (m : ℕ) (hm : Fintype.card V = 2*m) :
    (∀ g : Equiv.Perm V, g ∈ simple_graph_leap_group G ↔
      (∀ x, c (g x) = c x) ∨ (∀ x, c (g x) ≠ c x)) ∧
    Nat.card (simple_graph_leap_group G) = 2 * m.factorial ^ 2 := by
  classical
  have two : ∀ a b d : Bool, a ≠ b → b ≠ d → a = d := by decide
  let L := simple_graph_leap_group G
  let P : V → Prop := fun x => c x = true
  let A := {x // P x}
  let B := {x // ¬ P x}
  let D := Equiv.Perm A × Equiv.Perm B
  let k : D → Equiv.Perm V := fun d => Equiv.Perm.subtypeCongr d.1 d.2
  have ki : Function.Injective k := Equiv.Perm.subtypeCongrHom_injective P
  have kp : ∀ d : D, ∀ x, c (k d x) = c x := by
    intro d x
    apply Bool.eq_iff_iff.mpr
    change P (d.1.subtypeCongr d.2 x) ↔ P x
    by_cases h : P x
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ h]
      exact iff_of_true (d.1 ⟨x,h⟩).property h
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ h]
      exact iff_of_false (d.2 ⟨x,h⟩).property h
  have ks : ∀ g : Equiv.Perm V, (∀ x, c (g x) = c x) → ∃ d : D, k d = g := by
    intro g hg
    have h : ∀ x, P (g x) ↔ P x := fun x => Bool.eq_iff_iff.mp (hg x)
    refine ⟨(g.subtypePerm h, g.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (h x))), ?_⟩
    apply Equiv.Perm.ext
    intro x
    dsimp only [k]
    by_cases hx : P x
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
      rfl
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
      rfl
  have emb : ∀ (Q : V → Prop) [DecidablePred Q], (∀ x y, Q x → Q y → c x = c y) →
      ∀ f : Equiv.Perm (Subtype Q), Equiv.Perm.ofSubtype f ∈ L := by
    intro Q _ hQ f
    induction f using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact L.one_mem
    | swap_mul f a b _ ih =>
      rw [map_mul, Equiv.Perm.ofSubtype_swap_eq]
      obtain ⟨w⟩ := hc a b
      have he := (c.even_length_iff_congr w).mpr
        (Bool.eq_iff_iff.mp (hQ a b a.property b.property))
      exact L.mul_mem ((simple_graph_leap_group_walk_swap_of_involutive_hop G t ht hi ha w).1 he) ih
  have km : ∀ d : D, k d ∈ L := by
    intro d
    have ka := emb P (fun _ _ hx hy => hx.trans hy.symm) d.1
    have kb := emb (fun x => ¬ P x)
      (fun _ _ hx hy => Bool.eq_iff_iff.mpr (iff_of_false hx hy)) d.2
    have eq : k d = Equiv.Perm.ofSubtype d.1 * Equiv.Perm.ofSubtype d.2 := by
      apply Equiv.Perm.ext
      intro x
      dsimp only [k, Equiv.Perm.mul_apply]
      by_cases hx : P x
      · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem d.2 (not_not.mpr hx),
          Equiv.Perm.ofSubtype_apply_of_mem _ hx]
      · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx,
          Equiv.Perm.ofSubtype_apply_of_mem d.2 hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem d.1 (d.2 ⟨x,hx⟩).property]
    rw [eq]
    exact L.mul_mem ka kb
  have tt : ∀ x, c (t x) ≠ c x := fun x => (c.valid (ht x)).symm
  have tm : t ∈ L := Subgroup.subset_closure ht
  have opp : ∀ g : Equiv.Perm V, (∀ x, c (g x) ≠ c x) → ∃ d : D, t * k d = g := by
    intro g hg
    have eq : ∀ x, c ((t * g) x) = c x := by
      intro x
      rw [Equiv.Perm.mul_apply]
      have h := tt (g x)
      have h' := hg x
      exact two _ _ _ h h'
    obtain ⟨d,hd⟩ := ks _ eq
    refine ⟨d, ?_⟩
    rw [hd]
    exact Equiv.Perm.ext (fun x => hi (g x))
  have mem : ∀ g : Equiv.Perm V, g ∈ L ↔
      (∀ x, c (g x) = c x) ∨ (∀ x, c (g x) ≠ c x) := by
    intro g
    constructor
    · intro hg
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · intro f hf
        right
        exact fun x => (c.valid (hf x)).symm
      · exact .inl (fun _ => rfl)
      · intro f g _ _ h₁ h₂
        rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
        · exact .inl (fun x => (h₁ _).trans (h₂ x))
        · exact .inr (fun x => (h₁ _).trans_ne (h₂ x))
        · exact .inr (fun x => (h₁ _).trans_eq (h₂ x))
        · left
          intro x
          rw [Equiv.Perm.mul_apply]
          specialize h₁ (g x)
          specialize h₂ x
          exact two _ _ _ h₁ h₂
      · intro f _ h
        rcases h with h|h
        · left
          intro x
          simpa using (h (f⁻¹ x)).symm
        · right
          intro x
          simpa using (h (f⁻¹ x)).symm
    · rintro (h|h)
      · obtain ⟨d,rfl⟩ := ks g h
        exact km d
      · obtain ⟨d,rfl⟩ := opp g h
        exact L.mul_mem tm (km d)
  refine ⟨mem, ?_⟩
  have sz : Fintype.card A = Fintype.card B := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv t
    intro x
    change c x = true ↔ ¬ c (t x) = true
    have h := tt x
    exact (by decide : ∀ a b : Bool, a ≠ b → (b = true ↔ ¬ a = true)) _ _ h
  have cmp : Fintype.card B = Fintype.card V - Fintype.card A := Fintype.card_subtype_compl P
  have sa : Fintype.card A = m := by omega
  have sb : Fintype.card B = m := sz.symm.trans sa
  let F : Bool × D → L := fun z => if z.1 then ⟨t * k z.2, L.mul_mem tm (km z.2)⟩
    else ⟨k z.2, km z.2⟩
  have diff : ∀ d e : D, t * k d ≠ k e := by
    intro d e h
    obtain ⟨x⟩ := ‹Nonempty V›
    have h' := tt (k d x)
    rw [← Equiv.Perm.mul_apply, h, kp, kp] at h'
    exact h' rfl
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨b,d⟩ ⟨b',e⟩ h
      have hv := congrArg Subtype.val h
      cases b <;> cases b' <;> simp only [F, Bool.false_eq_true, ↓reduceIte] at hv
      · rw [ki hv]
      · exact (diff e d hv.symm).elim
      · exact (diff d e hv).elim
      · rw [ki (mul_left_cancel hv)]
    · rintro ⟨g,hg⟩
      rcases (mem g).mp hg with h|h
      · obtain ⟨d,hd⟩ := ks _ h
        exact ⟨(false,d), Subtype.ext hd⟩
      · obtain ⟨d,hd⟩ := opp _ h
        exact ⟨(true,d), Subtype.ext hd⟩
  change Nat.card L = _
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card]
  simp only [D, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, sa, sb, sq]
