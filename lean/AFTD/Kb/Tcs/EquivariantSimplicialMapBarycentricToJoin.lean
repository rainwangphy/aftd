import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialDimLe
import AFTD.Kb.Tcs.IsFreeZmodSimplicialComplex
import AFTD.Kb.Tcs.BarycentricSubdivision
import AFTD.Kb.Tcs.ZmodJoinComplex
import AFTD.Kb.Tcs.IsSimplicialMap

/-!
# equivariant_simplicial_map_barycentric_to_join

Topic: combinatorics   Node: 9cd72fa15bc9

Provenance: formalization of a published result. Source: arXiv:2612.13068 Proposition 3.7

Let p be a prime and n >= 0. If Y of type AbstractSimplicialComplex V is a free ZMod p-simplicial complex with dimension at most n, then there exists a vertex map ψ from {s : Finset V // s ∈ Y} to ZMod p × Fin (n + 1) which is a simplicial map from the barycentric subdivision of Y to the join complex zmod_join_complex p (n + 1), and is ZMod p-equivariant: for every g in ZMod p and every face w of Y, ψ of g +v w equals (g + (ψ w).1, (ψ w).2).
-/

/-- Proposition 3.7: For a prime p and a free ZMod p-simplicial complex Y with dim Y <= n, there exists an equivariant simplicial map from Bd(Y) to the (n+1)-fold join of ZMod p. -/
theorem equivariant_simplicial_map_barycentric_to_join (p : ℕ) [Fact p.Prime] (n : ℕ)
    {V : Type*} [AddAction (ZMod p) V] [DecidableEq V]
    (Y : AbstractSimplicialComplex V)
    (h_free : is_free_zmod_simplicial_complex p Y)
    (h_dim : simplicial_dim_le Y n) :
    ∃ ψ : {s : Finset V // s ∈ Y} → ZMod p × Fin (n + 1),
      is_simplicial_map (barycentric_subdivision Y) (zmod_join_complex p (n + 1)) ψ ∧
      ∀ (g : ZMod p) (w : {s : Finset V // s ∈ Y}),
        ψ ⟨w.1.image (g +ᵥ ·), h_free.1 g w.1 w.2⟩ = (g + (ψ w).1, (ψ w).2) := by
  classical
  have hne : ∀ s ∈ Y, s.Nonempty := fun s hs => (Y.isRelLowerSet_faces hs).1
  have img_zero : ∀ s : Finset V, s.image (fun x => (0 : ZMod p) +ᵥ x) = s := by
    intro s; simpa using Finset.image_id (s := s)
  have img_comp : ∀ (g h : ZMod p) (s : Finset V),
      (s.image (fun x => g +ᵥ x)).image (fun x => h +ᵥ x)
        = s.image (fun x => (h + g) +ᵥ x) := by
    intro g h s
    rw [Finset.image_image]
    congr 1
    funext x
    show h +ᵥ (g +ᵥ x) = (h + g) +ᵥ x
    rw [AddSemigroupAction.add_vadd]
  have img_inj : ∀ g : ZMod p, Function.Injective (fun x : V => g +ᵥ x) := by
    intro g
    have hleft : Function.LeftInverse (fun x : V => (-g) +ᵥ x) (fun x : V => g +ᵥ x) := by
      intro x
      show (-g) +ᵥ (g +ᵥ x) = x
      rw [← AddSemigroupAction.add_vadd, neg_add_cancel, AddAction.zero_vadd]
    exact hleft.injective
  have img_neg : ∀ (g : ZMod p) (s : Finset V),
      (s.image (fun x => g +ᵥ x)).image (fun x => (-g) +ᵥ x) = s := by
    intro g s; rw [img_comp, neg_add_cancel, img_zero]
  have img_card : ∀ (g : ZMod p) (s : Finset V),
      (s.image (fun x => g +ᵥ x)).card = s.card := by
    intro g s; exact Finset.card_image_of_injective s (img_inj g)
  let act : ZMod p → {s : Finset V // s ∈ Y} → {s : Finset V // s ∈ Y} :=
    fun g w => ⟨w.1.image (fun x => g +ᵥ x), h_free.1 g w.1 w.2⟩
  let r : {s : Finset V // s ∈ Y} → {s : Finset V // s ∈ Y} → Prop :=
    fun a b => ∃ g : ZMod p, b.1 = a.1.image (fun x => g +ᵥ x)
  have r_refl : ∀ a, r a a := by intro a; exact ⟨0, (img_zero a.1).symm⟩
  have r_symm : ∀ {a b}, r a b → r b a := by
    intro a b hab; obtain ⟨g, hg⟩ := hab
    refine ⟨-g, ?_⟩; rw [hg]; exact (img_neg g a.1).symm
  have r_trans : ∀ {a b c}, r a b → r b c → r a c := by
    intro a b c hab hbc; obtain ⟨g, hg⟩ := hab; obtain ⟨h, hh⟩ := hbc
    refine ⟨h + g, ?_⟩; rw [hh, hg, img_comp]
  let S : Setoid {s : Finset V // s ∈ Y} := Setoid.mk r ⟨r_refl, r_symm, r_trans⟩
  let rep : {s : Finset V // s ∈ Y} → {s : Finset V // s ∈ Y} :=
    fun w => Quotient.out (Quotient.mk S w)
  have hex : ∀ w : {s : Finset V // s ∈ Y},
      ∃ g : ZMod p, w.1 = (rep w).1.image (fun x => g +ᵥ x) := by
    intro w
    have h := Quotient.exact (Quotient.out_eq (Quotient.mk S w))
    change r (Quotient.out (Quotient.mk S w)) w at h
    change (∃ g : ZMod p, w.1 = (Quotient.out (Quotient.mk S w)).1.image (fun x => g +ᵥ x)) at h
    exact h
  let witness : {s : Finset V // s ∈ Y} → ZMod p := fun w => Classical.choose (hex w)
  have witness_spec : ∀ w : {s : Finset V // s ∈ Y},
      w.1 = (rep w).1.image (fun x => witness w +ᵥ x) :=
    fun w => Classical.choose_spec (hex w)
  have rep_act : ∀ (g : ZMod p) (w : {s : Finset V // s ∈ Y}), rep (act g w) = rep w := by
    intro g w
    have hq : Quotient.mk S w = Quotient.mk S (act g w) := by
      apply Quotient.sound (s := S)
      show r w (act g w)
      exact ⟨g, rfl⟩
    have h := congrArg Quotient.out hq
    simpa only [rep] using h.symm
  let color : {s : Finset V // s ∈ Y} → Fin (n + 1) := fun w =>
    ⟨(rep w).1.card - 1, by
      have h := h_dim (rep w).1 (rep w).2
      have h2 : (rep w).1.card - 1 ≤ n := by
        have := Nat.sub_le_sub_right h 1; simpa using this
      exact Nat.lt_succ_of_le h2⟩
  have color_act : ∀ (g : ZMod p) (w : {s : Finset V // s ∈ Y}), color (act g w) = color w := by
    intro g w
    apply Fin.ext
    show (rep (act g w)).1.card - 1 = (rep w).1.card - 1
    rw [rep_act g w]
  have uniq : ∀ (a : {s : Finset V // s ∈ Y}) (g h : ZMod p),
      a.1.image (fun x => g +ᵥ x) = a.1.image (fun x => h +ᵥ x) → g = h := by
    intro a g h H
    have hne_a : a.1.Nonempty := hne a.1 a.2
    have himg : a.1.image (fun x => (-h + g) +ᵥ x) = a.1 := by
      have e : (a.1.image (fun x => g +ᵥ x)).image (fun x => (-h) +ᵥ x)
             = (a.1.image (fun x => h +ᵥ x)).image (fun x => (-h) +ᵥ x) := by rw [H]
      rw [img_comp, img_comp, neg_add_cancel, img_zero] at e
      exact e
    have hzero : -h + g = 0 := by
      by_contra hne0
      exact (h_free.2 (-h + g) hne0 a.1 a.2 hne_a) himg
    have := congrArg (fun t => h + t) hzero
    simpa [← add_assoc] using this
  have witness_act : ∀ (g : ZMod p) (w : {s : Finset V // s ∈ Y}),
      witness (act g w) = g + witness w := by
    intro g w
    apply uniq (rep w)
    have h1 : (rep w).1.image (fun x => witness (act g w) +ᵥ x) = (act g w).1 := by
      rw [← rep_act g w]
      exact (witness_spec (act g w)).symm
    have h2 : (rep w).1.image (fun x => (g + witness w) +ᵥ x) = (act g w).1 := by
      rw [show (act g w).1 = w.1.image (fun x => g +ᵥ x) from rfl]
      rw [witness_spec w, img_comp]
    rw [h1, h2]
  have rep_card : ∀ w : {s : Finset V // s ∈ Y}, (rep w).1.card = w.1.card := by
    intro w
    obtain ⟨g, hg⟩ := hex w
    rw [hg, img_card]
  refine ⟨fun w => (witness w, color w), ?_, ?_⟩
  · intro T hT
    obtain ⟨hTne, hTchain⟩ := hT
    refine ⟨hTne.image _, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hcol : color a = color b := hxy
    have hcard : a.1.card = b.1.card := by
      have hv : (rep a).1.card - 1 = (rep b).1.card - 1 := by
        have := congrArg Fin.val hcol
        simpa only [color] using this
      rw [rep_card a, rep_card b] at hv
      have ha1 : 1 ≤ a.1.card := Finset.card_pos.mpr (hne a.1 a.2)
      have hb1 : 1 ≤ b.1.card := Finset.card_pos.mpr (hne b.1 b.2)
      omega
    have hab : a = b := by
      apply Subtype.ext
      rcases hTchain a ha b hb with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    rw [hab]
  · intro g w
    show (witness (act g w), color (act g w)) = (g + witness w, color w)
    rw [witness_act g w, color_act g w]
