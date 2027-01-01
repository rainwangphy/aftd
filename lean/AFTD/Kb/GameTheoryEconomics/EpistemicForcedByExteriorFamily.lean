import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# epistemic_forced_by_exterior_family

Topic: fair_division   Node: 617939eeb485

Provenance: helper lemma. OP-4721, IN-3774. Reduction for the prescribed recipient in the simultaneous question of arXiv:2612.44756 Section 5. Experiments 101028, 101030 and 101039 suggest supporting just one exceptional split by ordinary exterior splits. Maximize c over G. At any other maximizer the supplied split gives ordinary EFX, contrary to assumption.

Let a,b be real functions on bundles of finitely many goods and let c be monotone under inclusion with nonnegative empty-set value. Assume no partition of all goods gives the three agents ordinary EFX. Let G be a finite family of bundles containing Q, where Q,H,K partition all goods. For each other X in G assume a partition X,U,V with a accepting U and b accepting V and every single deletion from U or V contained in some member of G. Assume also every single deletion from H or K is contained in some member of G. Then c accepts Q in Q,H,K and strictly prefers Q to every other member of G. Accepting a bundle means valuing it at least as much as every one-good deletion from either other bundle.
-/

open EpistemicTriple

lemma epistemic_forced_by_exterior_family_chain {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (q : α)
    (h : ∀ x ∈ s, x ≠ q → ∃ y ∈ s, f x < f y) :
    ∀ x ∈ s, x ≠ q → f x < f q := by
  intro x hx hne
  by_contra! hge
  let bad := s.filter (fun z => z ≠ q ∧ f q ≤ f z)
  have hbad : x ∈ bad := by
    rw [Finset.mem_filter]
    exact ⟨hx, hne, hge⟩
  have hnonempty : bad.Nonempty := ⟨x, hbad⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image bad f hnonempty
  rw [Finset.mem_filter] at hm
  obtain ⟨hms, hmq, hmqle⟩ := hm
  obtain ⟨y, hy, hlt⟩ := h m hms hmq
  have hqy : f q < f y := hmqle.trans_lt hlt
  have hyne : y ≠ q := by
    rintro rfl
    exact lt_irrefl _ hqy
  have hybad : y ∈ bad := by
    rw [Finset.mem_filter]
    exact ⟨hy, hyne, hqy.le⟩
  have hle := hmax y hybad
  linarith

theorem epistemic_forced_by_exterior_family {m : ℕ} (a b c : Row m)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c)
    (G : Finset (Bag m)) (Q H K : Bag m) (q : Q ∈ G) (s : Split Q H K)
    (support : ∀ X ∈ G, X ≠ Q → ∃ U V, Split X U V ∧ Seat a U V X ∧ Seat b V U X ∧
      (∀ g ∈ U, ∃ Y ∈ G, U.erase g ⊆ Y) ∧ (∀ g ∈ V, ∃ Y ∈ G, V.erase g ⊆ Y))
    (u : ∀ g ∈ H, ∃ Y ∈ G, H.erase g ⊆ Y)
    (v : ∀ g ∈ K, ∃ Y ∈ G, K.erase g ⊆ Y) :
    Seat c Q H K ∧ ∀ X ∈ G, X ≠ Q → c X < c Q := by
  have _ := q
  have _ := s
  have hstep : ∀ X ∈ G, X ≠ Q → ∃ Y ∈ G, c X < c Y := by
    intro X hX hne
    obtain ⟨U, V, sUV, aUV, bVU, uU, vV⟩ := support X hX hne
    have hnot_seat : ¬ (Safe c X U ∧ Safe c X V) := by
      intro ⟨hU, hV⟩
      exact no ⟨U, V, X, sUV.swap.last, aUV, bVU, ⟨hU, hV⟩⟩
    by_cases hU : Safe c X U
    · have : ∃ g ∈ V, c X < c (V.erase g) := by
        by_contra! h
        exact hnot_seat ⟨hU, h⟩
      obtain ⟨g, hg, hgt⟩ := this
      obtain ⟨Y, hYG, hsub⟩ := vV g hg
      exact ⟨Y, hYG, hgt.trans_le (hc.2 _ _ hsub)⟩
    · have : ∃ g ∈ U, c X < c (U.erase g) := by
        by_contra! h
        exact hU h
      obtain ⟨g, hg, hgt⟩ := this
      obtain ⟨Y, hYG, hsub⟩ := uU g hg
      exact ⟨Y, hYG, hgt.trans_le (hc.2 _ _ hsub)⟩
  have hlt : ∀ X ∈ G, X ≠ Q → c X < c Q :=
    epistemic_forced_by_exterior_family_chain G c Q hstep
  have hle : ∀ Y ∈ G, c Y ≤ c Q := by
    intro Y hY
    by_cases h : Y = Q
    · rw [h]
    · exact (hlt Y hY h).le
  have safeH : Safe c Q H := by
    intro g hg
    obtain ⟨Y, hY, hsub⟩ := u g hg
    exact (hc.2 _ _ hsub).trans (hle Y hY)
  have safeK : Safe c Q K := by
    intro g hg
    obtain ⟨Y, hY, hsub⟩ := v g hg
    exact (hc.2 _ _ hsub).trans (hle Y hY)
  exact ⟨⟨safeH, safeK⟩, hlt⟩
