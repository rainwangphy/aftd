import AFTD.Prelude

/-!
# is_interval_colorable_top_two_one

Topic: graphs   Node: 744f05d9da78

Provenance: helper lemma. arXiv:2612.05310, Section 1

The complete graph on two vertices admits an interval 1-coloring.
-/

theorem is_interval_colorable_top_two_one_edgeSet_eq :
    (⊤ : SimpleGraph (Fin 2)).edgeSet = ({s(0,1)} : Set (Sym2 (Fin 2))) := by
  ext e
  induction e using Sym2.ind with
  | h a b => fin_cases a <;> fin_cases b <;> simp [Sym2.mk_isDiag_iff]

/-- Sanity check: the complete graph on two vertices has an interval 1-coloring. -/
theorem is_interval_colorable_top_two_one :
    ∃ c : (⊤ : SimpleGraph (Fin 2)).edgeSet → ℕ,
      (∀ ⦃e₁ e₂ : (⊤ : SimpleGraph (Fin 2)).edgeSet⦄, (⊤ : SimpleGraph (Fin 2)).lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂) ∧
      Set.range c = Set.Icc 1 1 ∧
      ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).Nonempty →
        ∃ a b : ℕ, { c ⟨s(v, u), h⟩ | (u : Fin 2) (h : (⊤ : SimpleGraph (Fin 2)).Adj v u) } = Set.Icc a b := by
  let c : (⊤ : SimpleGraph (Fin 2)).edgeSet → ℕ := fun _ => 1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro e₁ e₂ h
    have h1 : (e₁ : Sym2 (Fin 2)) = s(0,1) := by
      have := congrArg (fun S => (e₁ : Sym2 (Fin 2)) ∈ S)
        is_interval_colorable_top_two_one_edgeSet_eq
      simp only [Set.mem_singleton_iff] at this
      exact this.mp e₁.2
    have h2 : (e₂ : Sym2 (Fin 2)) = s(0,1) := by
      have := congrArg (fun S => (e₂ : Sym2 (Fin 2)) ∈ S)
        is_interval_colorable_top_two_one_edgeSet_eq
      simp only [Set.mem_singleton_iff] at this
      exact this.mp e₂.2
    exact (h.1 (Subtype.ext (h1.trans h2.symm))).elim
  · ext n
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨e, rfl⟩
      simp [c]
    · intro h
      have hn : n = 1 := by omega
      subst n
      exact ⟨⟨s(0,1), by simp⟩, by simp [c]⟩
  · intro v hv
    rcases hv with ⟨u0, hu0⟩
    refine ⟨1, 1, ?_⟩
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨u, h, rfl⟩
      simp [c]
    · intro hn
      have hn1 : n = 1 := by omega
      subst n
      exact ⟨u0, hu0, by simp [c]⟩
