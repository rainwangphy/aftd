import AFTD.Prelude

/-!
# balanced_chain_band_step

Topic: combinatorics   Node: 4992473000cf

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

Uniform finite selection of a gap between two cutoffs for a monotone bounded real statistic. A search produces, above each prescribed floor, a finite upper bound before seeing the data and then a choice in the interval depending on those data. Assume an admissibility test that becomes stronger when the upper bound increases. If one has a search after each allowed first cutoff, with arbitrarily large lower endpoints, one can search for both cutoffs together so the increase in the statistic is at most ε times the mass. The upper endpoint of the gap may depend monotonically on the result of the second search.
-/

def BalancedChainBandSearch {α : Type*} (ok : ℕ → α → Prop) (P : α → ℕ → Prop) : Prop :=
  ∀ t : ℕ, ∃ M ≥ t, ∀ d, ok M d → ∃ r ≥ t, r ≤ M ∧ P d r

theorem balanced_chain_band_leaf {α : Type*} (ok : ℕ → α → Prop) (P : α → ℕ → Prop)
    (leaf : ∀ t : ℕ, ∃ r ≥ t, ∀ d, ok r d → P d r) :
    BalancedChainBandSearch ok P := by
  intro t
  obtain ⟨r,h,hr⟩ := leaf t
  exact ⟨r,h,fun d hd => ⟨r,h,le_rfl,hr d hd⟩⟩

theorem balanced_chain_band_mono {α : Type*} {ok : ℕ → α → Prop}
    {P Q : α → ℕ → Prop} (h : BalancedChainBandSearch ok P)
    (weaken : ∀ d r, P d r → Q d r) : BalancedChainBandSearch ok Q := by
  intro t
  obtain ⟨M,lb,hM⟩ := h t
  refine ⟨M,lb,fun d hd => ?_⟩
  obtain ⟨r,lr,ur,p⟩ := hM d hd
  exact ⟨r,lr,ur,weaken d r p⟩

theorem balanced_chain_band_raise {α : Type*} {ok : ℕ → α → Prop}
    {P : α → ℕ → Prop} (a : ℕ)
    (child : BalancedChainBandSearch (fun M d => ok (max a M) d) P) :
    BalancedChainBandSearch ok P := by
  intro t
  obtain ⟨M,lb,hm⟩ := child (max a t)
  have am : a ≤ M := (le_max_left a t).trans lb
  have tm : t ≤ M := (le_max_right a t).trans lb
  refine ⟨M,tm,fun d hd => ?_⟩
  obtain ⟨r,lr,ur,p⟩ := hm d (by simpa only [max_eq_right am] using hd)
  exact ⟨r,(le_max_right a t).trans lr,ur,p⟩

theorem balanced_chain_band_step {α : Type*} (ok : ℕ → α → Prop)
    (down : ∀ M N d, M ≤ N → ok N d → ok M d)
    (allowed : ℕ → Prop) (lo hi : ℕ → ℕ) (mh : Monotone hi)
    (large : ∀ t : ℕ, ∃ a ≥ t, allowed a ∧ t ≤ lo a)
    (C ε : ℝ) (ep : 0 < ε) (mass : α → ℝ) (g : α → ℕ → ℝ)
    (bounds : ∀ M d, ok M d → 0 < mass d ∧ Monotone (g d) ∧
      0 ≤ g d 0 ∧ g d (hi M) ≤ C * mass d)
    (P : α → ℕ → ℕ → Prop)
    (child : ∀ a, allowed a → BalancedChainBandSearch ok (fun d r => P d a r)) :
    BalancedChainBandSearch ok (fun d r => ∃ a ≤ r, allowed a ∧
      g d (hi r) - g d (lo a) ≤ ε * mass d ∧ P d a r) := by
  intro t
  let good := fun d r => ∃ a ≤ r, allowed a ∧
    g d (hi r) - g d (lo a) ≤ ε * mass d ∧ P d a r
  have iterate (i : ℕ) : ∃ M ≥ t, ∀ d, ok M d →
      (∃ r ≥ t, r ≤ M ∧ good d r) ∨ (i : ℝ) * ε * mass d ≤ g d (hi M) := by
    induction i with
    | zero =>
      refine ⟨t,le_rfl,fun d hd => Or.inr ?_⟩
      obtain ⟨_,mg,nn,_⟩ := bounds t d hd
      simpa only [Nat.cast_zero,zero_mul] using nn.trans (mg (Nat.zero_le (hi t)))
    | succ i ih =>
      obtain ⟨M,mt,prev⟩ := ih
      obtain ⟨a,ha,adm,gap⟩ := large (max M (hi M))
      have ma : M ≤ a := (le_max_left _ _).trans ha
      obtain ⟨N,an,hn⟩ := child a adm a
      have mn := ma.trans an
      refine ⟨N,mt.trans mn,fun d hd => ?_⟩
      rcases prev d (down M N d mn hd) with ⟨r,rt,rm,gr⟩ | loss
      · exact Or.inl ⟨r,rt,rm.trans mn,gr⟩
      obtain ⟨r,ar,rn,pr⟩ := hn d hd
      by_cases h : g d (hi r) - g d (lo a) ≤ ε * mass d
      · exact Or.inl ⟨r,mt.trans (ma.trans ar),rn,a,ar,adm,h,pr⟩
      apply Or.inr
      have mg := (bounds N d hd).2.1
      have old := loss.trans (mg ((le_max_right M (hi M)).trans gap))
      have new := mg (mh rn)
      rw [Nat.cast_succ]
      linarith only [old,new,lt_of_not_ge h]
  obtain ⟨i,hi'⟩ := exists_nat_gt (C / ε)
  obtain ⟨M,mt,hm⟩ := iterate i
  refine ⟨M,mt,fun d hd => ?_⟩
  rcases hm d hd with success | loss
  · exact success
  obtain ⟨pos,_,_,cap⟩ := bounds M d hd
  have large' : C * mass d < (i : ℝ) * ε * mass d :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ ep).mp hi') pos
  exact False.elim (large'.not_ge (loss.trans cap))
