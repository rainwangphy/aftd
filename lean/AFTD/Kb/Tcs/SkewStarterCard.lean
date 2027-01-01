import AFTD.Prelude
import AFTD.Kb.Tcs.IsSkewStarter

/-!
# skew_starter_card

Topic: combinatorics   Node: 39895ae74045

Provenance: helper lemma. scout/2612-48446-existence-of-skew-starters-in-cyclic-groups.md:1759

If S is a skew starter in ZMod v, then 2 * |S| + 1 = v.
-/

lemma skew_starter_card_v_ne_zero (v : ℕ) (S : Finset (Sym2 (ZMod v))) (hS : is_skew_starter v S) :
    v ≠ 0 := by
  rintro rfl
  have h_cov : ∀ x : ZMod 0, x ∈ insert (0 : ZMod 0) (S.biUnion Sym2.toFinset) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [Finset.mem_insert]
      right
      obtain ⟨p, hp, -⟩ := hS.2.2.1 x hx
      exact Finset.mem_biUnion.mpr ⟨p, hp.1, Sym2.mem_toFinset.mpr hp.2⟩
  have h_fin : (Set.univ : Set (ZMod 0)).Finite :=
    (insert (0 : ZMod 0) (S.biUnion Sym2.toFinset)).finite_toSet.subset (fun x _ => h_cov x)
  have : Finite (ZMod 0) := Set.finite_univ_iff.mp h_fin
  exact not_finite (ZMod 0)

lemma skew_starter_card_biUnion_card (v : ℕ) (S : Finset (Sym2 (ZMod v))) (hS : is_skew_starter v S)
    (h_disj : (↑S : Set (Sym2 (ZMod v))).PairwiseDisjoint Sym2.toFinset) :
    (S.biUnion Sym2.toFinset).card = 2 * S.card := by
  rw [Finset.card_biUnion h_disj]
  have h_card : ∀ p ∈ S, (p.toFinset).card = 2 := fun p hp => Sym2.card_toFinset_of_not_isDiag p (hS.1 p hp)
  rw [Finset.sum_congr rfl h_card, Finset.sum_const, smul_eq_mul, mul_comm]

lemma skew_starter_card_biUnion_eq_erase_zero (v : ℕ) [NeZero v] (S : Finset (Sym2 (ZMod v)))
    (hS : is_skew_starter v S) :
    S.biUnion Sym2.toFinset = Finset.univ.erase (0 : ZMod v) := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]
  constructor
  · rintro ⟨p, hp, hx⟩
    rw [Sym2.mem_toFinset] at hx
    intro h0
    subst h0
    exact hS.2.1 p hp hx
  · intro hx
    obtain ⟨p, hp, -⟩ := hS.2.2.1 x hx
    exact ⟨p, hp.1, Sym2.mem_toFinset.mpr hp.2⟩

/-- A skew starter in ZMod v contains (v - 1)/2 pairs, so 2 * |S| + 1 = v. -/
theorem skew_starter_card (v : ℕ) (S : Finset (Sym2 (ZMod v))) (hS : is_skew_starter v S) :
    2 * S.card + 1 = v := by
  have hv : v ≠ 0 := skew_starter_card_v_ne_zero v S hS
  have : NeZero v := ⟨hv⟩
  have h_disj : (↑S : Set (Sym2 (ZMod v))).PairwiseDisjoint Sym2.toFinset := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    rw [Sym2.mem_toFinset] at hx hy
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      exact hS.2.1 p hp hx
    have h_uniq := (hS.2.2.1 x hx0).unique ⟨hp, hx⟩ ⟨hq, hy⟩
    exact hpq h_uniq
  have h_card := skew_starter_card_biUnion_card v S hS h_disj
  have h_eq := skew_starter_card_biUnion_eq_erase_zero v S hS
  have h_card2 : (S.biUnion Sym2.toFinset).card = v - 1 := by
    rw [h_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  omega
