import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeWayTrials
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_three_incidence

Topic: fair_division   Node: 0be5187294c6

Provenance: original. Related work: Orthogonal arrays and switching towards OP-4106, arXiv:2612.31277 §4, in the self-dual block formulation. Compare arXiv:2506.20317 Theorem 11 for graphical valuations, in which a good has at most two interested agents.

Let the agents correspond to elements of any finite field K of cardinality n not divisible by three. Each has n nonempty candidate bundles each worth at least their n-way maximin share. Suppose every good occurs in at most three candidate bundles in total. Then a complete allocation gives every agent at least half their share for normalized monotone subadditive valuations.
-/

theorem subadditive_half_mms_three_incidence (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hn : ¬ 3 ∣ Fintype.card K) (m : ℕ)
    (v : Fin (Fintype.card K) → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : K × K → Finset (Fin m))
    (hc : ∀ i j, (C (i,j)).Nonempty ∧ maximin_share (v (Fintype.equivFin K i))
      (Fintype.card K) ≤ v (Fintype.equivFin K i) (C (i,j)))
    (sparse : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ 3) :
    ∃ σ : Fin m → Fin (Fintype.card K), ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) (Fintype.card K) ≤ v i (bundle_of σ i) := by
  classical
  let e := Fintype.equivFin K
  let E := fun (x l : K × K) => x.1 + l.1 * x.2 = l.2
  have uniq : ∀ ⦃x y a b⦄, x ≠ y → E x a → E y a → E x b → E y b → a = b := by
    rintro ⟨x,y⟩ ⟨u,w⟩ ⟨a,b⟩ ⟨c,d⟩ ne ha hb hsc hd
    simp only [E] at ha hb hsc hd
    have h : (a - c) * (y - w) = 0 := by
      linear_combination ha - hb - hsc + hd
    rcases mul_eq_zero.mp h with r|r
    · have ac := sub_eq_zero.mp r
      subst c
      exact Prod.ext rfl (ha.symm.trans hsc)
    · have yw := sub_eq_zero.mp r
      subst w
      exact (ne (Prod.ext (add_right_cancel (ha.trans hb.symm)) rfl)).elim
  have h3 : ¬ 3 ∣ Fintype.card (K × K) := by
    rw [Fintype.card_prod]
    intro h
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp h).elim hn hn
  have winner : ∀ l : K × K, ∃ W, mms_self_dual (C l) W ∧
      ∀ S, W S → (1/2 : ℝ) * v (e l.1) (C l) ≤ v (e l.1) S :=
    fun l => mms_class_winner_exists (hv _).2.1 (hv _).2.2 (hc l.1 l.2).1
  choose W hw val using winner
  obtain ⟨x,X,hX,win⟩ := mms_three_way_trials E uniq rfl h3 C W hw sparse
  let a := fun i : K => (i,x.1+i*x.2)
  let σ := fun z => if h : ∃ i, z ∈ X (a i) then e h.choose else e 0
  refine ⟨σ,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  have sub : X (a i) ⊆ bundle_of σ (e i) := by
    intro z hz
    have ex : ∃ t, z ∈ X (a t) := ⟨i,hz⟩
    have hi : a ex.choose = a i := by
      by_contra n
      exact Finset.disjoint_left.mp (hX n) ex.choose_spec hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    dsimp [σ]
    rw [dif_pos ex]
    exact congrArg e (congrArg Prod.fst hi)
  exact (mul_le_mul_of_nonneg_left (hc i (a i).2).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
    ((val (a i) _ (win (a i) rfl).2).trans ((hv (e i)).2.1.2 _ _ sub))
