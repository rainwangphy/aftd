import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply

/-!
# slow_color_density_half_challenge_obstruction

Topic: combinatorial_games   Node: 5ea42845ac9c

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

On the four-cycle every induced ordinary score satisfies twice the score at most three times the order, yet the half-point challenge with one fixed target exceeds the bound. This rules out replacing degeneracy by hereditary ordinary score bounds.
-/

open Finset in
theorem slow_color_density_half_challenge_obstruction :
    ∃ G : SimpleGraph (Fin 4),
    (∀ T : Finset (Fin 4), 2 * sumColorCost.aux G T.card T le_rfl ≤ 3*T.card) ∧
    ¬ (∃ P : Finset (Fin 4) → ℕ, P univ ≤ 12 ∧
    (∀ T ⊆ univ, ∀ M ⊆ T, M.Nonempty →
      ∃ I : Finset (Fin 4), I ⊆ M ∧ I.Nonempty ∧ G.IsIndepSet (I : Set (Fin 4)) ∧
        2*M.card + P (T \ I) ≤ P T) ∧
    (∀ T ⊆ univ, ∀ M ⊆ T,
      ∃ I : Finset (Fin 4), I ⊆ M ∧ G.IsIndepSet (I : Set (Fin 4)) ∧
        (if Disjoint I ({0} : Finset (Fin 4)) then
          ∀ n : ℕ, ∀ h : (T \ I).card ≤ n,
            2*M.card + 2 * sumColorCost.aux G n (T \ I) h ≤ P T
         else 2*M.card + 1 + P (T \ I) ≤ P T))) := by
  let G : SimpleGraph (Fin 4) := {
    Adj := fun x y => x.val % 2 ≠ y.val % 2
    symm := ⟨fun _ _ h => Ne.symm h⟩
    loopless := ⟨fun _ => fun h => h rfl⟩ }
  let good (S : Finset (Fin 4)) := ∀ x ∈ S, ∀ y ∈ S, x.val % 2 = y.val % 2
  let _inst : DecidablePred good := fun S => by unfold good; infer_instance
  let R (S : Finset (Fin 4)) := if good S then S.card else S.card + S.card / 2
  have equiv (I : Finset (Fin 4)) : G.IsIndepSet (I : Set (Fin 4)) ↔ good I := by
    constructor
    · intro h x hx y hy
      by_cases eq : x = y
      · rw [eq]
      · exact not_not.mp (h hx hy eq)
    · exact fun h x hx y hy _ hn => hn (h x hx y hy)
  refine ⟨G,?_,?_⟩
  · have cert : ∀ S ∈ (univ : Finset (Fin 4)).powerset,
        ∀ M ∈ S.powerset, M.Nonempty →
          ∃ I ∈ M.powerset, I.Nonempty ∧ good I ∧ M.card + R (S \ I) ≤ R S := by
      decide +revert
    have bound (n : ℕ) (S : Finset (Fin 4)) (h : S.card ≤ n) :
        sumColorCost.aux G n S h ≤ R S := by
      induction n generalizing S with
      | zero => simp [sumColorCost.aux]
      | succ n ih =>
        by_cases e : S = ∅
        · subst S; simp [sumColorCost.aux]
        obtain ⟨M,hm,me,b⟩ := slow_color_aux_upper G S n h (nonempty_iff_ne_empty.mpr e)
        obtain ⟨I,hi,ie,ii,price⟩ := cert S (mem_powerset.mpr (subset_univ S)) M (mem_powerset.mpr hm) me
        have im := mem_powerset.mp hi
        have sm : (S \ I).card ≤ n := by
          have lt := card_lt_card (sdiff_ssubset (im.trans hm) ie)
          omega
        exact (b I im ie ((equiv I).mpr ii) sm).trans
          ((Nat.add_le_add_left (ih _ sm) _).trans price)
    intro S
    have b := bound _ S le_rfl
    dsimp only [R] at b
    split at b <;> omega
  · rintro ⟨P,hp,normal,ch⟩
    have low (S : Finset (Fin 4)) : 2 * S.card ≤ P S := by
      by_cases e : S = ∅
      · simp [e]
      obtain ⟨I,_,_,_,b⟩ := normal S (subset_univ _) S Subset.rfl (nonempty_iff_ne_empty.mpr e)
      omega
    have base (S : Finset (Fin 4)) : S.card ≤ sumColorCost.aux G S.card S le_rfl := by
      obtain ⟨_,_,_,_,_,_,b⟩ := slow_color_aux_reply G S S Subset.rfl S.card le_rfl
      omega
    have one (S : Finset (Fin 4)) (h : 0 ∈ S) : 3 ≤ P S := by
      obtain ⟨I,hi,_,b⟩ := ch S (subset_univ S) {0} (singleton_subset_iff.mpr h)
      rw [card_singleton] at b
      split at b
      next dis =>
        have z : 0 ∈ S \ I := mem_sdiff.mpr ⟨h,fun hx => disjoint_left.mp dis hx (mem_singleton_self _)⟩
        have pos := card_pos.mpr (show (S \ I).Nonempty from ⟨0,z⟩)
        have f := b _ le_rfl
        have g := base (S \ I)
        omega
      next => omega
    let M : Finset (Fin 4) := {1,2}
    have cases : ∀ I ∈ M.powerset, I.Nonempty → good I →
        (univ \ I).card = 3 ∧
        ((∀ J ∈ (univ \ I).powerset, good J → ((univ \ I) \ J).card ≥ 2 ∨ 0 ∈ ((univ \ I) \ J)) ∨
         (∀ J ∈ (univ \ I).powerset, good J → ((univ \ I) \ J).card ≥ 1 ∧
             (Disjoint J ({0} : Finset (Fin 4)) → ((univ \ I) \ J).card ≥ 2))) := by
      unfold M good
      decide
    obtain ⟨I,hi,ie,ii,b⟩ := normal univ Subset.rfl M (subset_univ M) (by unfold M; decide)
    obtain ⟨size,alt⟩ := cases I (mem_powerset.mpr hi) ie ((equiv I).mp ii)
    have mc : M.card = 2 := by unfold M; decide
    rcases alt with h|h
    · obtain ⟨J,hj,_,jj,c⟩ := normal (univ \ I) (subset_univ _) _ Subset.rfl (card_pos.mp (by omega))
      rcases h J (mem_powerset.mpr hj) ((equiv J).mp jj) with large|root
      · have := low ((univ \ I) \ J); omega
      · have := one _ root; omega
    · obtain ⟨J,hj,jj,c⟩ := ch (univ \ I) (subset_univ _) _ Subset.rfl
      obtain ⟨pos,large⟩ := h J (mem_powerset.mpr hj) ((equiv J).mp jj)
      split at c
      next dis =>
        have := large dis
        have a := c _ le_rfl
        have g := base ((univ \ I) \ J)
        omega
      next =>
        have := low ((univ \ I) \ J)
        omega
