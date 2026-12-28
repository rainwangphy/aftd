import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve

/-!
# balanced_signal_avoidance

Topic: fair_division   Node: 76aa1f2d2fdb

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the restriction to transversals of item groups as a way to omit some value levels. See experiment 86917. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

Let S and E be families of subsets of m items. If every member of S has size k and the product of the two family sizes is less than the number of k-subsets, some permutation takes every member of S outside E.
-/

open Finset
set_option maxHeartbeats 800000

theorem balanced_signal_avoidance {m k : ℕ} (S E : Finset (Finset (Fin m)))
    (size : ∀ X ∈ S, X.card = k) (bound : S.card * E.card < m.choose k) :
    ∃ π : Equiv.Perm (Fin m), ∀ X ∈ S, X.image π ∉ E := by
  classical
  let P := (univ : Finset (Equiv.Perm (Fin m)))
  let W := powersetCard k (univ : Finset (Fin m))
  let bad (X : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
    P.filter fun π : Equiv.Perm (Fin m) => X.image π ∈ E
  -- Precomposing with a permutation taking Y to X identifies the two bad sets.
  have uniform (X Y : Finset (Fin m)) (eq : X.card = Y.card) :
      (bad X).card = (bad Y).card := by
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq Y X eq.symm
    have im : Y.image e = X := by
      simpa only [map_eq_image,Equiv.coe_toEmbedding] using he
    have iff_bad (π : Equiv.Perm (Fin m)) : e.trans π ∈ bad Y ↔ π ∈ bad X := by
      have take : Y.image (e.trans π) = X.image π := by
        change Y.image (π ∘ e) = X.image π
        rw [← image_image,im]
      simp only [bad,P,mem_filter,mem_univ,true_and,take]
    apply card_bij (fun (π : Equiv.Perm (Fin m)) _ => e.trans π)
    · exact fun π h => (iff_bad π).mpr h
    · intro π _ ρ _ h
      apply Equiv.ext
      intro x
      have hx := congrArg (fun u : Equiv.Perm (Fin m) => u (e.symm x)) h
      simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hx
    · intro ρ hρ
      have idρ : e.trans (e.symm.trans ρ) = ρ := by ext x; simp
      refine ⟨e.symm.trans ρ,?_,idρ⟩
      apply (iff_bad _).mp
      rw [idρ]
      exact hρ
  -- At a fixed permutation at most |E| distinct k-sets are sent into E.
  have total : (∑ X ∈ W, (bad X).card) ≤ P.card * E.card := by
    calc
      _ = ∑ X ∈ W, ∑ π ∈ P, if X.image π ∈ E then (1 : ℕ) else 0 := by
        simp only [bad,Finset.card_filter]
      _ = ∑ π ∈ P, ∑ X ∈ W, if X.image π ∈ E then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _π ∈ P, E.card := by
        refine sum_le_sum fun π _ => ?_
        let V := W.filter fun X => X.image π ∈ E
        have sub : V.image (Finset.image π) ⊆ E := by
          intro Y hy
          obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
          exact (mem_filter.mp hx).2
        have le := card_le_card sub
        rw [card_image_of_injective _ (Finset.image_injective π.injective)] at le
        simpa only [V,Finset.card_filter] using le
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  have each (X : Finset (Fin m)) (hx : X ∈ S) :
      m.choose k * (bad X).card ≤ P.card * E.card := by
    calc
      _ = ∑ _Y ∈ W, (bad X).card := by
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id,W,card_powersetCard,card_univ,
          Fintype.card_fin]
      _ = ∑ Y ∈ W, (bad Y).card := by
        apply sum_congr rfl
        intro Y hy
        exact uniform X Y ((size X hx).trans (mem_powersetCard.mp hy).2.symm)
      _ ≤ _ := total
  by_contra never
  have cover : P ⊆ S.biUnion bad := by
    intro π hπ
    by_contra miss
    apply never
    refine ⟨π,fun X hx hit => ?_⟩
    exact miss (mem_biUnion.mpr ⟨X,hx,mem_filter.mpr ⟨hπ,hit⟩⟩)
  have pos : 0 < P.card := card_pos.mpr ⟨Equiv.refl _,mem_univ _⟩
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bound pos))
  calc
    m.choose k * P.card ≤ m.choose k * ∑ X ∈ S, (bad X).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ X ∈ S, m.choose k * (bad X).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _X ∈ S, P.card * E.card := sum_le_sum each
    _ = S.card * E.card * P.card := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring
