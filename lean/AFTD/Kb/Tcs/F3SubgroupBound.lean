import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_subgroup_bound

Topic: combinatorics   Node: 274b4d572b48

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

If 3^d ≥ 27, a set S has 3^d+1 points and every translation by an element of a subgroup H sends at most six points of S outside S, then H has at most 3^d elements.
-/

theorem f3_subgroup_bound {n d : ℕ} (S : Finset (Fin n → ZMod 3))
    (H : AddSubgroup (Fin n → ZMod 3)) (hlarge : 27 ≤ 3^d)
    (hs : S.card = 3^d + 1)
    (hH : ∀ z ∈ H, (S.filter (fun u => u+z ∉ S)).card ≤ 6) :
    Nat.card H ≤ 3^d := by
  classical
  let K := (H : Set (Fin n → ZMod 3)).toFinset
  let diff := fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) => p.2 - p.1
  have hcard : K.card = Nat.card H := (Nat.card_eq_card_toFinset (H : Set (Fin n → ZMod 3))).symm
  have hb : K.card * (S.card - 6) ≤ S.card * S.card := by
    calc
      _ = ∑ _z ∈ K, (S.card - 6) := by simp
      _ ≤ ∑ z ∈ K, ((S ×ˢ S).filter (fun p => diff p = z)).card := by
        apply Finset.sum_le_sum
        intro z hz
        have he := Finset.card_filter_add_card_filter_not (s := S) (fun u => u+z ∈ S)
        have hl := hH z (Set.mem_toFinset.mp hz)
        have hm : S.card - 6 ≤ (S.filter (fun u => u+z ∈ S)).card := by omega
        refine hm.trans (Finset.card_le_card_of_injOn (fun u => (u,u+z)) ?_ ?_)
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_filter.mp hu),
            add_sub_cancel_left u z⟩
        · intro u _ v _ e
          exact congrArg Prod.fst e
      _ ≤ S.card * S.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter, ← Finset.card_product]
        exact Finset.card_filter_le _ _
  have hdvd : Nat.card H ∣ 3^n := by
    have hh := H.card_addSubgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Fin n → ZMod 3), Fintype.card_fun,
      Fintype.card_fin, ZMod.card] at hh
  obtain ⟨j,-,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
  by_contra! h
  have hdj : d+1 ≤ j := Nat.lt_of_not_ge fun e => h.not_ge
    (hj.le.trans (Nat.pow_le_pow_right (by decide) e))
  have hh : 3^d * 3 ≤ K.card := by
    rw [hcard, hj, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hdj
  have he : S.card - 6 + 6 = S.card := by omega
  have ht := (Nat.mul_le_mul_right (S.card-6) hh).trans hb
  nlinarith [congrArg (fun a => 3^d * a) he, Nat.mul_le_mul_left (3^d) hlarge]
