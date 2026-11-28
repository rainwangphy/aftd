import AFTD.Prelude

/-!
# matroid_threshold_pool_pruning

Topic: algorithms   Node: 11960906c083

Provenance: helper lemma. Two-batch deterministic independence queries for OP-1998, building on the valid single-basis removal in Section 3 of https://arxiv.org/abs/2611.23624.

For m pools on n points and natural thresholds T,d, there is a remaining set V such that d times the number of removed points is at most mT. Each point of V lies in at most d pools whose intersection with V has size at most T.
-/

theorem matroid_threshold_pool_pruning {n m : ℕ} (P : Fin m → Finset (Fin n)) (T d : ℕ) :
    ∃ V : Finset (Fin n), d * (n - V.card) ≤ m*T ∧ ∀ x ∈ V,
      (Finset.univ.filter (fun i => x ∈ P i ∩ V ∧ (P i ∩ V).card ≤ T)).card ≤ d := by
  classical
  let mass (V : Finset (Fin n)) := ∑ i, min T (P i ∩ V).card
  let cost (V : Finset (Fin n)) := d * (n - V.card) + mass V
  obtain ⟨V, _, hmin⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have huv : mass Finset.univ ≤ m*T := by
    calc
      _ ≤ ∑ _ : Fin m, T := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  have hc := hmin Finset.univ (Finset.mem_univ _)
  have hV : d * (n - V.card) + mass V ≤ m*T := by
    simpa [cost] using hc.trans (show cost Finset.univ ≤ m*T by simpa [cost] using huv)
  refine ⟨V, by omega, fun x hx => ?_⟩
  let active (i : Fin m) := x ∈ P i ∩ V ∧ (P i ∩ V).card ≤ T
  have drop (i : Fin m) :
      min T (P i ∩ V.erase x).card + (if active i then 1 else 0) = min T (P i ∩ V).card := by
    have he : P i ∩ V.erase x = (P i ∩ V).erase x := by ext z; simp; tauto
    rw [he]
    by_cases h : x ∈ P i ∩ V
    · have hc' := Finset.card_erase_add_one h
      by_cases hT : (P i ∩ V).card ≤ T
      · simp only [active, h, hT, and_self, if_true]
        omega
      · simp only [active, h, hT, and_false, if_false, add_zero]
        omega
    · have ha : ¬ active i := fun hp => h hp.1
      rw [if_neg ha, Finset.erase_eq_of_notMem h, Nat.add_zero]
  have hmass : mass (V.erase x) + (Finset.univ.filter active).card = mass V := by
    simpa only [mass, Finset.sum_add_distrib, Finset.sum_boole active, Nat.cast_id] using
      Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => drop i)
  have hc' := hmin (V.erase x) (Finset.mem_univ _)
  have hvn : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hcV := Finset.card_erase_add_one hx
  have hdiff : n - (V.erase x).card = (n - V.card) + 1 := by omega
  change d*(n-V.card) + mass V ≤ d*(n-(V.erase x).card) + mass (V.erase x) at hc'
  rw [hdiff, Nat.mul_add, Nat.mul_one] at hc'
  change (Finset.univ.filter active).card ≤ d
  omega
