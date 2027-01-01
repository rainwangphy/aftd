import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePeriodShiftSum

/-!
# finite_coprime_period_union

Topic: graphs   Node: 5faa53e081ff

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Suppose two predicates have coprime positive periods m,k and D is a positive common multiple. If their counts in [0,D) are a,b and the count of their union is c, then Dc+ab=Da+Db.
-/

theorem finite_coprime_period_union {m k D : ℕ} (_hm : 0 < m) (_hk : 0 < k)
    (cop : m.Coprime k) (_hD : 0 < D) (md : m ∣ D) (kd : k ∣ D)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ i j : ℕ, i ≡ j [MOD m] → (P i ↔ P j))
    (hq : ∀ i j : ℕ, i ≡ j [MOD k] → (Q i ↔ Q j)) :
    ((Finset.range D).filter (fun i => P i ∨ Q i)).card * D +
      ((Finset.range D).filter P).card * ((Finset.range D).filter Q).card =
      ((Finset.range D).filter P).card * D + ((Finset.range D).filter Q).card * D := by
  have both (i j : ℕ) (h : i ≡ j [MOD D]) :
      (P i ∧ Q i) ↔ (P j ∧ Q j) :=
    and_congr (hp i j (h.of_dvd md)) (hq i j (h.of_dvd kd))
  have row (t : ℕ) : (∑ i ∈ Finset.range D, if P i ∧ Q (t+i) then 1 else 0) =
      ((Finset.range D).filter (fun i => P i ∧ Q i)).card := by
    obtain ⟨r,hr,ht⟩ := Nat.chineseRemainder cop 0 t
    refine Eq.trans ?_ (finite_period_shift_sum (fun i => P i ∧ Q i) both r)
    apply Finset.sum_congr rfl
    intro i _
    have hpi := hp (r+i) i (Nat.add_modEq_right_iff.mpr (Nat.modEq_zero_iff_dvd.mp hr))
    have hqi := hq (r+i) (t+i) (ht.add_right i)
    simp only [hpi,hqi]
  have col (i : ℕ) : (∑ t ∈ Finset.range D, if P i ∧ Q (t+i) then 1 else 0) =
      if P i then ((Finset.range D).filter Q).card else 0 := by
    by_cases h : P i
    · simp only [h,true_and,if_true]
      have qD (a b : ℕ) (e : a ≡ b [MOD D]) := hq a b (e.of_dvd kd)
      refine Eq.trans ?_ (finite_period_shift_sum Q qD i)
      apply Finset.sum_congr rfl
      intro t _
      rw [add_comm t i]
    simp [h]
  have key : ((Finset.range D).filter (fun i => P i ∧ Q i)).card * D =
      ((Finset.range D).filter P).card * ((Finset.range D).filter Q).card := by
    calc
      _ = ∑ _t ∈ Finset.range D, ((Finset.range D).filter (fun i => P i ∧ Q i)).card := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_comm]
      _ = ∑ t ∈ Finset.range D, ∑ i ∈ Finset.range D,
          (if P i ∧ Q (t+i) then 1 else 0) :=
        Finset.sum_congr rfl (fun t _ => (row t).symm)
      _ = ∑ i ∈ Finset.range D, if P i then ((Finset.range D).filter Q).card else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => col i)
      _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [Finset.filter_and] at key
  rw [Finset.filter_or,← key,← add_mul,Finset.card_union_add_card_inter,add_mul]
