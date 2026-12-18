import AFTD.Prelude
import AFTD.Kb.Tcs.SequentialCalibrationError
import AFTD.Kb.Tcs.SequentialCalibrationPlay
import AFTD.Kb.Tcs.SequentialCalibrationMean
import AFTD.Kb.Tcs.SequentialCalibrationSignedScore

/-!
# sequential_calibration_private_bits_lower_bound

Topic: online_algorithms   Node: 9482f318b938

Provenance: helper lemma. Supporting lemma for OP-3720, sequential calibration model of arXiv:2612.20611 Sections 2 and 6 using rational reports and private bits.

For any forecasting function F, horizon T and number k of private bits, a single deterministic adaptive adversary forces unnormalized calibration error at least T/2 minus k on every length-k tape, and therefore also in expectation. No time bound is imposed on either player.
-/

namespace CalibrationCoins
open Finset
variable (F : ℕ → List Bool → List Bool → ℚ) (T k : ℕ)

private def pool : List (ℚ × Bool) → Finset (Fin k → Bool)
  | [] => univ
  | z :: H => (pool H).filter (fun r => F T (List.ofFn r) (H.map Prod.snd) = z.1)

private def low (H : List (ℚ × Bool)) (r : Fin k → Bool) : Prop :=
  F T (List.ofFn r) (H.map Prod.snd) ≤ 1 / 2

private noncomputable def adversary (H : List (ℚ × Bool)) : Bool := by
  classical
  let P := pool F T k H
  exact decide (P.card ≤ 2 * (P.filter (low F T k H)).card)

private noncomputable def score (z : ℚ × Bool) : ℝ :=
  (if z.1 ≤ 1 / 2 then (1:ℝ) else -1) * ((if z.2 then (1:ℝ) else 0) - (z.1:ℝ))

private theorem one (H : List (ℚ × Bool)) (q : ℚ) :
    let n := (pool F T k H).card
    let z := (q,adversary F T k H)
    let n' := (pool F T k (z :: H)).card
    (1/2 ≤ score z ∧ n' ≤ n) ∨ (-1/2 ≤ score z ∧ 2 * n' ≤ n) := by
  classical
  let P := pool F T k H
  let L := low F T k H
  let B := P.filter (fun r => F T (List.ofFn r) (H.map Prod.snd) = q)
  change (1/2 ≤ score (q,adversary F T k H) ∧ B.card ≤ P.card) ∨
    (-1/2 ≤ score (q,adversary F T k H) ∧ 2 * B.card ≤ P.card)
  have bp : B.card ≤ P.card := card_filter_le _ _
  have tot := card_filter_add_card_filter_not (s:=P) L
  have adv : adversary F T k H = true ↔ P.card ≤ 2 * (P.filter L).card := by
    simp [adversary,P,L]
  by_cases ql : q ≤ 1/2
  · have sub : B ⊆ P.filter L := by
      intro r hr
      obtain ⟨rp,er⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨rp,show F T (List.ofFn r) _ ≤ 1/2 from er.le.trans ql⟩
    have h := card_le_card sub
    have qr : (q:ℝ) ≤ 1/2 := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr ql
    by_cases a : adversary F T k H = true
    · exact Or.inl ⟨by simp only [score,if_pos ql,if_pos a]; linarith,bp⟩
    · have := mt adv.mpr a
      exact Or.inr ⟨by simp only [score,if_pos ql,if_neg a]; linarith,by omega⟩
  · have sub : B ⊆ P.filter (fun r => ¬ L r) := by
      intro r hr
      obtain ⟨rp,er⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨rp,fun hl => ql (er.ge.trans hl)⟩
    have h := card_le_card sub
    have qr : (1:ℝ)/2 < (q:ℝ) := by
      simpa using (Rat.cast_lt (K:=ℝ)).mpr (lt_of_not_ge ql)
    by_cases a : adversary F T k H = true
    · have := adv.mp a
      exact Or.inr ⟨by simp only [score,if_neg ql,if_pos a]; linarith,by omega⟩
    · exact Or.inl ⟨by simp only [score,if_neg ql,if_neg a]; linarith,bp⟩

private theorem guarantee (r : Fin k → Bool) :
    (T:ℝ)/2 - k ≤ sequential_calibration_error
      (sequential_calibration_play F T (List.ofFn r) (adversary F T k) T) := by
  let A := adversary F T k
  let H := sequential_calibration_play F T (List.ofFn r) A
  have aux (t : ℕ) : r ∈ pool F T k (H t) ∧ ∃ n : ℕ,
      2^n * (pool F T k (H t)).card ≤ 2^k ∧
      (t:ℝ)/2 - n ≤ ((H t).map score).sum := by
    induction t with
    | zero =>
      change r ∈ pool F T k [] ∧ _
      refine ⟨by simp [pool],0,?_,?_⟩
      · change 2^0 * (pool F T k []).card ≤ 2^k
        simp [pool]
      · change (↑(0 : ℕ):ℝ)/2 - ↑(0 : ℕ) ≤ ([].map score).sum
        simp
    | succ t ih =>
      obtain ⟨hr,n,cn,sn⟩ := ih
      let q := F T (List.ofFn r) ((H t).map Prod.snd)
      let z := (q,A (H t))
      have step : H (t+1) = z :: H t := rfl
      rw [step]
      refine ⟨mem_filter.mpr ⟨hr,rfl⟩,?_⟩
      rcases one F T k (H t) q with ⟨hs,hc⟩ | ⟨hs,hc⟩
      · refine ⟨n,(Nat.mul_le_mul_left _ hc).trans cn,?_⟩
        change 1/2 ≤ score z at hs
        rw [List.map_cons,List.sum_cons,Nat.cast_succ]
        linarith
      · refine ⟨n+1,?_,?_⟩
        · rw [pow_succ,mul_assoc]
          exact (Nat.mul_le_mul_left _ hc).trans cn
        · change -1/2 ≤ score z at hs
          rw [List.map_cons,List.sum_cons,Nat.cast_succ,Nat.cast_succ]
          linarith
  obtain ⟨hr,n,cn,sn⟩ := aux T
  have nk : n ≤ k := by
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    exact (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨r,hr⟩)).trans cn
  have s : ((H T).map score).sum ≤ sequential_calibration_error (H T) :=
    sequential_calibration_signed_score _ (fun q => if q ≤ 1/2 then 1 else -1)
      (by intro q; split <;> norm_num)
  exact le_trans (by exact sub_le_sub_left (Nat.cast_le.mpr nk) _) (sn.trans s)

end CalibrationCoins

theorem sequential_calibration_private_bits_lower_bound
    (F : ℕ → List Bool → List Bool → ℚ) (T k : ℕ) :
    ∃ A : List (ℚ × Bool) → Bool,
      (∀ r : Fin k → Bool, (T:ℝ)/2 - k ≤ sequential_calibration_error
        (sequential_calibration_play F T (List.ofFn r) A T)) ∧
      (T:ℝ)/2 - k ≤ sequential_calibration_mean F T k A := by
  refine ⟨CalibrationCoins.adversary F T k, CalibrationCoins.guarantee F T k, ?_⟩
  unfold sequential_calibration_mean
  apply (le_div_iff₀ (by positivity)).mpr
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Bool)))
    (fun r _ => CalibrationCoins.guarantee F T k r)
  rw [mul_comm]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simpa using h
