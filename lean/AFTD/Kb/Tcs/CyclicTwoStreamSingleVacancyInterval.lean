import AFTD.Prelude

/-!
# cyclic_two_stream_single_vacancy_interval

Topic: graphs   Node: dd4ab5aa5993

Provenance: helper lemma. Structural step for the bounded-capacity odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

For capacity-two antipodal flow data with one source vacancy and one shifted target vacancy, a clockwise count of two anywhere forces a full clockwise layer. Its second copy occupies exactly the arc after the initial vacancy up to the shifted target vacancy. The opposite layer occupies the complementary open arc.
-/

open SimpleGraph Finset Fin.CommRing

theorem cyclic_two_stream_single_vacancy_interval {n : ℕ} [NeZero n] (P Q : Fin n→ℕ) (h g : Fin n)
    (row : ∀ v,P v+Q v+(if v=h then 1 else 0)=2)
    (col : ∀ v,P (v+1)+Q v+(if v=g then 1 else 0)=2)
    (large : ∃ v,2 ≤ P v) :
    0 < (g-h).val ∧ ∀ v,
      P v=1+(if 0 < (v-h).val ∧ (v-h).val ≤ (g-h).val then 1 else 0) ∧
      Q v=(if (g-h).val < (v-h).val then 1 else 0) := by
  classical
  let D := (g-h).val
  let V (t : ℕ) := h+(t:Fin n)
  have rel (t : ℕ) (ht : t < n) : (V t-h).val=t := by simp [V,Fin.val_natCast,Nat.mod_eq_of_lt ht]
  have atH (t : ℕ) (ht : t < n) : V t=h ↔ t=0 := by
    constructor
    · intro e
      simpa [e] using (rel t ht).symm
    · rintro rfl; simp [V]
  have atG (t : ℕ) (ht : t < n) : V t=g ↔ t=D := by
    constructor
    · intro e
      rw [←rel t ht,e]
    · rintro rfl; simp [V,D]
  have formula (t : ℕ) (ht : t < n) :
      P (V t)=P h+(if 0 < t ∧ t ≤ D then 1 else 0) := by
    induction t with
    | zero => simp [V]
    | succ t ih =>
      have lt : t < n := by omega
      have r := row (V t)
      have c := col (V t)
      simp only [atH t lt] at r
      simp only [atG t lt] at c
      have inc : V (t+1)=V t+1 := by simp [V,Nat.cast_succ,add_assoc]
      rw [inc]
      have old := ih lt
      split_ifs at r c old ⊢ <;> omega
  have all (v : Fin n) : P v=P h+(if 0 < (v-h).val ∧ (v-h).val ≤ D then 1 else 0) := by
    simpa [V] using formula (v-h).val (v-h).isLt
  obtain ⟨w,hw⟩ := large
  have mx := all w
  have atHole : P h+Q h+1=2 := by simpa using row h
  have pos : 0 < D ∧ P h=1 := by split_ifs at mx <;> omega
  refine ⟨pos.1,fun v => ⟨by simpa only [pos.2] using all v,?_⟩⟩
  have e := all v
  have r := row v
  by_cases hv : v=h
  · subst v; simp at e r ⊢; omega
  · have nz : 0 < (v-h).val := Nat.pos_of_ne_zero (fun z => hv (sub_eq_zero.mp (Fin.ext z)))
    rw [if_neg hv] at r
    change Q v=(if D < (v-h).val then 1 else 0)
    split_ifs at e ⊢ <;> omega
