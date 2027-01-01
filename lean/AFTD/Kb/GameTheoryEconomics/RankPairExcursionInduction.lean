import AFTD.Prelude

/-!
# rank_pair_excursion_induction

Topic: social_choice   Node: e0951587d4a0

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Induction on intervals of prefix slack for sums of two permutations.

Let H be a nonnegative integer path from zero to zero in n steps. Prescribe the sum at i as 2i plus the increment of H. Consider any interval of at least two steps with endpoints at most h and interior heights above h. Suppose whenever two local rank permutations realize the prescribed sums for the heights truncated to their excess above h+1, one can transfer one unit from the last sum to the first. Then two permutations realize the full list.
-/

namespace PairExcursion

private def block (H : ℕ → ℕ) (l m h : ℕ) :=
  ∃ A B : Equiv.Perm (Fin m), ∀ i, (A i).val + (B i).val + (H (l+i.val)-h) =
    2*i.val + (H (l+i.val+1)-h)

private lemma join {H : ℕ → ℕ} {l a b h : ℕ} (h1 : block H l a h) (h2 : block H (l+a) b h) :
    block H l (a+b) h := by
  obtain ⟨A,B,p⟩ := h1
  obtain ⟨C,D,q⟩ := h2
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let pack (P : Equiv.Perm (Fin a)) (Q : Equiv.Perm (Fin b)) :=
    (e.symm.trans (Equiv.sumCongr P Q)).trans e
  refine ⟨pack A C,pack B D,fun i => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => simpa [pack,e] using p i
  | inr i =>
    have hh := q i
    simp [pack,e,← Nat.add_assoc]
    omega

private lemma build {H : ℕ → ℕ} (n : ℕ)
    (step : ∀ l m h : ℕ, l+m ≤ n → 2 ≤ m → H l ≤ h → H (l+m) ≤ h →
      (∀ k, l < k → k < l+m → h < H k) →
      ∀ A B : Equiv.Perm (Fin m),
        (∀ i, (A i).val + (B i).val + (H (l+i.val)-(h+1)) =
          2*i.val + (H (l+i.val+1)-(h+1))) →
        ∀ x y : Fin m, x.val+1 = m → y.val = 0 →
        ∃ C D : Equiv.Perm (Fin m), ∀ i,
          (C i).val + (D i).val + (if i = x then 1 else 0) =
          (A i).val + (B i).val + (if i = y then 1 else 0))
    (l m h : ℕ) (bound : l+m ≤ n) (left : H l ≤ h) (right : H (l+m) ≤ h) :
    block H l m h := by
  by_cases sm : m ≤ 1
  · refine ⟨Equiv.refl _,Equiv.refl _,fun i => ?_⟩
    have u : i.val = 0 := by omega
    have w : m = 1 := by omega
    subst m
    simp only [Equiv.refl_apply,u,add_zero]
    omega
  by_cases mid : ∃ k, l < k ∧ k < l+m ∧ H k ≤ h
  · obtain ⟨k,lk,ku,kh⟩ := mid
    have a := build n step l (k-l) h (by omega) left (by rwa [Nat.add_sub_of_le lk.le])
    have b := build n step k (l+m-k) h (by omega) kh (by rwa [Nat.add_sub_of_le ku.le])
    have t := join (b:=l+m-k) a (by rwa [Nat.add_sub_of_le lk.le])
    rwa [show k-l+(l+m-k) = m by omega] at t
  push Not at mid
  have pl : h < H (l+1) := mid _ (by omega) (by omega)
  obtain ⟨A,B,p⟩ := build n step l m (h+1) bound (by omega) (by omega)
  let x : Fin m := ⟨m-1,by omega⟩
  let y : Fin m := ⟨0,by omega⟩
  obtain ⟨C,D,q⟩ := step l m h bound (by omega) left right mid A B p x y
    (by dsimp [x]; omega) rfl
  refine ⟨C,D,fun i => ?_⟩
  have a := q i
  have b := p i
  have c : (H (l+i.val)-h) + (if i = y then 1 else 0) =
      H (l+i.val)-(h+1)+1 := by
    by_cases e : i = y
    · subst i; simp [y, Nat.sub_eq_zero_of_le left,Nat.sub_eq_zero_of_le (show H l ≤ h+1 by omega)]
    have : 0 < i.val := by have hy : y.val = 0 := rfl; omega
    have := mid (l+i.val) (by omega) (by omega)
    rw [if_neg e]; omega
  have d : (H (l+i.val+1)-h) + (if i = x then 1 else 0) =
      H (l+i.val+1)-(h+1)+1 := by
    by_cases e : i = x
    · rw [if_pos e,show l+i.val+1 = l+m by have hx : x.val = m-1 := rfl; omega]; omega
    have := mid (l+i.val+1) (by omega) (by have hx : x.val = m-1 := rfl; omega)
    rw [if_neg e]; omega
  omega
termination_by (m,H (l+1)-h)
decreasing_by all_goals simp_wf <;> omega

end PairExcursion

theorem rank_pair_excursion_induction (n : ℕ) (H : ℕ → ℕ)
    (start : H 0 = 0) (finish : H n = 0)
    (step : ∀ l m h : ℕ, l+m ≤ n → 2 ≤ m → H l ≤ h → H (l+m) ≤ h →
      (∀ k, l < k → k < l+m → h < H k) →
      ∀ A B : Equiv.Perm (Fin m),
        (∀ i, (A i).val + (B i).val + (H (l+i.val)-(h+1)) =
          2*i.val + (H (l+i.val+1)-(h+1))) →
        ∀ x y : Fin m, x.val+1 = m → y.val = 0 →
        ∃ C D : Equiv.Perm (Fin m), ∀ i,
          (C i).val + (D i).val + (if i = x then 1 else 0) =
          (A i).val + (B i).val + (if i = y then 1 else 0)) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, (A i).val + (B i).val + H i.val =
      2*i.val + H (i.val+1) := by
  have t := PairExcursion.build (H:=H) n step 0 n 0 (by omega) start.le (by simpa using finish.le)
  simpa [PairExcursion.block] using t
