import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph

/-!
# wenger_row_embedding

Topic: graphs   Node: 5aa6668d60b9

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Construction using translated moment curves and the matching in (7).

Given simultaneous discrete antiderivatives for the first n positive powers on a field, the two copies of the rows and levels admit an injective incidence-preserving map to the original graph for all the ordinary and extra row links.
-/

theorem prime_row_antiderivative {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (n : ℕ) (hn : n + 2 ≤ p) :
    ∃ P : F → Fin n → F, ∀ r : F, ∀ i : Fin n,
      P (r + 1) i = P r i + r ^ (i.val + 1) := by
  classical
  have power : ∀ m : ℕ, m + 1 < p →
      ∃ Q : F → F, ∀ r : F, Q (r + 1) = Q r + r ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have lower : ∀ j : ℕ, j < m →
          ∃ Q : F → F, ∀ r : F, Q (r + 1) = Q r + r ^ j :=
        fun j hj => ih j hj (by omega)
      choose! Q hQ using lower
      let S (r : F) := ∑ j ∈ Finset.range m, Q j r * ((m + 1).choose j : F)
      have nz : ((m + 1 : ℕ) : F) ≠ 0 := by
        intro he
        exact (not_le_of_gt hm) (Nat.le_of_dvd (Nat.succ_pos m)
          ((CharP.cast_eq_zero_iff F p (m + 1)).mp he))
      refine ⟨fun r => (r ^ (m + 1) - S r) / ((m + 1 : ℕ) : F), ?_⟩
      intro r
      have diff : S (r + 1) = S r +
          ∑ j ∈ Finset.range m, r ^ j * ((m + 1).choose j : F) := by
        unfold S
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [hQ j (Finset.mem_range.mp hj) r, add_mul]
      have top : (r + 1) ^ (m + 1) =
          (∑ j ∈ Finset.range m, r ^ j * ((m + 1).choose j : F)) +
            r ^ m * ((m + 1 : ℕ) : F) + r ^ (m + 1) := by
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one]
      dsimp only
      rw [top, diff, div_eq_iff nz, add_mul, div_mul_cancel₀ _ nz]
      ring
  choose Q hQ using fun i : Fin n => power (i.val + 1) (by omega)
  exact ⟨fun r i => Q i r, fun r i => hQ i r⟩

namespace WGEmbed

def moment {n : ℕ} {F : Type*} [Field F] (r : F) (i : Fin n) : F :=
  r ^ (i.val + 1)

def Adj (n : ℕ) (F : Type*) [Field F] (x y : (Fin n → F) × F × Bool) : Prop :=
  x.2.2 = true ∧ y.2.2 = false ∧
    ((y.1 = x.1 ∧ (y.2.1 = x.2.1 ∨ y.2.1 = x.2.1 + 1)) ∨
     (y.1 = x.1 + moment x.2.1 - moment (x.2.1 + 1) ∧ y.2.1 = x.2.1 + 2) ∨
     (y.1 = x.1 + moment (x.2.1 - 1) - moment x.2.1 ∧ y.2.1 = x.2.1 - 1))

end WGEmbed

theorem wenger_row_embedding {F : Type*} [Field F] {n : ℕ} (P : F → Fin n → F)
    (hP : ∀ r : F, ∀ i : Fin n, P (r + 1) i = P r i + r ^ (i.val + 1)) :
    ∃ f : ((Fin n → F) × F × Bool) → ((Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)),
      Function.Injective f ∧ ∀ x y, WGEmbed.Adj n F x y → (wengerGraph n F).Adj (f x) (f y) := by
  let X (a : Fin n → F) (r : F) : Fin (n + 1) → F :=
    Fin.cons (α := fun _ => F) r (fun i => a i + P r i)
  let Y (a : Fin n → F) (r : F) : Fin (n + 1) → F :=
    Fin.cons (α := fun _ => F) r (fun i => r * X a r i.castSucc - X a r i.succ)
  have x0 (a : Fin n → F) (r : F) : X a r 0 = r := by simp [X]
  have xs (a : Fin n → F) (r : F) (i : Fin n) : X a r i.succ = a i + P r i := by simp [X]
  have y0 (a : Fin n → F) (r : F) : Y a r 0 = r := by simp [Y]
  have ys (a : Fin n → F) (r : F) (i : Fin n) :
      Y a r i.succ = r * X a r i.castSucc - X a r i.succ := by simp [Y]
  have injX {a b : Fin n → F} {r s : F} (e : X a r = X b s) : a = b ∧ r = s := by
    have hrs := congrFun e 0
    rw [x0, x0] at hrs
    subst s
    refine ⟨?_, rfl⟩
    funext i
    have hi := congrFun e i.succ
    rw [xs, xs] at hi
    exact add_right_cancel hi
  have injY {a b : Fin n → F} {r s : F} (e : Y a r = Y b s) : a = b ∧ r = s := by
    have hrs := congrFun e 0
    rw [y0, y0] at hrs
    subst s
    apply injX
    funext i
    induction i using Fin.induction with
    | zero => rw [x0, x0]
    | succ j ih =>
      have hj := congrFun e j.succ
      rw [ys, ys, ih] at hj
      linear_combination -hj
  let f : ((Fin n → F) × F × Bool) → ((Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) :=
    fun x => if x.2.2 then Sum.inl (Y x.1 x.2.1) else Sum.inr (X x.1 x.2.1)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨a, r, u⟩ ⟨b, s, v⟩ e
    cases u <;> cases v
    · change Sum.inr (α := Fin (n + 1) → F) (X a r) = Sum.inr (X b s) at e
      obtain ⟨rfl, rfl⟩ := injX (Sum.inr.inj e)
      rfl
    · simp [f] at e
    · simp [f] at e
    · change Sum.inl (β := Fin (n + 1) → F) (Y a r) = Sum.inl (Y b s) at e
      obtain ⟨rfl, rfl⟩ := injY (Sum.inl.inj e)
      rfl
  · rintro ⟨a, r, u⟩ ⟨b, s, v⟩ h
    simp only [WGEmbed.Adj] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have shift (i : Fin (n + 1)) : X b s i = X a r i + (s - r) * r ^ i.val := by
      cases i using Fin.cases with
      | zero =>
        rw [x0, x0, Fin.val_zero, pow_zero]
        ring
      | succ j =>
        rw [xs, xs, Fin.val_succ]
        rcases h with ⟨hb, hs | hs⟩ | ⟨hb, hs⟩ | ⟨hb, hs⟩
        · rw [hb, hs]
          ring
        · rw [hb, hs, hP]
          ring
        · rw [hb, hs, show r + 2 = r + 1 + 1 by ring, hP, hP]
          simp only [Pi.sub_apply, Pi.add_apply, WGEmbed.moment]
          ring
        · have hr := hP (r - 1) j
          rw [sub_add_cancel] at hr
          rw [hb, hs, hr]
          simp only [Pi.sub_apply, Pi.add_apply, WGEmbed.moment]
          ring
    change ∀ i : Fin n, Y a r i.succ + X b s i.succ = Y a r 0 * X b s i.castSucc
    intro i
    rw [ys, y0, shift i.succ, shift i.castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
