import AFTD.Prelude
import AFTD.Kb.Tcs.WengerRowEmbedding

/-!
# wenger_shift_projection

Topic: graphs   Node: cf2860d7ae20

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. The voltage of a spanning permutation with two parallel crossings.

For a field of prime order p at least five in dimension d=p−2, consider centers including the first-coordinate-zero slice with the tree count plus one extra center. Suppose their row successor permutation is transitive and there are two prescribed fresh rows at levels zero and one. Then there is an injective closed sequence of p^(d+1) labels with steps in their matched directions and total added coordinate shift −2, starting at level one with the first 2p−1 increments all one except the increment two at index p−1.
-/

namespace WGShift

open WGEmbed

theorem orbit {α : Type*} [Fintype α] (S : α → α)
    (hS : ∀ x y, ∃ k : ℕ, S^[k] x = y) (a : α) (m : ℕ)
    (hm : Fintype.card α = m) :
    S^[m] a = a ∧ Set.InjOn (fun i : ℕ => S^[i] a) (Set.Iio m) ∧
      ∀ y, ∃ k < m, S^[k] a = y := by
  have hp : 0 < Function.minimalPeriod S a := by
    obtain ⟨k,hk⟩ := hS (S a) a
    have hp' : Function.IsPeriodicPt S (k + 1) a := by
      change S^[k + 1] a = a
      rwa [Function.iterate_succ_apply]
    exact hp'.minimalPeriod_pos (by omega)
  have cover : ∀ y, ∃ k < Function.minimalPeriod S a, S^[k] a = y := by
    intro y
    obtain ⟨k,hk⟩ := hS a y
    exact ⟨k % Function.minimalPeriod S a, Nat.mod_lt k hp,
      Function.iterate_mod_minimalPeriod_eq.trans hk⟩
  have surj : Function.Surjective (fun i : Fin (Function.minimalPeriod S a) => S^[i.val] a) := by
    intro y
    obtain ⟨k,hk,eq⟩ := cover y
    exact ⟨⟨k,hk⟩,eq⟩
  have hcard : Fintype.card α ≤ Function.minimalPeriod S a := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ surj
  have he : m = Function.minimalPeriod S a := by
    rw [← hm]
    exact Nat.le_antisymm hcard Function.minimalPeriod_le_card
  rw [he]
  exact ⟨Function.iterate_minimalPeriod, Function.iterate_injOn_Iio_minimalPeriod, cover⟩

variable {F : Type*} [Field F] [DecidableEq F] {d : ℕ}

def step (B : Finset (Fin d → F)) (x : (Fin d → F) × F) : (Fin d → F) × F :=
  if x.1 + moment x.2 ∈ B then (x.1 + moment x.2 - moment (x.2 + 1), x.2 + 2)
  else (x.1, x.2 + 1)

theorem total [Fintype F] (p : ℕ) [CharP F p] (hf : Fintype.card F = p)
    (hp5 : 5 ≤ p) (hd : d + 2 = p) (B : Finset (Fin d → F))
    (hB : B.card * (p - 1) + 1 = p ^ d + (p - 1)) :
    ∑ x : (Fin d → F) × F, ((step B x).2 - x.2) * x.2 ^ (d + 1) = -2 := by
  have hzero : (p : F) = 0 := CharP.cast_eq_zero F p
  have hc : (B.card : F) = 2 := by
    have e := congrArg (fun k : ℕ => (k : F)) hB
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, hzero,
      zero_pow (show d ≠ 0 by omega)] at e
    linear_combination -e
  have rows : (Fintype.card (Fin d → F) : F) = 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, hf, Nat.cast_pow, hzero, zero_pow (by omega)]
  have powers : (∑ t : F, t ^ (d + 1)) = -1 := by
    calc
      _ = ∑ t : F, (1 - if t = 0 then (1 : F) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        by_cases ht : t = 0
        · simp [ht]
        · rw [if_neg ht, sub_zero, show d + 1 = Fintype.card F - 1 by omega]
          exact FiniteField.pow_card_sub_one_eq_one t ht
      _ = -1 := by simp [Finset.sum_sub_distrib, hf]
  let w (t : F) (y : Fin d → F) : F :=
    (1 + if y ∈ B then (1 : F) else 0) * t ^ (d + 1)
  have part (t : F) : (∑ y : Fin d → F, w t (y + moment t)) = 2 * t ^ (d + 1) := by
    have shift : (∑ y : Fin d → F, w t (y + moment t)) = ∑ y, w t y :=
      Fintype.sum_equiv (Equiv.addRight (moment (n := d) t)) _ _ (fun _ => rfl)
    rw [shift]
    unfold w
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp [nsmul_eq_mul, hc, show d ≠ 0 by omega]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ t : F, ∑ y : Fin d → F, w t (y + moment t) := by
      refine Finset.sum_congr rfl ?_
      intro t _
      refine Finset.sum_congr rfl ?_
      intro y _
      by_cases h : y + moment t ∈ B <;> simp only [step,w,h,if_true,if_false] <;> ring
    _ = -2 := by
      simp_rw [part]
      rw [← Finset.mul_sum, powers]
      ring

theorem initial (p : ℕ) [CharP F p] (hp5 : 5 ≤ p)
    (B : Finset (Fin d → F)) (r : Fin d → F)
    (hfree : ∀ t : F, (r + moment t ∈ B ↔ t = 0) ∧
      (r - moment 1 + moment t ∈ B ↔ t = 1)) :
    let x := fun i : ℕ => (step B)^[i] (r, (1 : F))
    ∀ i < 2 * p - 1, (x (i + 1)).2 - (x i).2 = if i = p - 1 then 2 else 1 := by
  intro x
  have nx (i : ℕ) : x (i + 1) = step B (x i) :=
    Function.iterate_succ_apply' (step B) i (r, (1 : F))
  have nz (i : ℕ) (hi : i < p - 1) : (i : F) + 1 ≠ 0 := by
    intro e
    have hd : p ∣ i + 1 := (CharP.cast_eq_zero_iff F p (i + 1)).mp (by simpa using e)
    have := Nat.le_of_dvd (Nat.succ_pos i) hd
    omega
  have pass (i : ℕ) (hi : i < p - 1) :
      step B (r, (i : F) + 1) = (r, (i : F) + 1 + 1) := by
    unfold step
    exact if_neg (mt (hfree _).1.mp (nz i hi))
  have seg (i : ℕ) (hi : i < p) : x i = (r, (i : F) + 1) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      rw [nx, ih (by omega), pass i (by omega), Nat.cast_succ]
  have last : x (p - 1) = (r, 0) := by
    rw [seg _ (by omega), Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one,
      CharP.cast_eq_zero F p, sub_add_cancel]
  have jump : x p = (r - moment 1, 2) := by
    have h := nx (p - 1)
    rw [show p - 1 + 1 = p by omega, last] at h
    rw [h, step, if_pos ((hfree 0).1.mpr rfl)]
    have zero : moment (F := F) (n := d) 0 = 0 := by
      funext i
      simp [moment]
    simp [zero]
  have pass' (j : ℕ) (hj : j < p - 1) :
      step B (r - moment 1, (j : F) + 2) = (r - moment 1, (j : F) + 2 + 1) := by
    have hn : (j : F) + 2 ≠ 1 := by
      intro e
      apply nz j hj
      linear_combination e
    unfold step
    exact if_neg (mt (hfree _).2.mp hn)
  have seg' (j : ℕ) (hj : j < p - 1) : x (p + j) = (r - moment 1, (j : F) + 2) := by
    induction j with
    | zero => simpa using jump
    | succ j ih =>
      rw [Nat.add_succ, nx, ih (by omega), pass' j (by omega), Nat.cast_succ]
      congr 1
      ring
  intro i hi
  by_cases he : i = p - 1
  · rw [if_pos he, he, show p - 1 + 1 = p by omega, jump, last]
    simp
  rw [if_neg he, nx]
  by_cases h : i < p
  · rw [seg i h, pass i (by omega)]
    simp
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
    rw [seg' j (by omega), pass' j (by omega)]
    simp

end WGShift

theorem wenger_shift_projection (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p)
    (hp5 : 5 ≤ p) (d : ℕ) (hd : d + 2 = p) (B : Finset (Fin d → F))
    (hB : B.card * (p - 1) + 1 = p ^ d + (p - 1))
    (hbase : ∀ b : Fin d → F, b ⟨0, by omega⟩ = 0 → b ∈ B) :
    let S : ((Fin d → F) × F) → ((Fin d → F) × F) := fun x =>
      if x.1 + WGEmbed.moment x.2 ∈ B then
        (x.1 + WGEmbed.moment x.2 - WGEmbed.moment (x.2 + 1), x.2 + 2)
      else (x.1, x.2 + 1)
    (∀ x y, ∃ k : ℕ, S^[k] x = y) →
    ∀ (r : Fin d → F) (_hr : r ⟨0, by omega⟩ = 0)
      (_hfree : ∀ t : F, (r + WGEmbed.moment t ∈ B ↔ t = 0) ∧
       (r - WGEmbed.moment 1 + WGEmbed.moment t ∈ B ↔ t = 1)),
    let m := p ^ (d + 1)
    ∃ Y : ℕ → Fin (d + 1) → F,
      Y m = Y 0 ∧ Set.InjOn Y (Set.Iio m) ∧
      (∀ i < m, ∀ j : Fin (d + 1),
        Y (i + 1) j = Y i j + (Y (i + 1) 0 - Y i 0) * Y i 0 ^ j.val) ∧
      (∑ i ∈ Finset.range m, (Y (i + 1) 0 - Y i 0) * Y i 0 ^ (d + 1) = -2) ∧
      Y 0 0 = 1 ∧
      (∀ i < 2 * p - 1, Y (i + 1) 0 - Y i 0 = if i = p - 1 then 2 else 1) := by
  intro S hS r hr hfree m
  change ∀ x y, ∃ k : ℕ, (WGShift.step B)^[k] x = y at hS
  have hc : Fintype.card ((Fin d → F) × F) = m := by
    simp [m, Fintype.card_prod, hf, pow_succ]
  obtain ⟨cl,hi,cover⟩ := WGShift.orbit (WGShift.step B) hS (r, 1) m hc
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F := F) p d (by omega)
  let Z (i : ℕ) := (WGShift.step B)^[i] (r, (1 : F))
  let X (x : (Fin d → F) × F) : Fin (d + 1) → F :=
    Fin.cons (α := fun _ => F) x.2 (fun j => x.1 j + P x.2 j)
  have nextZ (i : ℕ) : Z (i + 1) = WGShift.step B (Z i) :=
    Function.iterate_succ_apply' (WGShift.step B) i (r, (1 : F))
  have x0 (x : (Fin d → F) × F) : X x 0 = x.2 := by simp [X]
  have xs (x : (Fin d → F) × F) (j : Fin d) : X x j.succ = x.1 j + P x.2 j := by simp [X]
  have injX : Function.Injective X := by
    rintro ⟨a,t⟩ ⟨b,s⟩ eq
    have e := congrFun eq 0
    rw [x0, x0] at e
    change t = s at e
    subst s
    suffices a = b by rw [this]
    funext j
    have h := congrFun eq j.succ
    rw [xs, xs] at h
    exact add_right_cancel h
  refine ⟨fun i => X (Z i), congrArg X cl, ?_, ?_, ?_, rfl, ?_⟩
  · intro i h j k eq
    exact hi h k (injX eq)
  · intro i _ j
    dsimp only
    rw [nextZ, x0, x0]
    cases j using Fin.cases with
    | zero =>
      rw [x0, x0, Fin.val_zero, pow_zero]
      ring
    | succ j =>
      rw [xs, xs, Fin.val_succ]
      unfold WGShift.step
      split
      · dsimp only
        rw [show (Z i).2 + 2 = (Z i).2 + 1 + 1 by ring, hP, hP]
        simp only [Pi.sub_apply, Pi.add_apply, WGEmbed.moment]
        ring
      · dsimp only
        rw [hP]
        ring
  · simp only [x0]
    refine Eq.trans ?_ (WGShift.total p hf hp5 hd B hB)
    refine Finset.sum_bij (fun i _ => Z i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i h j k eq
      exact hi (Finset.mem_range.mp h) (Finset.mem_range.mp k) eq
    · intro x _
      obtain ⟨i,h,e⟩ := cover x
      exact ⟨i,Finset.mem_range.mpr h,e⟩
    · intro i _
      rw [nextZ]
  · simp only [x0]
    exact WGShift.initial p hp5 B r hfree
