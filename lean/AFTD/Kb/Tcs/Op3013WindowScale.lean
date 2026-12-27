import AFTD.Prelude

/-!
# op_3013_window_scale

Topic: automata   Node: f5667913a8e9

Provenance: helper lemma. OP-3013, scale selection for the window construction of the positive gap layer. Tested as part of experiment 82270.

Let w be positive and 64w ≤ K ≤ M. If a natural signature differs from its terminal value at M throughout the interval from 32w inclusive to 48w exclusive, there is a scale H equal to w times a power of two with 64H ≤ K and a matching endpoint s on the lattice of step 16H through M whose previous lattice point differs. The endpoint is at least 48H and at most M, is separated from M by at least 16H unless equal to it, and is at most 96H unless K is below 128H.
-/

theorem op_3013_window_scale (M K w : ℕ) (hw : 0 < w) (hK : 64*w ≤ K) (hM : K ≤ M)
    (σ : ℕ → ℕ) (hs : ∀ i, 32*w ≤ i → i < 48*w → σ i ≠ σ M) :
    ∃ H s : ℕ, (∃ a : ℕ, H = w * 2^a) ∧ 64*H ≤ K ∧
      48*H ≤ s ∧ s ≤ M ∧ (s = M ∨ s+16*H ≤ M) ∧
      (K < 128*H ∨ s ≤ 96*H) ∧ (16*H ∣ M-s) ∧
      σ s = σ M ∧ σ (s-16*H) ≠ σ M := by
  classical
  let P (H s : ℕ) := (∃ a : ℕ, H = w * 2^a) ∧ 64*H ≤ K ∧
    48*H ≤ s ∧ s ≤ M ∧ (s = M ∨ s+16*H ≤ M) ∧
    (K < 128*H ∨ s ≤ 96*H) ∧ (16*H ∣ M-s) ∧ σ s = σ M
  have ex : ∃ s : ℕ, ∃ H : ℕ, P H s := by
    have wp : 0 < 64*w := by omega
    have pos : 1 ≤ K / (64*w) := (Nat.le_div_iff_mul_le wp).mpr (by omega)
    let a := Nat.log 2 (K / (64*w))
    have lo : 2^a * (64*w) ≤ K :=
      (Nat.le_div_iff_mul_le wp).mp
        (Nat.pow_log_le_self 2 (by omega : K / (64*w) ≠ 0))
    have hi : K < 2^(a+1) * (64*w) :=
      (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
    rw [show 2^a * (64*w) = 64*(w*2^a) by ring] at lo
    rw [show 2^(a+1) * (64*w) = 128*(w*2^a) by rw [pow_succ]; ring] at hi
    exact ⟨M, w*2^a, ⟨a,rfl⟩,lo,by omega,le_rfl,Or.inl rfl,Or.inl hi,by simp,rfl⟩
  let s := Nat.find ex
  obtain ⟨H, hH⟩ : ∃ H, P H s := Nat.find_spec ex
  obtain ⟨dy, cap, left, right, gap, narrow, div, matchS⟩ := hH
  refine ⟨H,s,dy,cap,left,right,gap,narrow,div,matchS,?_⟩
  intro agree
  obtain ⟨a, ha⟩ := dy
  have hp : 0 < H := by
    rw [ha]
    exact Nat.mul_pos hw (Nat.pow_pos (by decide : 0 < 2))
  have forbid (G : ℕ) (hG : P G (s-16*H)) : False := by
    have hmin : s ≤ s-16*H := Nat.find_min' ex ⟨G,hG⟩
    omega
  have div' : 16*H ∣ M-(s-16*H) := by
    rw [show M-(s-16*H) = M-s+16*H by omega]
    exact dvd_add div (dvd_refl _)
  by_cases big : 64*H ≤ s
  · exact forbid H ⟨⟨a,ha⟩,cap,by omega,by omega,Or.inr (by omega),
      by omega,div',agree⟩
  cases a with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at ha
    exact hs (s-16*H) (by omega) (by omega) agree
  | succ a =>
    let G := w * 2^a
    have hhalf : H = G*2 := by
      dsimp [G]
      rw [ha, pow_succ, ← Nat.mul_assoc]
    have dvd : 16*G ∣ 16*H := ⟨2, by omega⟩
    exact forbid G ⟨⟨a,rfl⟩,by omega,by omega,by omega,Or.inr (by omega),
      Or.inr (by omega),dvd.trans div',agree⟩
