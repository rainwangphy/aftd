import AFTD.Prelude

/-!
# radio_cycle_sweep_separation

Topic: graphs   Node: f5a41e79087c

Provenance: helper lemma. IN-3653, OP-385. Helper for multi_radio_cycle_eventual_upper, arXiv:2610.25863 Conjecture 2. The construction extends the periodic path labels in Proposition 4.4 using the spare-label sweep of experiments 95288 and 95423, replayed in 95540.

A vacancy moving down one position at a time through 0 to M preserves a lower separation L. Suppose y<M and the steps e≤f are identical or consecutive. If y plus the phase at e is congruent to x plus r plus the phase at f modulo Q, with L≤r≤Q−L, the labels obtained by skipping the respective vacancies differ by at least L. The phase is the step divided by M+1.
-/

namespace RadioSweep

def lift (M e x : ℕ) : ℕ :=
  if x + e % (M+1) < M then x else x+1

lemma residue {x y r Q L : ℕ} (h : y ≡ x + r [MOD Q])
    (low : L ≤ r) (high : r + L ≤ Q) : (L : ℤ) ≤ |(x : ℤ) - y| := by
  by_contra! bad
  rw [abs_lt] at bad
  have pos : y < x+r := by omega
  have div := (Nat.modEq_iff_dvd' pos.le).mp h
  have := Nat.le_of_dvd (show 0 < x+r-y by omega) div
  omega

lemma step (M e f : ℕ) (le : e ≤ f) (up : f ≤ e+1) :
    (f/(M+1) = e/(M+1) ∧ e%(M+1) ≤ f%(M+1) ∧ f%(M+1) ≤ e%(M+1)+1) ∨
    (f/(M+1) = e/(M+1)+1 ∧ e%(M+1) = M ∧ f%(M+1) = 0) := by
  by_cases eq : f = e
  · subst f
    exact Or.inl ⟨rfl,le_rfl,by omega⟩
  have fe : f = e+1 := by omega
  have hd := Nat.mod_add_div e (M+1)
  have hn : 0 < M+1 := by omega
  have ht := Nat.mod_lt e hn
  by_cases full : e%(M+1) = M
  · right
    have rep : f = (M+1) * (e/(M+1)+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [rep, Nat.mul_div_cancel_left _ hn, Nat.mul_mod_right]
    exact ⟨rfl,full,rfl⟩
  · left
    have rep : f = (e%(M+1)+1) + (M+1) * (e/(M+1)) := by omega
    have small : e%(M+1)+1 < M+1 := by omega
    rw [rep, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt small, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    exact ⟨rfl,by omega,le_rfl⟩

end RadioSweep

open RadioSweep

theorem radio_cycle_sweep_separation {M Q x y e f r L : ℕ}
    (hy : y < M) (le : e ≤ f) (up : f ≤ e + 1)
    (low : L ≤ r) (high : r + L ≤ Q)
    (h : y + e/(M+1) ≡ x + r + f/(M+1) [MOD Q]) :
    (L : ℤ) ≤ |(RadioSweep.lift M e x : ℤ) - RadioSweep.lift M f y| := by
  rcases step M e f le up with ⟨eq,h1,h2⟩ | ⟨eq,h1,h2⟩
  · rw [eq] at h
    have g := residue (Nat.ModEq.add_right_cancel' _ h) low high
    unfold RadioSweep.lift
    rw [le_abs] at g ⊢
    split_ifs <;> omega
  · rw [eq, show x+r+(e/(M+1)+1) = (x+1)+r+e/(M+1) by omega] at h
    have g := residue (Nat.ModEq.add_right_cancel' _ h) low high
    unfold RadioSweep.lift
    rw [h1,h2,if_neg (by omega),if_pos (by omega)]
    exact g
