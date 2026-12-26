import AFTD.Prelude

/-!
# ordinal_ef1_arrival_quiet_bin

Topic: fair_division   Node: a8360f3e911b

Provenance: helper lemma. Step towards ordinal_ef1_adversary_lower for OP-4470. Adapted from the disjoint comparison method and arrival construction in the OP-4259 technique note.

In a fixed-width bin during nr unit shifts at the front, suppose each view is injective within aligned n-rounds and zero cost keeps all owners. If the sum of the nonnegative integer costs is below r, some view has distinct owners at distances 1 through n−1 and agrees at distance nr wherever both ranks are in the bin.
-/

namespace OrdinalEF1Arrival

open Finset

private theorem quiet {n r b : ℕ} (c : ℕ → ℕ)
    (h : ∑ j ∈ range (n*r), c (b+j) < r) :
    ∃ u, u+n ≤ n*r ∧ ∀ d < n, c (b+(u+d)) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_add] at h
    by_cases hl : ∑ j ∈ range (n*r), c (b+j) < r
    · obtain ⟨u, hu, hq⟩ := ih hl
      exact ⟨u, by rw [Nat.mul_succ]; omega, hq⟩
    refine ⟨n*r, by rw [Nat.mul_succ], ?_⟩
    intro d hd
    have hd' := single_le_sum (f := fun i => c (b+(n*r+i))) (fun i _ => Nat.zero_le _)
      (mem_range.mpr hd)
    omega

private theorem align (z n : ℕ) (hn : 0 < n) :
    ∃ d < n, ∃ q, z+d = n*q := by
  have h := Nat.mod_add_div z n
  by_cases hz : z%n = 0
  · exact ⟨0, hn, z/n, by omega⟩
  exact ⟨n-z%n, by omega, z/n+1, by rw [Nat.mul_succ]; have := Nat.mod_lt z hn; omega⟩

private theorem repeat_step {n w : ℕ} (y : ℕ → Fin n)
    (near : ∀ i j, i < j → j < w → j < i+n → y i ≠ y j)
    (i : ℕ) (hi : i+n < w) : y i = y (i+n) := by
  let f : Fin n → Fin n := fun d => y (i+d.val)
  have inj : Function.Injective f := by
    intro d e he
    change y (i+d.val) = y (i+e.val) at he
    rcases lt_trichotomy d.val e.val with h|h|h
    · exact (near _ _ (by omega : i+d.val < i+e.val) (by omega) (by omega) he).elim
    · exact Fin.ext h
    · exact (near _ _ (by omega : i+e.val < i+d.val) (by omega) (by omega) he.symm).elim
  obtain ⟨d, hd⟩ := Finite.surjective_of_injective inj (y (i+n))
  change y (i+d.val) = y (i+n) at hd
  by_cases hz : d.val = 0
  · simpa [hz] using hd
  exact (near _ _ (by omega : i+d.val < i+n) hi (by omega) hd).elim

end OrdinalEF1Arrival

open Finset in
open OrdinalEF1Arrival in

theorem ordinal_ef1_arrival_quiet_bin {n r b w : ℕ} (hn : 0 < n)
    (O c : ℕ → ℕ) (x : ℕ → ℕ → Fin n)
    (hc : ∑ j ∈ Finset.range (n*r), c (b+j) < r)
    (hfair : ∀ s, b ≤ s → s < b+n*r → ∀ i < w, ∀ j < w,
      (O s+i)/n = (O s+j)/n → x s i = x s j → i = j)
    (hfront : ∀ s, b ≤ s → s < b+n*r → O (s+1) = O s + 1)
    (hstay : ∀ s, b ≤ s → s < b+n*r → c s = 0 → ∀ i < w, x (s+1) i = x s i) :
    ∃ t, b ≤ t ∧ t < b+n*r ∧
      (∀ i j, i < j → j < w → j < i+n → x t i ≠ x t j) ∧
      (∀ i, i+n*r < w → x t i = x t (i+n*r)) := by
  obtain ⟨u, hu, hq⟩ := quiet c hc
  let t := b+u
  have ht : b ≤ t := by unfold t; omega
  have hend : t+n ≤ b+n*r := by unfold t; omega
  have stable : ∀ d < n, O (t+d) = O t+d ∧ ∀ i < w, x (t+d) i = x t i := by
    intro d hd
    induction d with
    | zero => exact ⟨rfl, fun _ _ => rfl⟩
    | succ d ih =>
      obtain ⟨ho, hx⟩ := ih (by omega)
      have hz : c (t+d) = 0 := by simpa only [t, Nat.add_assoc] using hq d (by omega)
      have h1 := hfront (t+d) (by omega) (by omega)
      have h2 := hstay (t+d) (by omega) (by omega) hz
      exact ⟨h1.trans (congrArg Nat.succ ho), fun i hi => (h2 i hi).trans (hx i hi)⟩
  have near : ∀ i j, i < j → j < w → j < i+n → x t i ≠ x t j := by
    intro i j hij hj hn' he
    obtain ⟨d, hd, q, hq'⟩ := align (O t+i) n hn
    obtain ⟨ho, hx⟩ := stable d hd
    have hdiv : (O (t+d)+i)/n = (O (t+d)+j)/n := by
      rw [show O (t+d)+i = 0+n*q by omega, show O (t+d)+j = (j-i)+n*q by omega]
      rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
          Nat.div_eq_of_lt (by omega : j-i < n), Nat.zero_div]
    exact hij.ne (hfair (t+d) (by omega) (by omega) i (by omega) j hj hdiv
      ((hx _ (by omega)).trans (he.trans (hx _ hj).symm)))
  refine ⟨t, ht, by omega, near, ?_⟩
  have jump : ∀ m i, i+n*m < w → x t i = x t (i+n*m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro i hi
      rw [Nat.mul_succ, ← Nat.add_assoc] at hi ⊢
      exact (ih i (by omega)).trans (repeat_step (x t) near _ hi)
  exact jump r
