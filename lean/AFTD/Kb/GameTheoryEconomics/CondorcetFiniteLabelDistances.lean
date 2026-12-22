import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetLabelSumEscape

/-!
# condorcet_finite_label_distances

Topic: social_choice   Node: d7d5ad6cde29

Provenance: helper lemma. OP-4157, IN-2563, finite response via labels. Independent coordinate construction for the directed graph existence result quoted in Theorem 2 of https://korandi.org/docs/domination-3tournaments.pdf . This is a helper for the election, with no claim to a new graph existence theorem.

For positive L and P and any arity k, some finite nonempty label set has a natural directed distance with zero diagonal. Every k-tuple has a label a with distance from each member at least P and distance to any target at most one more than each member’s distance to it. In any nonempty set of at most L labels, some label has distance at least P from every other label in the set.
-/

open Finset
set_option maxHeartbeats 4000000

theorem condorcet_finite_label_distances
    (k L P : ℕ) (hL : 0 < L) (hP : 0 < P) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (dist : A → A → ℕ),
      (∀ a, dist a a = 0) ∧
      (∀ t : Fin k → A, ∃ a, ∀ i, P ≤ dist (t i) a ∧
        ∀ u, dist a u ≤ dist (t i) u + 1) ∧
      (∀ W : Finset A, W.Nonempty → W.card ≤ L →
        ∃ a ∈ W, ∀ y ∈ W, y ≠ a → P ≤ dist y a) := by
  classical
  let H := L * P + 1
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (H.factorial + 1)
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨d,f,hf⟩ := condorcet_label_sum_escape k H.factorial p (Nat.factorial_pos _) hp
  let A := Fin d → ZMod p
  let R (n : ℕ) (a b : A) := ∃ (x : Fin n → Fin k → A) (j : Fin n → Fin k),
    ∑ i, (f (x i) - x i (j i)) = a - b
  have base (a : A) : R 0 a a := by
    refine ⟨Fin.elim0,Fin.elim0,?_⟩
    simp
  have cat {m n : ℕ} {a b c : A} (g : R m a b) (h : R n b c) : R (m+n) a c := by
    obtain ⟨x,i,hx⟩ := g
    obtain ⟨y,j,hy⟩ := h
    refine ⟨Fin.append x y,Fin.append i j,?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hx, hy]
    abel
  have girth (a : A) {n : ℕ} (hn : 0 < n) (hb : n ≤ H) (hr : R n a a) : False := by
    have many (l : ℕ) : R (n*l) a a := by
      induction l with
      | zero => simpa using base a
      | succ l ih =>
        rw [Nat.mul_succ]
        exact cat ih hr
    obtain ⟨l,hl⟩ := Nat.dvd_factorial hn hb
    have h := many l
    rw [← hl] at h
    obtain ⟨x,j,hx⟩ := h
    obtain ⟨c,hc⟩ := hf x j
    apply hc
    have hv := congrFun hx c
    rw [Finset.sum_apply] at hv
    change ∑ i, (f (x i) c - x i (j i) c) = a c - a c at hv
    exact hv.trans (sub_self _)
  let dist (a b : A) := sInf {n : ℕ | n=P ∨ R n a b}
  have leP (a b : A) : dist a b ≤ P := Nat.sInf_le (show P=P ∨ R P a b from Or.inl rfl)
  have att {a b : A} (h : dist a b < P) : R (dist a b) a b := by
    have s : ({n : ℕ | n=P ∨ R n a b} : Set ℕ).Nonempty := ⟨P,Or.inl rfl⟩
    have hor : dist a b=P ∨ R (dist a b) a b := Nat.sInf_mem s
    exact hor.resolve_left (ne_of_lt h)
  refine ⟨A,inferInstance,inferInstance,dist,?_,?_,?_⟩
  · intro a
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0=P ∨ R 0 a a from Or.inr (base a)))
  · intro t
    refine ⟨f t, fun i => ?_⟩
    have edge : R 1 (f t) (t i) := by
      refine ⟨fun _ => t,fun _ => i,?_⟩
      simp
    constructor
    · by_contra! bad
      have hmul := Nat.mul_le_mul_right P (show 1 ≤ L from hL)
      rw [one_mul] at hmul
      exact girth _ (by omega) (show 1 + dist (t i) (f t) ≤ H by unfold H; omega) (cat edge (att bad))
    · intro u
      by_cases lt : dist (t i) u < P
      · rw [add_comm]
        exact Nat.sInf_le (show _ = P ∨ R _ (f t) u from Or.inr (cat edge (att lt)))
      exact (leP _ _).trans (by omega)
  · intro W hw hc
    by_contra! bad
    choose g hg hg' hg'' using (show ∀ a : W, ∃ y ∈ W, y ≠ a.val ∧ dist y a.val < P from
      fun a => bad a.val a.property)
    let nextV : W → W := fun a => ⟨g a,hg a⟩
    have step (a : W) : ∃ n, 0 < n ∧ n ≤ P ∧ R n (nextV a).val a.val := by
      have e := att (hg'' a)
      refine ⟨_,?_,(hg'' a).le,e⟩
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz] at e
      obtain ⟨x,j,hx⟩ := e
      exact hg' a (sub_eq_zero.mp (by simpa using hx.symm))
    have chain (a : W) (n : ℕ) :
        ∃ l, n ≤ l ∧ l ≤ n*P ∧ R l ((nextV^[n]) a).val a.val := by
      induction n with
      | zero => exact ⟨0,le_rfl,(by simp),base a.val⟩
      | succ n ih =>
        obtain ⟨l,h1,h2,h3⟩ := ih
        obtain ⟨m,h4,h5,h6⟩ := step ((nextV^[n]) a)
        rw [Function.iterate_succ_apply']
        exact ⟨m+l,by omega,by rw [Nat.succ_mul]; omega, cat h6 h3⟩
    obtain ⟨a,ha⟩ := hw
    let b : W := ⟨a,ha⟩
    obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (L+1) => (nextV^[i.val]) b) (by simpa using Nat.lt_succ_of_le hc)
    have imposs (s t : ℕ) (hlt : s < t) (ht : t ≤ L)
        (hh : (nextV^[s]) b = (nextV^[t]) b) : False := by
      obtain ⟨l,h1,h2,h3⟩ := chain ((nextV^[s]) b) (t-s)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hh] at h3
      have ub := Nat.mul_le_mul_right P (show t-s ≤ L by omega)
      exact girth _ (by omega) (show l ≤ H by unfold H; omega) h3
    rcases lt_or_gt_of_ne hne with h|h
    · exact imposs i.val j.val h (by omega) he
    · exact imposs j.val i.val h (by omega) he.symm
