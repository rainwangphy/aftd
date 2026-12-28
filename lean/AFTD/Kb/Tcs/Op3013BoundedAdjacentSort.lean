import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction

/-!
# op_3013_bounded_adjacent_sort

Topic: automata   Node: ee236a73993f

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87684, changing a sliding table one entry at a time in the three timer construction.

Between two permutations of N slots whose individual positions differ by at most 20 there is a path of N² adjacent transpositions or idle steps, always staying within 20 slots of each target.
-/

namespace GateWidth.Fold

/-- Slots below i already contain their target labels. Spend one step either
marking slot i finished, or moving its intended occupant one place to the left.
Reserve N steps per later slot and one step per position up through the current
occupant's slot. -/
private lemma boundedSortStep {N i t : ℕ} {P Q : ℕ → ℕ}
    (hP : Set.BijOn P (Set.Iio N) (Set.Iio N))
    (hQ : Set.BijOn Q (Set.Iio N) (Set.Iio N))
    (near : ∀ z, z < N → Nat.dist (P z) (Q z) ≤ 20)
    (hi : i < N)
    (fixed : ∀ z, z < N → Q z < i → P z = Q z)
    (fuel : ∀ z, z < N → Q z = i → (N - (i+1))*N + P z + 1 ≤ t+1) :
    ∃ (j : ℕ) (S : ℕ → ℕ),
      (S = P ∨ ∃ k, k+1 < N ∧ S = Equiv.swap k (k+1) ∘ P) ∧
      Set.BijOn S (Set.Iio N) (Set.Iio N) ∧
      (∀ z, z < N → Nat.dist (S z) (Q z) ≤ 20) ∧
      (∀ z, z < N → Q z < j → S z = Q z) ∧
      (∀ z, z < N → Q z = j → (N - (j+1))*N + S z + 1 ≤ t) := by
  obtain ⟨z, hz, qz⟩ := hQ.surjOn hi
  change z < N at hz
  have budget := fuel z hz qz
  by_cases placed : P z = i
  · refine ⟨i+1, P, Or.inl rfl, hP, near, ?_, ?_⟩
    · intro w hw qw
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ qw) with h | h
      · exact fixed w hw h
      · have wz := hQ.injOn hw hz (h.trans qz.symm)
        rw [wz, placed, qz]
    · intro w hw qw
      have pw : P w < N := hP.mapsTo hw
      have hq : Q w < N := hQ.mapsTo hw
      have rel : (N - (i+1+1))*N + N = (N - (i+1))*N := by
        rw [← Nat.succ_mul, show (N - (i+1+1)).succ = N - (i+1) by omega]
      omega
  have left : i < P z := by
    by_contra! bad
    have pz : P z < N := hP.mapsTo hz
    obtain ⟨w, hw, qw⟩ := hQ.surjOn pz
    have wz := hP.injOn hw hz ((fixed w hw (by omega)).trans qw)
    rw [wz] at qw
    omega
  let k := P z - 1
  have pz : P z = k+1 := by unfold k; omega
  have kn : k+1 < N := pz ▸ (show P z < N from hP.mapsTo hz)
  have ki : i ≤ k := by omega
  refine ⟨i, Equiv.swap k (k+1) ∘ P, Or.inr ⟨k, kn, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact (Equiv.bijOn_swap (s := Set.Iio N) (show k < N by omega) kn).comp hP
  · intro w hw
    have dw := near w hw
    have dz := near z hz
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with hwk hwk'
    · have gt : i < Q w := by
        by_contra! le
        rcases lt_or_eq_of_le le with lt | eq
        · have := fixed w hw lt
          omega
        · have wz := hQ.injOn hw hz (eq.trans qz.symm)
          rw [wz] at hwk
          omega
      unfold Nat.dist at dw dz ⊢
      omega
    · have wz := hP.injOn hw hz (hwk'.trans pz.symm)
      rw [wz]
      unfold Nat.dist at dz ⊢
      omega
    · exact dw
  · intro w hw qw
    rw [Function.comp_apply, fixed w hw qw, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · intro w hw qw
    have wz := hQ.injOn hw hz (qw.trans qz.symm)
    rw [wz, Function.comp_apply, pz, Equiv.swap_apply_right]
    omega

end GateWidth.Fold

open GateWidth.Fold in

theorem op_3013_bounded_adjacent_sort (N : ℕ) (P Q : ℕ → ℕ)
    (hP : Set.BijOn P (Set.Iio N) (Set.Iio N))
    (hQ : Set.BijOn Q (Set.Iio N) (Set.Iio N))
    (near : ∀ z, z < N → Nat.dist (P z) (Q z) ≤ 20) :
    ∃ F : ℕ → ℕ → ℕ, F 0 = P ∧ (∀ z, z < N → F (N*N) z = Q z) ∧
      (∀ i, i ≤ N*N → Set.BijOn (F i) (Set.Iio N) (Set.Iio N) ∧
        ∀ z, z < N → Nat.dist (F i z) (Q z) ≤ 20) ∧
      (∀ i, i < N*N → F (i+1) = F i ∨
        ∃ k, k+1 < N ∧ F (i+1) = Equiv.swap k (k+1) ∘ F i) := by
  have run (t i : ℕ) (P : ℕ → ℕ) (hP : Set.BijOn P (Set.Iio N) (Set.Iio N))
      (near : ∀ z, z < N → Nat.dist (P z) (Q z) ≤ 20)
      (fixed : ∀ z, z < N → Q z < i → P z = Q z)
      (fuel : ∀ z, z < N → Q z = i → (N - (i+1))*N + P z + 1 ≤ t) :
      ∃ F : ℕ → ℕ → ℕ, F 0 = P ∧ (∀ z, z < N → F t z = Q z) ∧
        (∀ i, i ≤ t → Set.BijOn (F i) (Set.Iio N) (Set.Iio N) ∧
          ∀ z, z < N → Nat.dist (F i z) (Q z) ≤ 20) ∧
        (∀ i, i < t → F (i+1) = F i ∨
          ∃ k, k+1 < N ∧ F (i+1) = Equiv.swap k (k+1) ∘ F i) := by
    induction t generalizing P i with
    | zero =>
      have done : N ≤ i := by
        by_contra! hi
        obtain ⟨z, hz, qz⟩ := hQ.surjOn hi
        have := fuel z hz qz
        omega
      exact ⟨fun _ => P, rfl, fun z hz => fixed z hz (lt_of_lt_of_le (hQ.mapsTo hz) done),
        fun _ _ => ⟨hP, near⟩, fun _ _ => Or.inl rfl⟩
    | succ t ih =>
      by_cases hi : i < N
      · obtain ⟨j, S, step, hS, near', fixed', fuel'⟩ :=
          boundedSortStep hP hQ near hi fixed fuel
        obtain ⟨F, start, finish, good, moves⟩ := ih j S hS near' fixed' fuel'
        refine ⟨fun b => Nat.casesOn (motive := fun _ => ℕ → ℕ) b P F, rfl, finish, ?_, ?_⟩
        · rintro (_ | b) hb
          · exact ⟨hP, near⟩
          · exact good b (Nat.le_of_succ_le_succ hb)
        · rintro (_ | b) hb
          · change F 0 = P ∨ ∃ k, k+1 < N ∧ F 0 = Equiv.swap k (k+1) ∘ P
            rw [start]
            exact step
          · exact moves b (Nat.lt_of_succ_lt_succ hb)
      · exact ⟨fun _ => P, rfl, fun z hz => fixed z hz (lt_of_lt_of_le (hQ.mapsTo hz) (le_of_not_gt hi)),
          fun _ _ => ⟨hP, near⟩, fun _ _ => Or.inl rfl⟩
  refine run (N*N) 0 P hP near (by intros; omega) ?_
  intro z hz _
  have pz : P z < N := hP.mapsTo hz
  have rel : (N - (0+1))*N + N = N*N := by
    rw [← Nat.succ_mul, show (N - (0+1)).succ = N by omega]
  omega
