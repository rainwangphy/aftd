import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_high_record_all_positive_rises_witnessed

Topic: combinatorics   Node: 3b5ff1f14289

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, Sections 5 and 7. This strengthens suffix witness programming by also constraining every rise in the preparatory prefix.

For every nonnegative integer k there is a finite integer sign walk starting at zero, staying at or above minus one and reaching height k+1 for the first time at the final vertex. Every upward step departing from a strictly positive height is witnessed.
-/

def recaman_high_record_all_positive_rises_witnessed_up_to (N : ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ t, t < N → v (t+1) = v t + 1 ∨ v (t+1) = v t - 1

def recaman_high_record_all_positive_rises_witnessed_cumul (N : ℕ) (v A : ℕ → ℤ) : Prop :=
  A 0 = 0 ∧ ∀ t, t < N → A (t+1) = A t + v t

def recaman_high_record_all_positive_rises_witnessed_high (k N : ℕ) (v A : ℕ → ℤ) : Prop :=
  recaman_high_record_all_positive_rises_witnessed_up_to N v ∧
  recaman_high_record_all_positive_rises_witnessed_cumul N v A ∧ v 0 = 0 ∧ v N = (k:ℤ)+1 ∧
  (∀ i, i ≤ N → -1 ≤ v i) ∧ (∀ t, t < N → v t ≤ (k:ℤ)) ∧
  ∀ t, t < N → 1 ≤ v t → v (t+1) = v t + 1 →
    ∃ s, s < t ∧ v t = v s + 1 ∧ A t - A s - ((t:ℤ)-(s:ℤ))*v s = -1

def recaman_high_record_all_positive_rises_witnessed_block (k N : ℕ) : ℕ := (N+1) * (k+1)

def recaman_high_record_all_positive_rises_witnessed_next_len (k N : ℕ) : ℕ :=
  2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + N

def recaman_high_record_all_positive_rises_witnessed_next_h (k N : ℕ) (v : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    then -((i % 2 : ℕ) : ℤ)
    else 1 + v (i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1))

def recaman_high_record_all_positive_rises_witnessed_next_a (k N : ℕ) (A : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    then -((i / 2 : ℕ) : ℤ)
    else -((recaman_high_record_all_positive_rises_witnessed_block k N : ℕ) : ℤ) +
      ((i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) : ℕ) : ℤ) +
      A (i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1))

lemma recaman_high_record_all_positive_rises_witnessed_next_h_le {k N : ℕ} (v : ℕ → ℤ) {i : ℕ}
    (h : i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N) :
    recaman_high_record_all_positive_rises_witnessed_next_h k N v i = -((i % 2 : ℕ) : ℤ) := by
  simp only [recaman_high_record_all_positive_rises_witnessed_next_h, if_pos h]

lemma recaman_high_record_all_positive_rises_witnessed_next_h_gt {k N : ℕ} (v : ℕ → ℤ) {i : ℕ}
    (h : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < i) :
    recaman_high_record_all_positive_rises_witnessed_next_h k N v i =
      1 + v (i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1)) := by
  have h' : ¬ i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
  simp only [recaman_high_record_all_positive_rises_witnessed_next_h]
  exact if_neg h'

lemma recaman_high_record_all_positive_rises_witnessed_next_a_le {k N : ℕ} (A : ℕ → ℤ) {i : ℕ}
    (h : i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N) :
    recaman_high_record_all_positive_rises_witnessed_next_a k N A i = -((i / 2 : ℕ) : ℤ) := by
  simp only [recaman_high_record_all_positive_rises_witnessed_next_a, if_pos h]

lemma recaman_high_record_all_positive_rises_witnessed_next_a_gt {k N : ℕ} (A : ℕ → ℤ) {i : ℕ}
    (h : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < i) :
    recaman_high_record_all_positive_rises_witnessed_next_a k N A i =
      -((recaman_high_record_all_positive_rises_witnessed_block k N : ℕ) : ℤ) +
      ((i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) : ℕ) : ℤ) +
      A (i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1)) := by
  have h' : ¬ i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
  simp only [recaman_high_record_all_positive_rises_witnessed_next_a]
  exact if_neg h'

lemma recaman_high_record_all_positive_rises_witnessed_cumul_bound {k N : ℕ} {v A : ℕ → ℤ}
    (hc : recaman_high_record_all_positive_rises_witnessed_cumul N v A)
    (hv1 : ∀ i, i < N → (-1:ℤ) ≤ v i) (hv2 : ∀ i, i < N → v i ≤ (k:ℤ)) :
    ∀ n, n ≤ N → 0 ≤ A n + (n:ℤ) ∧ A n + (n:ℤ) ≤ (n:ℤ) * ((k:ℤ)+1) := by
  obtain ⟨hA0, hArec⟩ := hc
  intro n
  induction n with
  | zero => intro _; simp [hA0]
  | succ m ih =>
    intro hm
    have hmN : m < N := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hrec := hArec m hmN
    constructor
    · have hv := hv1 m hmN
      rw [hrec]
      push_cast
      omega
    · have hv := hv2 m hmN
      rw [hrec]
      push_cast
      nlinarith

lemma recaman_high_record_all_positive_rises_witnessed_base :
    recaman_high_record_all_positive_rises_witnessed_high 0 1 (fun i => (i:ℤ)) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    left
    simp
  · refine ⟨rfl, ?_⟩
    intro t ht
    have h0 : t = 0 := by omega
    subst h0
    simp
  · rfl
  · norm_num
  · intro i hi
    simp
  · intro t ht
    simp
    omega
  · intro t ht h1 h2
    simp at h1
    omega

set_option maxHeartbeats 1000000 in
lemma recaman_high_record_all_positive_rises_witnessed_step (k N : ℕ) (v A : ℕ → ℤ)
    (h : recaman_high_record_all_positive_rises_witnessed_high k N v A) :
    recaman_high_record_all_positive_rises_witnessed_high (k+1)
      (recaman_high_record_all_positive_rises_witnessed_next_len k N)
      (recaman_high_record_all_positive_rises_witnessed_next_h k N v)
      (recaman_high_record_all_positive_rises_witnessed_next_a k N A) := by
  obtain ⟨hwalk, hcum, hv0, hvN, hlow, hhigh, hwit⟩ := h
  obtain ⟨hA0, hArec⟩ := hcum
  have hcum' : recaman_high_record_all_positive_rises_witnessed_cumul N v A := ⟨hA0, hArec⟩
  have hlow' : ∀ i, i < N → (-1:ℤ) ≤ v i := fun i hi => hlow i (le_of_lt hi)
  have hNN : recaman_high_record_all_positive_rises_witnessed_next_len k N =
      2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + N := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hNN] at ht
    by_cases h1 : t + 1 ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    · have h2 : t ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
      rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v h1,
        recaman_high_record_all_positive_rises_witnessed_next_h_le v h2]
      rcases Nat.mod_two_eq_zero_or_one t with hh | hh
      · have hh' : (t+1) % 2 = 1 := by omega
        right; rw [hh, hh']; norm_num
      · have hh' : (t+1) % 2 = 0 := by omega
        left; rw [hh, hh']; norm_num
    · by_cases h2 : t ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
      · have htB : t = 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
        subst htB
        rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v (le_refl _),
          recaman_high_record_all_positive_rises_witnessed_next_h_gt v (by omega)]
        have hmod : (2 * recaman_high_record_all_positive_rises_witnessed_block k N) % 2 = 0 := by omega
        rw [hmod]
        have hsub : 2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 -
            (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) = 0 := Nat.sub_self _
        rw [hsub, hv0]
        left
        norm_num
      · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t := by omega
        have h2' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t + 1 := by omega
        rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v h1',
          recaman_high_record_all_positive_rises_witnessed_next_h_gt v h2']
        have hjN : t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) < N := by omega
        have he : t + 1 - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) =
            t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) + 1 := by omega
        rw [he]
        rcases hwalk _ hjN with hh | hh
        · left; rw [hh]; ring
        · right; rw [hh]; ring
  · refine ⟨?_, ?_⟩
    · rw [recaman_high_record_all_positive_rises_witnessed_next_a_le A (Nat.zero_le _)]
      norm_num
    · intro t ht
      rw [hNN] at ht
      by_cases h1 : t + 1 ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
      · have h2 : t ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
        rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v h2,
          recaman_high_record_all_positive_rises_witnessed_next_a_le A h1,
          recaman_high_record_all_positive_rises_witnessed_next_a_le A h2]
        rcases Nat.mod_two_eq_zero_or_one t with hh | hh
        · have hh' : (t+1)/2 = t/2 := by omega
          rw [hh, hh']; push_cast; ring
        · have hh' : (t+1)/2 = t/2 + 1 := by omega
          rw [hh, hh']; push_cast; ring
      · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t + 1 := by omega
        by_cases htB : t = 2 * recaman_high_record_all_positive_rises_witnessed_block k N
        · subst htB
          rw [recaman_high_record_all_positive_rises_witnessed_next_a_gt A h1',
            recaman_high_record_all_positive_rises_witnessed_next_a_le A (le_refl _),
            recaman_high_record_all_positive_rises_witnessed_next_h_le v (le_refl _)]
          have hmod : (2 * recaman_high_record_all_positive_rises_witnessed_block k N) % 2 = 0 := by omega
          have hdiv : (2 * recaman_high_record_all_positive_rises_witnessed_block k N) / 2 =
              recaman_high_record_all_positive_rises_witnessed_block k N := by omega
          rw [hmod, hdiv]
          simp [hA0]
        · have h2' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t := by omega
          rw [recaman_high_record_all_positive_rises_witnessed_next_a_gt A h1',
            recaman_high_record_all_positive_rises_witnessed_next_a_gt A h2',
            recaman_high_record_all_positive_rises_witnessed_next_h_gt v h2']
          have he : t + 1 - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) =
              t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) + 1 := by omega
          rw [he]
          have hjN : t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) < N := by omega
          rw [hArec _ hjN]
          push_cast
          ring
  · rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v (Nat.zero_le _)]
    norm_num
  · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N <
        recaman_high_record_all_positive_rises_witnessed_next_len k N := by
      rw [recaman_high_record_all_positive_rises_witnessed_next_len]; omega
    rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v h1']
    have he : recaman_high_record_all_positive_rises_witnessed_next_len k N -
        (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) = N := by
      rw [recaman_high_record_all_positive_rises_witnessed_next_len]; omega
    rw [he, hvN]
    push_cast
    ring
  · intro i hi
    by_cases h1 : i ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    · rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v h1]
      have h2 : ((i % 2 : ℕ) : ℤ) ≤ 1 := by
        have := Nat.mod_lt i (by norm_num : 0 < 2)
        omega
      linarith
    · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < i := by omega
      rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v h1']
      have h2 : i - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) ≤ N := by
        rw [hNN] at hi
        omega
      have := hlow _ h2
      linarith
  · intro t ht
    rw [hNN] at ht
    by_cases h1 : t ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    · rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v h1]
      have h2 : (0:ℤ) ≤ ((t % 2 : ℕ) : ℤ) := by positivity
      have hk : (0:ℤ) ≤ (k:ℤ)+1 := by positivity
      linarith
    · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t := by omega
      rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v h1']
      have h2 : t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) < N := by omega
      have := hhigh _ h2
      push_cast
      linarith
  · intro t ht hpos hup
    rw [hNN] at ht
    by_cases hle : t ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N
    · rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v hle] at hpos
      have h2 : ((t % 2 : ℕ) : ℤ) ≤ 1 := by
        have := Nat.mod_lt t (by norm_num : 0 < 2)
        omega
      linarith
    · have h1' : 2 * recaman_high_record_all_positive_rises_witnessed_block k N < t := by omega
      set j : ℕ := t - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) with hjdef
      have hjN : j < N := by omega
      have htj : t = 2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + j := by omega
      have hvt : recaman_high_record_all_positive_rises_witnessed_next_h k N v t = 1 + v j := by
        rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v h1']
      have he1 : t + 1 - (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) = j + 1 := by
        omega
      have hvt1 : recaman_high_record_all_positive_rises_witnessed_next_h k N v (t+1) = 1 + v (j+1) := by
        rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v (by omega), he1]
      have hAt : recaman_high_record_all_positive_rises_witnessed_next_a k N A t =
          -((recaman_high_record_all_positive_rises_witnessed_block k N : ℕ) : ℤ) + (j:ℤ) + A j := by
        rw [recaman_high_record_all_positive_rises_witnessed_next_a_gt A h1']
      rw [hvt] at hpos
      rw [hvt, hvt1] at hup
      have hupj : v (j+1) = v j + 1 := by omega
      have hvjn : 0 ≤ v j := by omega
      by_cases hvj0 : v j = 0
      · obtain ⟨hD0, hDle⟩ :=
          recaman_high_record_all_positive_rises_witnessed_cumul_bound hcum' hlow' hhigh j (le_of_lt hjN)
        have hDle' : (A j + (j:ℤ)).toNat ≤ j * (k+1) := by
          have hcast : ((A j + (j:ℤ)).toNat : ℤ) = A j + (j:ℤ) := Int.toNat_of_nonneg hD0
          have h2 : ((j * (k+1) : ℕ) : ℤ) = (j:ℤ) * ((k:ℤ)+1) := by push_cast; ring
          have h3 : ((A j + (j:ℤ)).toNat : ℤ) ≤ ((j * (k+1) : ℕ) : ℤ) := by rw [hcast, h2]; exact hDle
          exact_mod_cast h3
        have hDB : (A j + (j:ℤ)).toNat + 1 ≤
            recaman_high_record_all_positive_rises_witnessed_block k N := by
          have hk1 : 1 ≤ k+1 := Nat.succ_le_succ (Nat.zero_le k)
          have h1 : (A j + (j:ℤ)).toNat + 1 ≤ j*(k+1) + (k+1) := by omega
          have h2 : j*(k+1) + (k+1) = (j+1)*(k+1) := by ring
          have h3 : (j+1)*(k+1) ≤ N*(k+1) := Nat.mul_le_mul_right _ (by omega)
          have h4 : N*(k+1) ≤ (N+1)*(k+1) := Nat.mul_le_mul_right _ (by omega)
          have h5 : recaman_high_record_all_positive_rises_witnessed_block k N = (N+1)*(k+1) := rfl
          omega
        set j0 : ℕ := recaman_high_record_all_positive_rises_witnessed_block k N -
          (A j + (j:ℤ)).toNat - 1 with hj0def
        have hj0rel : (j0:ℤ) = (recaman_high_record_all_positive_rises_witnessed_block k N : ℤ) -
            ((A j + (j:ℤ)).toNat : ℤ) - 1 := by omega
        have hDcast : ((A j + (j:ℤ)).toNat : ℤ) = A j + (j:ℤ) := Int.toNat_of_nonneg hD0
        have hs2 : 2*j0 ≤ 2 * recaman_high_record_all_positive_rises_witnessed_block k N := by omega
        have hvs : recaman_high_record_all_positive_rises_witnessed_next_h k N v (2*j0) = 0 := by
          rw [recaman_high_record_all_positive_rises_witnessed_next_h_le v hs2]
          have h2 : (2*j0) % 2 = 0 := by omega
          rw [h2]
          norm_num
        have hAs : recaman_high_record_all_positive_rises_witnessed_next_a k N A (2*j0) = -(j0:ℤ) := by
          rw [recaman_high_record_all_positive_rises_witnessed_next_a_le A hs2]
          have h2 : (2*j0)/2 = j0 := by omega
          rw [h2]
        refine ⟨2*j0, by omega, ?_, ?_⟩
        · rw [hvs, hvt, hvj0]; norm_num
        · rw [hAt, hAs, hvs]
          rw [hDcast] at hj0rel
          rw [hj0rel]
          ring
      · have hvj1 : 1 ≤ v j := by omega
        obtain ⟨s0, hs0lt, hs0eq, hs0ar⟩ := hwit j hjN hvj1 hupj
        have hs0j : s0 ≤ j := by omega
        have he0 : 2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + s0 -
            (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1) = s0 := by omega
        have hvs0 : recaman_high_record_all_positive_rises_witnessed_next_h k N v
            (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + s0) = 1 + v s0 := by
          rw [recaman_high_record_all_positive_rises_witnessed_next_h_gt v (by omega), he0]
        have hAs0 : recaman_high_record_all_positive_rises_witnessed_next_a k N A
            (2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + s0) =
            -((recaman_high_record_all_positive_rises_witnessed_block k N : ℕ) : ℤ) + (s0:ℤ) + A s0 := by
          rw [recaman_high_record_all_positive_rises_witnessed_next_a_gt A (by omega), he0]
        refine ⟨2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + s0, by omega, ?_, ?_⟩
        · rw [hvs0, hvt]
          omega
        · rw [hAt, hAs0, hvs0]
          have ht' : (t:ℤ) = 2*(recaman_high_record_all_positive_rises_witnessed_block k N : ℤ) + 1 + (j:ℤ) := by
            omega
          have hs' : ((2 * recaman_high_record_all_positive_rises_witnessed_block k N + 1 + s0 : ℕ) : ℤ) =
              2*(recaman_high_record_all_positive_rises_witnessed_block k N:ℤ) + 1 + (s0:ℤ) := by
            push_cast; ring
          rw [ht', hs']
          nlinarith [hs0ar]

lemma recaman_high_record_all_positive_rises_witnessed_exists :
    ∀ k : ℕ, ∃ (N : ℕ) (v A : ℕ → ℤ), recaman_high_record_all_positive_rises_witnessed_high k N v A := by
  intro k
  induction k with
  | zero => exact ⟨1, fun i => (i:ℤ), fun _ => 0, recaman_high_record_all_positive_rises_witnessed_base⟩
  | succ k ih =>
    obtain ⟨N, v, A, h⟩ := ih
    exact ⟨_, _, _, recaman_high_record_all_positive_rises_witnessed_step k N v A h⟩

lemma recaman_high_record_all_positive_rises_witnessed_mem_iff {N : ℕ} (u : Fin (N+1) → ℤ) (t : Fin N) :
    t ∈ finite_walk_witnessed_up_steps u ↔ (u t.succ = u t.castSucc + 1 ∧ ∃ s, finite_walk_witness u s t) := by
  simp [finite_walk_witnessed_up_steps]

theorem recaman_high_record_all_positive_rises_witnessed (k : Nat) :
    ∃ (N : Nat) (u : Fin (N+1) → Int),finite_walk N u ∧ u 0=0 ∧
      u (Fin.last N)=(k:Int)+1 ∧ (∀ i, -1≤u i) ∧
      (∀ t : Fin N, u t.castSucc≤(k:Int)) ∧
      ∀ t : Fin N,1≤u t.castSucc → u t.succ=u t.castSucc+1 → t∈finite_walk_witnessed_up_steps u := by
  obtain ⟨N, v, A, hwalk, hcum, hv0, hvN, hlow, hhigh, hwit⟩ :=
    recaman_high_record_all_positive_rises_witnessed_exists k
  obtain ⟨hA0, hArec⟩ := hcum
  refine ⟨N, fun i => v i.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := hwalk t.val t.isLt
    have h1 : (fun i : Fin (N+1) => v i.val) t.succ = v (t.val + 1) := by simp
    have h2 : (fun i : Fin (N+1) => v i.val) t.castSucc = v t.val := by simp
    rw [h1, h2]
    exact h
  · simp [hv0]
  · show v (Fin.last N).val = (k:ℤ)+1
    rw [Fin.val_last]
    exact hvN
  · intro i
    have h : i.val ≤ N := by have := i.isLt; omega
    exact hlow i.val h
  · intro t
    have h : (fun i : Fin (N+1) => v i.val) t.castSucc = v t.val := by simp
    rw [h]
    exact hhigh t.val t.isLt
  · intro t ht1 ht2
    set u : Fin (N+1) → ℤ := fun i => v i.val with hu
    have ht1' : 1 ≤ v t.val := by
      have h : u t.castSucc = v t.val := by simp [u]
      rwa [h] at ht1
    have ht2' : v (t.val + 1) = v t.val + 1 := by
      have h1 : u t.succ = v (t.val+1) := by simp [u]
      have h2 : u t.castSucc = v t.val := by simp [u]
      rw [h1, h2] at ht2
      exact ht2
    obtain ⟨s, hst, hveq, hare⟩ := hwit t.val t.isLt ht1' ht2'
    set Af : Fin (N+1) → ℤ := fun i => A i.val with hAf
    have hAfrec : ∀ i : Fin N, Af i.succ = Af i.castSucc + u i.castSucc := by
      intro i
      have hrec := hArec i.val i.isLt
      show A i.succ.val = A i.castSucc.val + v i.castSucc.val
      exact hrec
    let sFin : Fin (N+1) := ⟨s, by omega⟩
    have hw : finite_walk_witness u sFin t := by
      rw [recaman_witness_of_cumulative_areas u Af hAfrec sFin t]
      refine ⟨?_, ?_, ?_⟩
      · show s < t.val
        exact hst
      · show u t.castSucc = u sFin + 1
        show v t.val = v s + 1
        exact hveq
      · show Af t.castSucc - Af sFin - ((t.val:ℤ) - (sFin.val:ℤ)) * u sFin = -1
        show A t.val - A s - ((t.val:ℤ) - (s:ℤ)) * v s = -1
        exact hare
    exact (recaman_high_record_all_positive_rises_witnessed_mem_iff u t).mpr ⟨ht2, sFin, hw⟩
