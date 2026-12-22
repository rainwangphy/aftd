import AFTD.Prelude

/-!
# condorcet_rank_window_spacing

Topic: social_choice   Node: 6c336de96d94

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For N trial windows and D levels, bounded integer heights admit separated choices of boundary and folding thresholds. Height zero is zero. Each positive level admits N disjoint boundary neighborhoods of radius b and N disjoint folding intervals from z to twice z. A folded value at level j plus 8b stays below all level j+1 boundaries.
-/

set_option maxHeartbeats 1600000

theorem condorcet_rank_window_spacing (N D : ℕ) :
    ∃ (b P : ℕ) (w z : ℕ → Fin N → ℕ),
      0 < b ∧ P = 4*b*b ∧
      (∀ i, w 0 i = 0 ∧ z 0 i = 0) ∧
      (∀ j ≤ D, ∀ i, w j i ≤ P) ∧
      (∀ j, 0 < j → ∀ i l : Fin N, i < l →
        w j i + b < w j l - b ∧ 2*z j i < z j l) ∧
      (∀ j < D, ∀ i k l, (j = 0 ∨ w j i + b ≤ z j k) ∧ z j k + 8*b < w (j+1) l) := by
  let v (a : ℕ) : ℕ → ℕ := Nat.rec a (fun _ t => 2*t+1)
  have step (a i : ℕ) : v a (i+1) = 2*v a i + 1 := rfl
  have mono (a : ℕ) : StrictMono (v a) :=
    strictMono_nat_of_lt_succ (fun i => by rw [step]; omega)
  let c (a : ℕ) := a + 3*N + 1
  let u : ℕ → ℕ := Nat.rec 0 (fun _ t => v (c t) N + 9)
  have grow (j : ℕ) : u (j+1) = v (c (u j)) N + 9 := rfl
  have large (j : ℕ) : u j + 3*N + 1 ≤ v (c (u j)) N :=
    (mono (c (u j))).monotone (Nat.zero_le N)
  have um : StrictMono u := strictMono_nat_of_lt_succ fun j => by
    rw [grow]
    have := large j
    omega
  let W (j : ℕ) (i : Fin N) := if j=0 then 0 else u j + 3*i.val
  let Z (j : ℕ) (i : Fin N) := if j=0 then 0 else v (c (u j)) i.val
  let b := u D + 3*N + 1
  have hb : 0 < b := by unfold b; omega
  let w (j : ℕ) (i : Fin N) := W j i * b
  let z (j : ℕ) (i : Fin N) := Z j i * b
  refine ⟨b,4*b*b,w,z,hb,rfl,?_,?_,?_,?_⟩
  · simp [w,z,W,Z]
  · intro j hj i
    have := um.monotone hj
    apply Nat.mul_le_mul_right
    unfold W b
    split <;> omega
  · intro j hj i l hil
    have e : W j i + 2 < W j l := by
      simp only [W, if_neg (by omega : j ≠ 0)]
      omega
    have f : 2*Z j i < Z j l := by
      simp only [Z, if_neg (by omega : j ≠ 0)]
      have := (mono (c (u j))).monotone (show i.val+1 ≤ l.val from hil)
      rw [step] at this
      omega
    constructor
    · have hh := Nat.mul_lt_mul_of_pos_right e hb
      rw [Nat.add_mul] at hh
      unfold w
      omega
    · unfold z
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right f hb
  · intro j hj i k l
    constructor
    · by_cases h : j = 0
      · exact Or.inl h
      right
      have he : W j i + 1 ≤ Z j k := by
        simp only [W,Z,if_neg h]
        have h1 : u j + 3*N + 1 ≤ v (c (u j)) k.val :=
          (mono (c (u j))).monotone (Nat.zero_le k.val)
        omega
      simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right b he
    · have f : Z j k + 8 < W (j+1) l := by
        simp only [W,Z,if_neg (by omega : j+1 ≠ 0),grow]
        have := mono (c (u j)) k.isLt
        split <;> omega
      exact (by simpa only [Nat.add_mul] using Nat.mul_lt_mul_of_pos_right f hb)
