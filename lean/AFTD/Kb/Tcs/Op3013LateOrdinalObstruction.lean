import AFTD.Prelude

/-!
# op_3013_late_ordinal_obstruction

Topic: automata   Node: 5be3f709c9ce

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Timing obstruction for the late-marker step of the linear-width campaign. Experiments 85690 and 85699 using dfa_late_gate.

For 1≤k≤s/4 put M=480s, E=160s and e=125s. Use hits at 311s and 593s and k hits spaced two apart starting at each of 419s, 511s and 556s. For every target hit t≥M+e−E and J=t−e, t is outside the first k hits from J. For p among those first k, the initial gap is at least 4s and p+M−J is a miss. Even after a jump of length δ within k of M−J, t is outside the first k hits from p+δ. When p is the very first hit, a jump that does not overshoot meets two successive waits of equal parity, the second ending at t. This concerns restricted timings only.
-/

namespace GateWidth.Clusters

/-- Three clusters with spacing two, flanked by single hits. -/
def hit (s k i : ℕ) : Prop :=
  i=311*s ∨ i=593*s ∨ ∃ j < k, i=419*s+2*j ∨ i=511*s+2*j ∨ i=556*s+2*j

def first (f : ℕ → Prop) (a b : ℕ) :=
  a ≤ b ∧ f b ∧ ∀ i, a ≤ i → i < b → ¬f i

/-- A necessary condition for b to be one of the first k hits from a. -/
def early (f : ℕ → Prop) (k a b : ℕ) :=
  a ≤ b ∧ f b ∧ ¬∃ c, a ≤ c ∧ c+2*k ≤ b ∧ ∀ j < k, f (c+2*j)

lemma locate {s k a b c : ℕ} (h : early (hit s k) k a b)
    (ac : a ≤ c) (prior : ∀ i, a ≤ i → i < c → ¬hit s k i)
    (group : ∀ j < k, hit s k (c+2*j)) : c ≤ b ∧ b < c+2*k := by
  have ab := h.1
  constructor
  · exact le_of_not_gt fun lt => prior b ab lt h.2.1
  exact lt_of_not_ge fun le => h.2.2 ⟨c,ac,le,group⟩

end GateWidth.Clusters

set_option maxHeartbeats 2500000

open GateWidth.Clusters in
theorem op_3013_late_ordinal_obstruction (s k : ℕ) (hk : 0 < k) (hs : 4*k ≤ s)
    (t : ℕ) (late : 445*s ≤ t) (target : hit s k t) :
    let J := t-125*s
    let z := 605*s-t
    let F := hit s k
    ¬early F k J t ∧
    (∀ p, early F k J p → J+4*s ≤ p ∧ ¬F (p+z) ∧
      ∀ δ, z ≤ δ+k → δ ≤ z+k → ¬early F k (p+δ) t) ∧
    (∀ p, first F J p → ∀ δ, z ≤ δ+k → δ ≤ z+k →
      t < p+δ ∨ ∃ q, first F (p+δ) q ∧ first F (q+δ) t ∧
        (q-(p+δ))%2=(t-(q+δ))%2) := by
  dsimp only
  have left (j : ℕ) (a : j < k) : hit s k (419*s+2*j) :=
    Or.inr (Or.inr ⟨j,a,Or.inl rfl⟩)
  have mid (j : ℕ) (a : j < k) : hit s k (511*s+2*j) :=
    Or.inr (Or.inr ⟨j,a,Or.inr (Or.inl rfl)⟩)
  have right (j : ℕ) (a : j < k) : hit s k (556*s+2*j) :=
    Or.inr (Or.inr ⟨j,a,Or.inr (Or.inr rfl)⟩)
  have quiet (i : ℕ) (a : 311*s < i) (b : i < 419*s) : ¬hit s k i := by
    rintro (eq|eq|⟨j,hj,eq|eq|eq⟩) <;> omega
  have quiet' (i : ℕ) (a : 419*s+2*k ≤ i) (b : i < 511*s) : ¬hit s k i := by
    rintro (eq|eq|⟨j,hj,eq|eq|eq⟩) <;> omega
  have quiet'' (i : ℕ) (a : 511*s+2*k ≤ i) (b : i < 556*s) : ¬hit s k i := by
    rintro (eq|eq|⟨j,hj,eq|eq|eq⟩) <;> omega
  have earlySide : 511*s ≤ t ∧ t < 511*s+2*k ∨ 556*s ≤ t ∧ t < 556*s+2*k ∨ t=593*s := by
    rcases target with eq|eq|⟨j,hj,eq|eq|eq⟩ <;> omega
  rcases earlySide with a|b|c
  · refine ⟨fun h => h.2.2 ⟨419*s,by omega,by omega,left⟩,?_,?_⟩
    · intro p hp
      have := locate hp (by omega : t-125*s ≤ 419*s)
        (fun i l h => quiet i (by omega) h) left
      exact ⟨by omega,quiet'' _ (by omega) (by omega),fun δ lo hi bad => by have := bad.1; omega⟩
    intro p h δ lo hi
    have := h.1
    have : 419*s ≤ p := le_of_not_gt (fun lt => quiet p (by omega) lt h.2.1)
    left; omega
  · refine ⟨fun h => h.2.2 ⟨511*s,by omega,by omega,mid⟩,?_,?_⟩
    · intro p hp
      have := locate hp (by omega : t-125*s ≤ 511*s)
        (fun i l h => quiet' i (by omega) h) mid
      refine ⟨by omega,?_,fun δ lo hi bad => by have := bad.1; omega⟩
      rintro (eq|eq|⟨j,hj,eq|eq|eq⟩) <;> omega
    intro p h δ lo hi
    have := h.1
    have : 511*s ≤ p := le_of_not_gt (fun lt => quiet' p (by omega) lt h.2.1)
    left; omega
  refine ⟨fun h => h.2.2 ⟨511*s,by omega,by omega,mid⟩,?_,?_⟩
  · intro p hp
    have := locate hp (by omega : t-125*s ≤ 511*s)
      (fun i l h => quiet' i (by omega) h) mid
    exact ⟨by omega,quiet'' _ (by omega) (by omega),
      fun δ lo hi bad => bad.2.2 ⟨556*s,by omega,by omega,right⟩⟩
  intro p h δ lo hi
  have := h.1
  have pp : 511*s ≤ p := le_of_not_gt (fun lt => quiet' p (by omega) lt h.2.1)
  have pe : p ≤ 511*s := le_of_not_gt fun lt => h.2.2 _ (by omega) lt (by simpa using mid 0 hk)
  right
  refine ⟨556*s,⟨by omega,by simpa using right 0 hk,fun i l u => quiet'' i (by omega) u⟩,
    ⟨by omega,target,?_⟩,by omega⟩
  intro i l u
  rintro (eq|eq|⟨j,hj,eq|eq|eq⟩) <;> omega
