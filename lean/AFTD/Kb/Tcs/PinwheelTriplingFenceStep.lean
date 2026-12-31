import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTriplingBaseBound

/-!
# pinwheel_tripling_fence_step

Topic: combinatorics   Node: a5886d6b7dec

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

Suppose all runs of P have length at most L≥4. Write R and B for runs of lengths L and L−1. Suppose R.R and R.B.B.R are impossible with one unrestricted position per dot. For a second predicate Q suppose any two Q positions outside P are at least L+1 apart. Then the same three conclusions hold for Q with bound 3L.
-/

namespace WheelCap

def Left (P : ℕ → Prop) (L s : ℕ) : Prop :=
  Run P s (L-1) ∧ Run P (s+L) L

def Right (P : ℕ → Prop) (L s : ℕ) : Prop :=
  Run P s L ∧ Run P (s+L+1) (L-1)

lemma clash {P : ℕ → Prop} {L s u : ℕ} (h : Fence P L)
    (a : Right P L s) (b : Left P L u) (e : u = s+2*L+1) : False :=
  h.four s a.1 a.2 (by rw [←e]; exact b.1)
    (by rw [show s+3*L+1 = u+L by omega]; exact b.2)

def Spaced (P Q : ℕ → Prop) (L : ℕ) : Prop :=
  ∀ i j, i < j → Q i → ¬ P i → Q j → ¬ P j → i + (L+1) ≤ j

lemma splitRun {P Q : ℕ → Prop} {L s n : ℕ} (hl : 4 ≤ L)
    (h : Fence P L) (gap : Spaced P Q L) (a : Run Q s n) (hn : 3*L-1 ≤ n) :
    ∃ q, s ≤ q ∧ q < s+L ∧ s+n ≤ q+2*L+1 ∧
      Run P s (q-s) ∧ Run P (q+1) L ∧ Run P (q+L+2) (min L (s+n-(q+L+2))) := by
  have first : ∃ q, s ≤ q ∧ q < s+(L+1) ∧ ¬ P q := by
    by_contra! bad
    have := h.bound s (L+1) bad
    omega
  obtain ⟨q,qs,qe,bad⟩ := first
  have newQ := a q qs (by omega)
  have pre : Run P s (q-s) := by
    intro i is ie
    by_contra pi
    have := gap i q (by omega) (a i is (by omega)) pi newQ bad
    omega
  have mid : Run P (q+1) L := by
    intro i is ie
    by_contra pi
    have := gap q i (by omega) newQ bad (a i (by omega) (by omega)) pi
    omega
  have lt : q < s+L := by
    by_contra! ge
    exact h.two s (by rw [←show q-s = L by omega]; exact pre)
      (by rw [show s+L+1 = q+1 by omega]; exact mid)
  have nxt : ¬ P (q+L+1) := by
    intro ok
    have hh : Run P (q+1) (L+1) := by
      intro i is ie
      by_cases eq : i = q+L+1
      · exact eq.symm ▸ ok
      exact mid i is (by omega)
    have := h.bound _ _ hh
    omega
  have tail : Run P (q+L+2) (min L (s+n-(q+L+2))) := by
    intro i is ie
    by_contra pi
    have := gap (q+L+1) i (by omega) (a _ (by omega) (by omega)) nxt
      (a i (by omega) (by omega)) pi
    omega
  refine ⟨q,qs,lt,?_,pre,mid,tail⟩
  by_contra! large
  apply h.two (q+1) mid
  intro i is ie
  exact tail i (by omega) (by omega)

end WheelCap

theorem pinwheel_tripling_fence_step {P Q : ℕ → Prop} {L : ℕ}
    (hl : 4 ≤ L) (h : WheelCap.Fence P L) (gap : WheelCap.Spaced P Q L) :
    WheelCap.Fence Q (3*L) := by
  have shape (s n : ℕ) (a : WheelCap.Run Q s n) (hn : 3*L-1 ≤ n) :
      n ≤ 3*L ∧ (n = 3*L → WheelCap.Left P L s ∧ WheelCap.Right P L (s+L)) ∧
        (n = 3*L-1 → WheelCap.Left P L s ∨ WheelCap.Right P L (s+L-1)) := by
    obtain ⟨q,qs,qe,last,pre,mid,tail⟩ := WheelCap.splitRun hl h gap a hn
    have left (eq : q+1 = s+L) : WheelCap.Left P L s := by
      refine ⟨?_,?_⟩
      · rw [←show q-s = L-1 by omega]; exact pre
      · rw [←eq]; exact mid
    have right (eq : s+n = q+2*L+1) : WheelCap.Right P L (q+1) := by
      refine ⟨mid,?_⟩
      rw [show q+1+L+1 = q+L+2 by omega, ←show min L (s+n-(q+L+2)) = L-1 by omega]
      exact tail
    refine ⟨by omega,?_,?_⟩
    · intro eq
      refine ⟨left (by omega),?_⟩
      rw [←show q+1 = s+L by omega]
      exact right (by omega)
    · intro eq
      by_cases e : q+1 = s+L
      · exact Or.inl (left e)
      right
      rw [←show q+1 = s+L-1 by omega]
      exact right (by omega)
  have full (s) (a : WheelCap.Run Q s (3*L)) := (shape s _ a (by omega)).2.1 rfl
  have near (s) (a : WheelCap.Run Q s (3*L-1)) := (shape s _ a le_rfl).2.2 rfl
  constructor
  · intro s n a
    by_cases hn : 3*L-1 ≤ n
    · exact (shape s n a hn).1
    omega
  · intro s a b
    exact WheelCap.clash h (full s a).2 (full _ b).1 (by omega)
  · intro s a b c d
    rcases near _ b with lb|rb
    · exact WheelCap.clash h (full s a).2 lb (by omega)
    rcases near _ c with lc|rc
    · exact WheelCap.clash h rb lc (by omega)
    exact WheelCap.clash h rc (full _ d).1 (by omega)
