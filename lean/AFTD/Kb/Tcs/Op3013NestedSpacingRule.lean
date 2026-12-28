import AFTD.Prelude

/-!
# op_3013_nested_spacing_rule

Topic: automata   Node: 8541b4419cef

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See backward.md and experiment 86329.

Write F for the next hit, P=F(A), J=240cb. If P≥A+4b, the excess e is between P−A+0.9J and P−A+J, and waits from P through P+2J are at most 4b, one of two lists of spacings realizes e exactly in a moving-launch clock. Take k of m ordinary spacings u after returning to the initial wait by a jump (m−k)u. Move the launch by h<u without changing the initial release. Only the lists (u,m)=(4b,60c) and (3b,80c) are needed. This is a timing result.
-/

namespace GateWidth.InsertWait
set_option maxHeartbeats 1200000

/-- A next occurrence map, extended beyond the portion of the word in use. -/
structure Next (F : ℕ → ℕ) : Prop where
  inc : Monotone F
  late : ∀ z, z ≤ F z
  fix : ∀ z, F (F z) = F z

def chain (F : ℕ → ℕ) (u : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k+1, z => F (chain F u k z+u)

def clock (F : ℕ → ℕ) (P u m k : ℕ) :=
  chain F u k (F (P+(m-k)*u))

def covers (F : ℕ → ℕ) (A e u m : ℕ) :=
  ∃ k ≤ m, ∃ h, h < u ∧ (k=m → h=0) ∧ A+h < F A ∧ F (A+h)=F A ∧
    clock F (F (A+h)) u m k = A+h+k*u+e

variable {F : ℕ → ℕ} {A P u m b c e : ℕ}

lemma ordered (h : Next F) (u k : ℕ) : Monotone (chain F u k) := by
  induction k with
  | zero => exact fun _ _ a => a
  | succ k ih => exact fun _ _ a => h.inc (Nat.add_le_add_right (ih a) _)

lemma grows (h : Next F) (u P : ℕ) : Monotone (fun k => chain F u k P) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (Nat.le_add_right _ u).trans (h.late _)

lemma insert (F : ℕ → ℕ) (u k P : ℕ) :
    chain F u (k+1) P = chain F u k (F (P+u)) := by
  induction k with
  | zero => rfl
  | succ k ih => change F (chain F u (k+1) P+u) = F (chain F u k (F (P+u))+u); rw [ih]

lemma rising (h : Next F) (P u m k : ℕ) (km : k < m) :
    clock F P u m k ≤ clock F P u m (k+1) := by
  unfold clock
  rw [insert]
  apply ordered h
  apply h.inc
  have id : (m-k)*u=(m-(k+1))*u+u := by
    rw [← Nat.succ_mul,show (m-(k+1)).succ=m-k by omega]
  have := h.late (P+(m-(k+1))*u)
  omega

lemma slide (h : Next F) (pos : 0 < u) (gap : A+u ≤ F A)
    (slow : A+e ≤ clock F (F A) u m 0)
    (fast : clock F (F A) u m m ≤ A+m*u+e) : covers F A e u m := by
  have descend (k : ℕ) (bd : k ≤ m) (hi : clock F (F A) u m k ≤ A+k*u+e) :
      covers F A e u m := by
    induction k with
    | zero =>
      refine ⟨0,bd,0,pos,fun _ => rfl,by omega,rfl,?_⟩
      simp only [Nat.zero_mul,Nat.add_zero] at hi ⊢
      omega
    | succ k ih =>
      by_cases lo : clock F (F A) u m k ≤ A+k*u+e
      · exact ih (by omega) lo
      have inc := rising h (F A) u m k bd
      by_cases eqn : clock F (F A) u m (k+1) = A+(k+1)*u+e
      · exact ⟨k+1,bd,0,pos,fun _ => rfl,by omega,rfl,eqn⟩
      rw [Nat.succ_mul k u] at hi eqn
      let r := clock F (F A) u m k - (A+k*u+e)
      have small : r < u := by unfold r; omega
      have eq : F (A+r)=F A := le_antisymm
        ((h.inc (show A+r ≤ F A by omega)).trans_eq (h.fix A))
        (h.inc (Nat.le_add_right _ _))
      refine ⟨k,by omega,r,small,by omega,by omega,eq,?_⟩
      rw [eq]
      unfold r
      omega
  exact descend m le_rfl fast

lemma cheap (h : Next F) (bp : 0 < b)
    (dense : ∀ z, P ≤ z → z ≤ P+480*(c*b) → F z ≤ z+4*b) :
    chain F (4*b) (60*c) P ≤ P+456*(c*b) ∨
    chain F (3*b) (80*c) P ≤ P+456*(c*b) := by
  have top (i : ℕ) (hi : i < 60*c) : i*b + b ≤ 60*(c*b) := by
    have t : i.succ*b ≤ 60*c*b := Nat.mul_le_mul_right b hi
    rwa [Nat.succ_mul i b, Nat.mul_assoc 60 c b] at t
  have low (i : ℕ) : P ≤ chain F (4*b) i P := grows h _ P (Nat.zero_le i)
  have bound (i : ℕ) (hi : i ≤ 60*c) : chain F (4*b) i P ≤ P+8*(i*b) := by
    induction i with
    | zero => simp [chain]
    | succ i ih =>
      have := top i hi
      have := ih (by omega)
      rw [chain,Nat.succ_mul i b]
      have := low i
      exact (dense _ (by omega) (by omega)).trans (by omega)
  have splitStep (i : ℕ) (hi : i ≤ 60*c) :
      ∃ k, chain F (3*b) k P ≤ chain F (4*b) i P ∧
        chain F (4*b) i P ≤ P+6*(i*b)+k*b := by
    induction i with
    | zero => exact ⟨0,le_rfl,by simp [chain]⟩
    | succ i ih =>
      obtain ⟨k,small,span⟩ := ih (by omega)
      have t := top i hi
      have bnd := bound i (by omega)
      have bot := low i
      let z := chain F (4*b) i P
      have lo : P ≤ z := bot
      have a : F (z+4*b) ≤ z+8*b :=
        (dense _ (by omega) (by unfold z; omega)).trans (by omega)
      by_cases long : F (z+4*b) ≤ z+7*b
      · refine ⟨k+1,h.inc (by omega : chain F (3*b) k P + 3*b ≤ z+4*b),?_⟩
        rw [chain,Nat.succ_mul i b,Nat.succ_mul k b]
        unfold z at long
        omega
      have near := dense (z+3*b) (by omega) (by unfold z; omega)
      have before : F (z+3*b)<z+4*b := by
        by_contra! bad
        have le := h.inc bad
        rw [h.fix] at le
        omega
      have lt : chain F (3*b) (k+1) P < z+4*b :=
        lt_of_le_of_lt (h.inc (Nat.add_le_add_right small _)) before
      have step : chain F (3*b) (k+2) P ≤ F (z+4*b) := by
        have le := h.inc (show chain F (3*b) (k+1) P+3*b ≤ F (z+4*b) by omega)
        rwa [h.fix] at le
      refine ⟨k+2,step,?_⟩
      rw [chain,Nat.succ_mul i b, Nat.add_mul k 2]
      unfold z at a
      omega
  have finish (i : ℕ) (hi : i ≤ 60*c) :
      chain F (4*b) (60*c) P + 8*(i*b) ≤ chain F (4*b) i P + 480*(c*b) := by
    induction hi using Nat.decreasingInduction with
    | self => rw [Nat.mul_assoc 60 c b]; omega
    | of_succ i hi ih =>
      have := low i
      have := top i hi
      have := bound i (by omega)
      rw [chain, Nat.succ_mul i b] at ih
      have := dense (chain F (4*b) i P+4*b) (by omega) (by omega)
      omega
  refine or_iff_not_imp_left.mpr ?_
  intro tooLong
  have post := finish (54*c) (by omega)
  have bd := bound (54*c) (by omega)
  obtain ⟨k,l,r⟩ := splitStep (54*c) (by omega)
  simp only [Nat.mul_assoc] at post bd r
  have high : (80*c)*b ≤ k*b := by rw [Nat.mul_assoc]; omega
  have kk : 80*c ≤ k := le_of_mul_le_mul_right high bp
  exact (grows h (3*b) P kk).trans (l.trans (by omega))
end GateWidth.InsertWait

open GateWidth.InsertWait in
theorem op_3013_nested_spacing_rule (F : ℕ → ℕ) (A e b c : ℕ) (h : Next F)
    (bp : 0 < b) (gap : A+4*b ≤ F A)
    (lo : F A+216*(c*b) ≤ A+e) (hi : A+e ≤ F A+240*(c*b))
    (dense : ∀ z, F A ≤ z → z ≤ F A+480*(c*b) → F z ≤ z+4*b) :
    covers F A e (4*b) (60*c) ∨ covers F A e (3*b) (80*c) := by
  have rules (m u : ℕ) (pos : 0<u) (sm : u ≤ 4*b) (eq : m*u=240*(c*b))
      (fast : chain F u m (F A) ≤ F A+456*(c*b)) : covers F A e u m := by
    apply slide h pos (by omega)
    · unfold clock
      rw [Nat.sub_zero,eq,chain]
      exact hi.trans (h.late _)
    · unfold clock
      rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero, h.fix]
      omega
  exact (cheap h bp dense).imp (rules _ _ (by omega) le_rfl (by ring))
    (rules _ _ (by omega) (by omega) (by ring))
