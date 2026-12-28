import AFTD.Prelude

/-!
# op_3013_synchronized_jump_obstruction

Topic: automata   Node: d1b2b6d1fac3

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Irregular hit sequences for the synchronized backward jump suggested in the missing-marker campaign. Experiments 84924 and 84934.

For 5c<D, g dividing D and 0<h<h+6c+1≤k with k+6c<g, use the two synchronized sequences of GateWidth.FirstHit.hits at offsets h and k. Their last hits through time 5D are 5D−h and 5D−k. No position-dependent binary trigger mask can satisfy the one-jump test GateWidth.FirstHit.once for both sequences, even with the lag chosen in [D−c,D] separately for each.
-/

namespace GateWidth.FirstHit

/-- A synchronization hit at zero, then hits at multiples of g minus h.
In later layers extend each hit to the left by at most c per layer. -/
def hits (D c g h q : Nat) : Prop :=
  q = 0 ∨ ∃ j u a : Nat, j ≤ 5 ∧ j*(D-c) ≤ q ∧ u ≤ j*c ∧ q+h+u=a*g

/-- Necessary for a single jump. At the second visit to the first firing
position, the same trigger must stay off. The lag may use any slack ≤ c. -/
def once (D c : Nat) (mask : Nat → Prop → Prop) (word : Nat → Prop) : Prop :=
  ∃ q δ : Nat, 0 < q ∧ q ≤ 4*D ∧ D-c ≤ δ ∧ δ ≤ D ∧ mask q (word q) ∧
    (∀ p, 0 < p → p < q → ¬ mask p (word p)) ∧ ¬ mask q (word (q+δ))

variable {D c g h k : Nat}

theorem forward (big : 5*c < D) (period : g ∣ D) {q δ : Nat}
    (lo : 0 < q) (hi : q ≤ 4*D) (de : D-c ≤ δ) (ed : δ ≤ D)
    (b : hits D c g h q) : hits D c g h (q+δ) := by
  obtain hz | ⟨j,u,a,j5,atq,uc,eq⟩ := b
  · omega
  have jb : j < 5 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right (D-c) (show 5 ≤ j by omega)
    omega
  obtain ⟨r,hr⟩ := period
  refine Or.inr ⟨j+1,u+(D-δ),a+r,by omega,?_,?_,?_⟩
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.add_mul,Nat.mul_comm r]
    omega

theorem separate (small : h+6*c < k) (bound : k+6*c < g)
    {q r : Nat} (pos : 0 < q) (pos' : 0 < r) (le : q ≤ r+c) (ge : r ≤ q+c) (a : hits D c g h q) (b : hits D c g k r) : False := by
  obtain hz | ⟨j,u,m,j5,_,uc,eq⟩ := a
  · omega
  obtain hz | ⟨l,v,n,l5,_,vc,eq'⟩ := b
  · omega
  have h₁ := Nat.le_trans uc (Nat.mul_le_mul_right c j5)
  have h₂ := Nat.le_trans vc (Nat.mul_le_mul_right c l5)
  have mn : m < n := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right g (show n ≤ m by omega)
    omega
  have := Nat.mul_le_mul_right g (show m+1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  omega

theorem last (big : 5*c < D) (period : g ∣ D) (bound : h+5*c < g) (hp : 0 < h) :
    hits D c g h (5*D-h) ∧ ∀ q, 5*D-h < q → q ≤ 5*D → ¬hits D c g h q := by
  have gd := Nat.le_of_dvd (show 0 < D by omega) period
  obtain ⟨a,ha⟩ := period
  have eq : 5*D=5*a*g := by rw [ha,Nat.mul_assoc,Nat.mul_comm a]
  constructor
  · exact Or.inr ⟨0,0,5*a,by omega,by simp,by simp,by omega⟩
  intro q lo hi hit
  obtain hz | ⟨j,u,b,j5,_,uc,hb⟩ := hit
  · omega
  have h₁ := Nat.le_trans uc (Nat.mul_le_mul_right c j5)
  have ab : 5*a < b := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right g (show b ≤ 5*a by omega)
    omega
  have := Nat.mul_le_mul_right g (show 5*a+1 ≤ b by omega)
  rw [Nat.succ_mul] at this
  omega

theorem first (big : 5*c < D) (period : g ∣ D)
    {mask : Nat → Prop → Prop} (w : once D c mask (hits D c g h)) :
    ∃ q δ, 0 < q ∧ q ≤ 4*D ∧ D-c ≤ δ ∧ δ ≤ D ∧
      mask q False ∧ (∀ p, 0 < p → p < q → ¬ mask p (hits D c g h p)) ∧
      hits D c g h (q+δ) := by
  obtain ⟨q,δ,lo,hi,de,ed,on,prior,off⟩ := w
  have dif : hits D c g h q ≠ hits D c g h (q+δ) := by
    intro bad
    rw [bad] at on
    exact off on
  have no : ¬ hits D c g h q := fun b => dif (propext ⟨fun _ => forward big period lo hi de ed b,fun _ => b⟩)
  have yes : hits D c g h (q+δ) := by
    apply Classical.byContradiction
    intro bad
    exact dif (propext ⟨fun b => False.elim (no b),fun b => False.elim (bad b)⟩)
  rw [propext (iff_false_intro no)] at on
  exact ⟨q,δ,lo,hi,de,ed,on,prior,yes⟩

end GateWidth.FirstHit

open GateWidth.FirstHit in
theorem op_3013_synchronized_jump_obstruction (D c g h k : Nat)
    (big : 5*c < D) (period : g ∣ D) (hp : 0 < h) (small : h+6*c < k) (bound : k+6*c < g) :
    (hits D c g h (5*D-h) ∧ ∀ q, 5*D-h < q → q ≤ 5*D → ¬ hits D c g h q) ∧
    (hits D c g k (5*D-k) ∧ ∀ q, 5*D-k < q → q ≤ 5*D → ¬ hits D c g k q) ∧
    ∀ mask, once D c mask (hits D c g h) → ¬ once D c mask (hits D c g k) := by
  refine ⟨GateWidth.FirstHit.last big period (by omega) hp,
    GateWidth.FirstHit.last big period (by omega) (by omega),?_⟩
  intro mask x y
  obtain ⟨q,δ,lo,hi,de,ed,on,prior,yes⟩ := GateWidth.FirstHit.first big period x
  obtain ⟨r,ε,lo',hi',de',ed',on',prior',yes'⟩ := GateWidth.FirstHit.first big period y
  rcases Nat.lt_trichotomy q r with lt | eq | gt
  · have miss : ¬hits D c g k q := by
      intro b
      have later := forward big period lo hi de ed b
      exact separate small bound (by omega) (by omega) (by omega) (by omega) yes later
    rw [← propext (iff_false_intro miss)] at on
    exact prior' q lo lt on
  · exact separate small bound (by omega) (by omega) (by omega) (by omega) yes yes'
  · have miss : ¬hits D c g h r := by
      intro b
      have later := forward big period lo' hi' de' ed' b
      exact separate small bound (by omega) (by omega) (by omega) (by omega) later yes'
    rw [← propext (iff_false_intro miss)] at on'
    exact prior r lo' gt on'
