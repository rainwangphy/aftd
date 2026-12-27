import AFTD.Prelude

/-!
# op_3013_unique_wait_position

Topic: automata   Node: 955677e58a1f

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. First proposed step in the missing-marker campaign. See experiment 84765 for the ordinary wait obstruction.

Let u be periodic from zero with positive period g at most e. Replace the letters from position J+e onward by a constant letter a. A wait starting at q with release predicate P first passes after exactly e stalls if and only if q=J, P a holds and P fails on the first period of u.
-/

namespace GateWidth.OneWait
variable {α : Type}

def acquires (z : Nat → α) (p : α → Prop) (e q : Nat) :=
  p (z (q+e)) ∧ ∀ i, q ≤ i → i < q+e → ¬ p (z i)

def change (u : Nat → α) (a : α) (e J i : Nat) :=
  if i < J+e then u i else a

end GateWidth.OneWait

open GateWidth.OneWait in
theorem op_3013_unique_wait_position {α : Type} (u : Nat → α) (a : α) (e g J : Nat)
    (gp : 0 < g) (ge : g ≤ e) (period : ∀ i, u (i+g)=u i)
    (P : α → Prop) (q : Nat) :
    acquires (change u a e J) P e q ↔
      q=J ∧ P a ∧ ∀ i, i < g → ¬ P (u i) := by
  have cyclic (i : Nat) : u i = u (i%g) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i < g
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (by omega),← ih (i-g) (by omega),← period (i-g),
        Nat.sub_add_cancel (by omega)]
  constructor
  · rintro ⟨pass,prior⟩
    have eq : q=J := by
      apply Classical.byContradiction; intro ne
      unfold change at pass prior
      rcases Nat.lt_or_gt_of_ne ne with h|h
      · have miss := prior (q+e-g) (by omega) (by omega)
        rw [if_pos (by omega),← period (q+e-g),Nat.sub_add_cancel (by omega)] at miss
        rw [if_pos (by omega)] at pass
        exact miss pass
      have miss := prior (q+e-1) (by omega) (by omega)
      rw [if_neg (by omega)] at pass miss
      exact miss pass
    subst q
    refine ⟨rfl,by simpa [change] using pass,?_⟩
    intro i hi
    let s := (J/g)*g+i
    have rem := Nat.mod_add_div' J g
    have bound := Nat.mod_lt J gp
    have si : s%g=i := by
      unfold s
      rw [Nat.add_comm, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
    have base : u s = u i := (cyclic s).trans (by rw [si])
    by_cases lt : s < J
    · have miss := prior (s+g) (by unfold s at *; omega) (by omega)
      rw [change,if_pos (by omega),period,base] at miss
      exact miss
    have miss := prior s (by omega) (by unfold s at *; omega)
    rw [change,if_pos (by unfold s at *; omega),base] at miss
    exact miss
  rintro ⟨rfl,yes,no⟩
  refine ⟨by simpa [change] using yes,?_⟩
  intro i _ hi
  rw [change,if_pos hi,cyclic i]
  exact no _ (Nat.mod_lt i gp)
