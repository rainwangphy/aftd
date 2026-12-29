import AFTD.Prelude

/-!
# flat_observable_offset_nonadditivity

Topic: quantum   Node: be4d21f08e64

Provenance: original. Related work: OP-4066, experiments 84923 and 91176 with the pauli_affine_offsets tool. This refutes the auxiliary field-line additivity test for the square-root shift in the affine graph parametrization. The general Pauli invariant criterion in https://arxiv.org/abs/2610.36076 does not impose this coordinate condition.

There exists a table g on pairs of elements of {0,1,2,3} with values in this set and g(0,z)=0 for every z. Use the field of four elements encoded by 0,1,2,3 with addition bitwise XOR and multiplication zero for either input zero, otherwise 1+((a+b−2) mod 3) using integer addition in the latter formula. Write tr(t)=floor(t/2) on the labels. For every nonzero a,b and every z, tr(b g(a,z) + a g(b,a²(b z+(a b)²))) = 1 in this encoding. Yet for every u, g(3,3u) differs from g(1,1u)+g(2,2u).
-/

namespace FlatOffset

def plus (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def prod (a b : Fin 4) : Fin 4 :=
  if a = 0 ∨ b = 0 then 0 else
    ⟨(a.val + b.val - 2) % 3 + 1, Nat.succ_lt_succ (Nat.mod_lt _ (by decide))⟩

def shifted (a b z : Fin 4) : Fin 4 :=
  prod (prod a a) (plus (prod b z) (prod (prod a b) (prod a b)))

def table : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,0,0,0], ![0,2,0,2], ![2,0,1,3], ![3,2,3,2]]

end FlatOffset

theorem flat_observable_offset_nonadditivity :
    ∃ g : Fin 4 → Fin 4 → Fin 4, (∀ z, g 0 z = 0) ∧
      (∀ a b z : Fin 4, a ≠ 0 → b ≠ 0 →
        (FlatOffset.plus (FlatOffset.prod b (g a z))
          (FlatOffset.prod a (g b (FlatOffset.shifted a b z)))).val / 2 = 1) ∧
      ∀ u : Fin 4, g 3 (FlatOffset.prod 3 u) ≠
        FlatOffset.plus (g 1 (FlatOffset.prod 1 u)) (g 2 (FlatOffset.prod 2 u)) := by
  exact ⟨FlatOffset.table, by decide +kernel, by decide +kernel, by decide +kernel⟩
