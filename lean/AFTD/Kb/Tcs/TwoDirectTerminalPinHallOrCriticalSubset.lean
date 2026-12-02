import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDirectOppositePinHallGivesColoring
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring

/-!
# two_direct_terminal_pin_hall_or_critical_subset

Topic: graphs   Node: ad234a61c2ce

Provenance: helper lemma.

For two direct edges in a terminal incidence system, the ordinary Hall reservation for pinning the first edge's endpoints opposite can fail only at a one-unit-slack subset containing that edge and splitting the other.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]
theorem end_sum (S : Finset H) (a b : H) (ab : a ≠ b) :
    (∑ i ∈ S, ends a b i) = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  have eq (i : H) : ends a b i = (if i=a then 1 else 0) + (if i=b then 1 else 0) := by
    by_cases e : i=a <;> by_cases f : i=b <;> simp_all [ends]
  simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem obstruction (C : Finset H) (N : H → Finset L) (a b c d : H) (ab : a ≠ b) (cd : c ≠ d)
    (loc : term C N a b c d) :
    (∀ S ⊆ C, (∑ i ∈ S,quota N a b c d i) ≤ (S.biUnion N).card) ∨
      ∃ A ⊆ C, 2 ≤ A.card ∧ a ∈ A ∧ b ∈ A ∧ ((c ∈ A ∧ d ∉ A) ∨ (d ∈ A ∧ c ∉ A)) ∧
        (∑ i ∈ A,(N i).card)+3 = (A.biUnion N).card+5*(A.card-1) := by
  classical
  by_cases hall : ∀ S ⊆ C, (∑ i ∈ S,quota N a b c d i) ≤ (S.biUnion N).card
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨S,sc,bad⟩ := hall
  let q := quota N a b c d
  let D := S.filter (fun i => 0 < q i)
  have ds : D ⊆ S := Finset.filter_subset _ _
  have eq : (∑ i ∈ D,q i) = ∑ i ∈ S,q i := by
    apply Finset.sum_subset ds; intro i hi hn
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero h⟩)
  have u : D.biUnion N ⊆ S.biUnion N := by
    intro l hl; obtain ⟨i,j,k⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨i,ds j,k⟩
  have failed : (D.biUnion N).card < ∑ i ∈ D,q i := by
    rw [eq]; exact (Finset.card_le_card u).trans_lt bad
  have many : 2 ≤ D.card := by
    by_contra! few
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : D.card ≤ 1) with z|o
    · simp [Finset.card_eq_zero.mp z] at failed
    · obtain ⟨i,e⟩ := Finset.card_eq_one.mp o
      simp only [e,Finset.singleton_biUnion,Finset.sum_singleton] at failed
      by_cases p : i=a ∨ i=b <;> by_cases t : i=c ∨ i=d <;>
        simp [q,quota,ends,p,t] at failed <;> omega
  have iden (i : H) (hi : i ∈ D) : q i+5 = (N i).card + ends a b i + ends c d i + 3 * ends a b i := by
    have pos := (Finset.mem_filter.mp hi).2
    by_cases p : i=a ∨ i=b <;> by_cases t : i=c ∨ i=d <;>
      simp only [q,quota,ends,p,t,if_true,if_false] at pos ⊢ <;> omega
  have sum := Finset.sum_congr rfl iden
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum,
    end_sum D a b ab,end_sum D c d cd] at sum
  have less := loc D (ds.trans sc) many
  refine ⟨D,ds.trans sc,many,?_⟩
  by_cases pa : a ∈ D <;> by_cases pb : b ∈ D <;> by_cases pc : c ∈ D <;> by_cases pd : d ∈ D <;>
    simp only [pa,pb,pc,pd,and_true,and_false,true_and,false_and,not_true_eq_false,not_false_eq_true,
      false_or,or_false,true_or,or_true,if_true,if_false] at sum less ⊢ <;> omega
end CriticalWing2092
end

open scoped Classical in
theorem two_direct_terminal_pin_hall_or_critical_subset {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (terminal : ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) + 2 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 2 * (if c ∈ S ∧ d ∈ S then 1 else 0) < (S.biUnion N).card + 5 * (S.card - 1)) : (∀ S ⊆ C, (∑ i ∈ S, ((N i).card + (if i = a ∨ i = b then 1 else 0) + (if i = c ∨ i = d then 1 else 0) - (if i = a ∨ i = b then 2 else 5))) ≤ (S.biUnion N).card) ∨ ∃ S ⊆ C, 2 ≤ S.card ∧ a ∈ S ∧ b ∈ S ∧ ((c ∈ S ∧ d ∉ S) ∨ (d ∈ S ∧ c ∉ S)) ∧ (∑ i ∈ S, (N i).card) + 2 + 1 = (S.biUnion N).card + 5 * (S.card - 1) := by
  exact CriticalWing2092.obstruction C N a b c d ab cd terminal
