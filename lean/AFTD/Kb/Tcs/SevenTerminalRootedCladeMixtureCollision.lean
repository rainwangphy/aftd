import AFTD.Prelude

/-!
# seven_terminal_rooted_clade_mixture_collision

Topic: graphs   Node: 808a21f47bee

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Two disjoint triples of seven-tip rooted clade-pair shapes yield the same three-element multiset of complete planted size records on every nested chain of terminal subsets.
-/

open Finset
namespace LaminarPrefix

def hit {I : Type*} [DecidableEq I] (S A : Finset I) : ℕ :=
  if (S∩A).Nonempty then 1 else 0

def record {I : Type*} [DecidableEq I] (S : ℕ → Finset I) (A B : Finset I) : ℕ → ℕ :=
  fun k => (S k).card+1+hit (S k) A+hit (S k) B

private theorem comparable {I : Type*} [DecidableEq I] (S : ℕ → Finset I) (inc : Monotone S)
    (A B : Finset I) :
    (∀ k,(S k∩A).Nonempty → (S k∩B).Nonempty) ∨ (∀ k,(S k∩B).Nonempty → (S k∩A).Nonempty) := by
  classical
  by_cases h : ∀ k,(S k∩A).Nonempty → (S k∩B).Nonempty
  · exact Or.inl h
  · obtain ⟨k,hk⟩ := Classical.not_forall.mp h
    obtain ⟨a,b⟩ := Classical.not_imp.mp hk
    right
    intro j hj
    by_cases small : j≤k
    · exact (b (hj.mono (inter_subset_inter (inc small) (Subset.rfl : B⊆B)))).elim
    · exact a.mono (inter_subset_inter (inc (Nat.le_of_not_ge small)) (Subset.rfl : A⊆A))

private theorem equals_larger {I : Type*} [DecidableEq I] (S A B : Finset I)
    (h : (S∩A).Nonempty → (S∩B).Nonempty) : hit S (A∪B)=hit S B := by
  unfold hit
  have eq : (S∩(A∪B)).Nonempty ↔ (S∩B).Nonempty := by rw [inter_union_distrib_left,union_nonempty]; exact or_iff_right_of_imp h
  by_cases b : (S∩B).Nonempty <;> simp only [eq,b,if_true,if_false]

theorem switch {I : Type*} [DecidableEq I] (S : ℕ → Finset I) (inc : Monotone S) (A B : Finset I) :
    ({record S A B} : Multiset (ℕ → ℕ))+{record S (A∪B) (A∪B)}=
    {record S (A∪B) A}+{record S (A∪B) B} := by
  rcases comparable S inc A B with h|h
  · have hit_ k := equals_larger (S k) A B (h k)
    have a : record S A B=record S (A∪B) A := by funext k; simp [record,hit_ k]; omega
    have b : record S (A∪B) (A∪B)=record S (A∪B) B := by funext k; simp [record,hit_ k]
    rw [a,b]
  · have hit_ k : hit (S k) (A∪B)=hit (S k) A := union_comm A B ▸ equals_larger (S k) B A (h k)
    have a : record S A B=record S (A∪B) B := by funext k; simp [record,hit_ k]
    have b : record S (A∪B) (A∪B)=record S (A∪B) A := by funext k; simp [record,hit_ k]
    rw [a,b,add_comm]

theorem two_partitions {I : Type*} [DecidableEq I] (S : ℕ → Finset I) (inc : Monotone S)
    (A B C D U : Finset I) (a : A∪B=U) (b : C∪D=U) :
    ({record S A B} : Multiset (ℕ → ℕ))+{record S U C}+{record S U D}=
      {record S C D}+{record S U A}+{record S U B} := by
  have ab := switch S inc A B
  have cd := switch S inc C D
  rw [a] at ab
  rw [b] at cd
  calc
    _ = {record S A B}+({record S U C}+{record S U D}) := add_assoc .. 
    _ = {record S A B}+({record S C D}+{record S U U}) := by rw [cd]
    _ = {record S C D}+({record S A B}+{record S U U}) := add_left_comm ..
    _ = _ := by rw [ab,add_assoc]

def A : Finset (Fin 7) := {0,1}
def B : Finset (Fin 7) := {2,3,4,5}
def C : Finset (Fin 7) := {0,1,2}
def D : Finset (Fin 7) := {3,4,5}
def U : Finset (Fin 7) := {0,1,2,3,4,5}

def shape (P Q : Finset (Fin 7)) : Bool × ℕ × ℕ :=
  (decide (Disjoint P Q),min P.card Q.card,max P.card Q.card)

end LaminarPrefix

open Finset LaminarPrefix in
theorem seven_terminal_rooted_clade_mixture_collision :
    Disjoint A B ∧ Disjoint C D ∧ A∪B=U ∧ C∪D=U ∧
    Disjoint ({shape A B,shape U C,shape U D} : Finset _) {shape C D,shape U A,shape U B} ∧
    ∀ S : ℕ → Finset (Fin 7), Monotone S →
      ({record S A B} : Multiset (ℕ → ℕ))+{record S U C}+{record S U D}=
       {record S C D}+{record S U A}+{record S U B} := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,fun S h => two_partitions S h _ _ _ _ _ (by decide) (by decide)⟩
