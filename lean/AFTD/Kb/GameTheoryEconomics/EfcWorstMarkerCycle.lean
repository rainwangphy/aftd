import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# efc_worst_marker_cycle

Topic: fair_division   Node: 19fa397e5328

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Experiments 94193, 94203 and 94207. A cyclic obstruction when the spread hypothesis of the disjoint packing method is removed.

There are three monotone natural-valued functions on subsets of seven goods, all zero on the empty set, with the following properties. For every i modulo three write j=i+1 and k=i+2. Row i has a uniquely least valuable singleton b. There are disjoint pairs X and Y avoiding b, and T is the complement of their union. Giving X to j and Y to k has score six. Every other ordered choice of two disjoint pairs avoiding b for j and k scores strictly less than six. On the three slots X,Y,T the assignment to i,j,k respectively scores 106 and the other five assignments score strictly less. For any deletion of at most two goods from T, row j strictly prefers the remainder to Y.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace WorstMarker
open Finset
abbrev Lot := Finset (Fin 7)
def g : Fin 3 → Fin 7 := ![0,1,2]
def a : Fin 3 → Fin 7 := ![3,4,5]
def X (i : Fin 3) : Lot := {g (i+1),g (i+2)}
def Y (i : Fin 3) : Lot := {a i,a (i+1)}
def T (i : Fin 3) : Lot := {g i,a (i+2),6}

def score (i : Fin 3) (S : Lot) : ℕ :=
  if T (i+1) ⊆ S then 100 else if X i ⊆ S then 5 else
  if X (i+2) ⊆ S ∨ Y (i+1) ⊆ S then 3 else
  if g (i+2) ∈ S ∨ a (i+1) ∈ S ∨ 6 ∈ S then 2 else
  if S ⊆ {g i} then 0 else 1

lemma mono (i : Fin 3) : Monotone (score i) := by
  intro S B h
  have sub (A : Lot) : A ⊆ S → A ⊆ B := fun p => p.trans h
  have hit (x : Fin 7) : x ∈ S → x ∈ B := fun p => h p
  have endpt : B ⊆ {g i} → S ⊆ {g i} := fun p => h.trans p
  unfold score
  split_ifs <;> first | omega | grind

lemma bounds (i : Fin 3) (P : Lot) (sz : P.card = 2) (out : g i ∉ P) :
    score (i+1) P ≤ 3 ∧ score (i+2) P ≤ 3 ∧
      (3 ≤ score (i+1) P → P = X i ∨ P = Y (i+2)) ∧
      (3 ≤ score (i+2) P → P = Y i) := by
  have few (j) : ¬ T j ⊆ P := by
    intro h
    have l := card_le_card h
    have k : (T j).card = 3 := by fin_cases j <;> decide
    omega
  have m1 : ¬ X (i+1) ⊆ P := fun e => out (e (by fin_cases i <;> decide))
  have m2 : ¬ X (i+2) ⊆ P := fun e => out (e (by fin_cases i <;> decide))
  have e1 : X (i+1+2) = X i := by fin_cases i <;> decide
  have e2 : Y (i+1+1) = Y (i+2) := by fin_cases i <;> decide
  have e3 : X (i+2+2) = X (i+1) := by fin_cases i <;> decide
  have e4 : Y (i+2+1) = Y i := by fin_cases i <;> decide
  have eq1 (j) (h : X j ⊆ P) : P = X j := by
    have a : (X j).card = 2 := by fin_cases j <;> decide
    exact (eq_of_subset_of_card_le h (by omega)).symm
  have eq2 (j) (h : Y j ⊆ P) : P = Y j := by
    have a : (Y j).card = 2 := by fin_cases j <;> decide
    exact (eq_of_subset_of_card_le h (by omega)).symm
  simp only [score,few,m1,m2,e1,e2,e3,e4,if_false,false_or]
  refine ⟨?_,?_,?_,?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro h
    by_cases m : X i ⊆ P ∨ Y (i+2) ⊆ P
    · exact m.imp (eq1 _) (eq2 _)
    rw [if_neg m] at h
    split_ifs at h <;> omega
  · intro h
    by_cases m : Y i ⊆ P
    · exact eq2 _ m
    rw [if_neg m] at h
    split_ifs at h <;> omega

end WorstMarker

open Finset WorstMarker

open Finset in
/-- There are three monotone natural-valued functions on subsets of seven goods, all zero on the empty set, with the following properties. For every i modulo three write j=i+1 and k=i+2. Row i has a uniquely least valuable singleton b. There are disjoint pairs X and Y avoiding b, and T is the complement of their union. Giving X to j and Y to k has score six. Every other ordered choice of two disjoint pairs avoiding b for j and k scores strictly less than six. On the three slots X,Y,T the assignment to i,j,k respectively scores 106 and the other five assignments score strictly less. For any deletion of at most two goods from T, row j strictly prefers the remainder to Y. -/
theorem efc_worst_marker_cycle :
    ∃ v : Fin 3 → Finset (Fin 7) → ℕ, (∀ i, v i ∅ = 0 ∧ Monotone (v i)) ∧
      ∀ i : Fin 3, let j := i+1; let k := i+2
        ∃ (b : Fin 7) (X Y T : Finset (Fin 7)),
          (∀ x, x ≠ b → v i {b} < v i {x}) ∧
          X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ b ∉ X ∧ b ∉ Y ∧ T = (X ∪ Y)ᶜ ∧
          v j X + v k Y = 6 ∧
          (∀ P Q : Finset (Fin 7), P.card = 2 → Q.card = 2 → Disjoint P Q →
            b ∉ P → b ∉ Q → (P ≠ X ∨ Q ≠ Y) → v j P + v k Q < 6) ∧
          v i X + v j Y + v k T = 106 ∧
          v i X + v k Y + v j T < 106 ∧ v j X + v i Y + v k T < 106 ∧
          v j X + v k Y + v i T < 106 ∧ v k X + v i Y + v j T < 106 ∧
          v k X + v j Y + v i T < 106 ∧
          ∀ R ⊆ T, R.card ≤ 2 → v j Y < v j (T \ R) := by
    refine ⟨score,fun i => ⟨?_,mono i⟩,?_⟩
    · fin_cases i <;> decide
    intro i
    dsimp only
    refine ⟨g i,X i,Y i,T i,by fin_cases i <;> decide,by fin_cases i <;> decide,
      by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide,
      by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide,?_,
      by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide,
      by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide,?_⟩
    · intro P Q pc qc d op oq diff
      obtain ⟨u,_,p,_⟩ := bounds i P pc op
      obtain ⟨_,r,_,q⟩ := bounds i Q qc oq
      by_contra! large
      have qy := q (by omega)
      rcases p (by omega) with px|py
      · exact diff.elim (fun e => e px) (fun e => e qy)
      rw [py,qy] at d
      exact (show ¬Disjoint (Y (i+2)) (Y i) from by fin_cases i <;> decide) d
    · intro R _ small
      have h : ¬ T i ⊆ R := by
        intro e
        have q := card_le_card e
        have t : (T i).card = 3 := by fin_cases i <;> decide
        omega
      obtain ⟨x,mem,ng⟩ := not_subset.mp h
      have gt : ∀ x ∈ T i, score (i+1) (Y i) < score (i+1) {x} := by
        fin_cases i <;> decide
      exact (gt x mem).trans_le (mono _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem,ng⟩)))
