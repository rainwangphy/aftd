import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# efc_three_weak_markers

Topic: fair_division   Node: 8d56fdbd76dd

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. J-3331, experiments 94366, 97561 and 97581. Extends efc_worst_marker_cycle to any of three cheapest singleton markers in any row.

There are three monotone natural-valued functions of sets of seven goods with value zero on the empty set. For every row i there is a set W of three goods, each strictly cheaper as a singleton than every good outside W. For every b in W one can order the other two rows as j,k and find two disjoint pairs A,B avoiding b with the following properties. Among ordered disjoint pairs avoiding b, A,B uniquely maximize the sum of the values to j,k respectively. Let C be the remaining triple. Among the six assignments of A,B,C, giving them to i,j,k respectively uniquely maximizes total value. Row j strictly prefers C after any deletion of at most two goods to B.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace ThreeWeak
open Finset

abbrev Agent := Fin 3
abbrev Good := Fin 7
abbrev Lot := Finset Good

-- The diagonal is the singleton table. Read the strict upper triangle for pairs.
def table (i : Agent) : Good → Good → ℕ :=
  if i = 0 then
    ![![0,500,630,580,681,10,30],
      ![0,0,0,20,40,10,30],
      ![0,0,0,20,20,10,30],
      ![0,0,0,20,30,51,30],
      ![0,0,0,0,20,150,81],
      ![0,0,0,0,0,10,40],
      ![0,0,0,0,0,0,20]]
  else if i = 1 then
    ![![10,641,641,130,670,660,120],
      ![0,20,120,20,20,20,20],
      ![0,0,0,10,0,30,80],
      ![0,0,0,0,40,30,20],
      ![0,0,0,0,0,20,20],
      ![0,0,0,0,0,20,20],
      ![0,0,0,0,0,0,20]]
  else
    ![![20,620,610,611,712,20,20],
      ![0,30,30,30,80,70,60],
      ![0,0,30,190,190,80,80],
      ![0,0,0,30,30,60,30],
      ![0,0,0,0,0,0,90],
      ![0,0,0,0,0,0,30],
      ![0,0,0,0,0,0,10]]

def bonus (i : Agent) (S : Lot) : Bool :=
  if i = 0 then decide (S = {2,3,6})
  else if i = 1 then decide (S = {1,2,3} ∨ S = {4,5,6} ∨ S = {3,5,6})
  else decide (S = {0,1,6} ∨ S = {1,5,6} ∨ S = {3,4,6})

def score (i : Agent) (S : Lot) : ℕ :=
  if S.card ≤ 2 then
    if h : S.Nonempty then table i (S.min' h) (S.max' h) else 0
  else if S.card = 3 ∧ bonus i S = false then 1000 else 10000

lemma zero (i : Agent) : score i ∅ = 0 := by
  simp [score]

lemma tableBound (i : Agent) : ∀ x y : Good, table i x y ≤ 1000 := by
  fin_cases i <;> decide +kernel

lemma singlePair (i : Agent) : ∀ x y : Good,
    score i {x} ≤ score i {x,y} ∧ score i {y} ≤ score i {x,y} := by
  fin_cases i <;> decide +kernel

lemma small (i : Agent) (S : Lot) (hs : S.card ≤ 2) : score i S ≤ 1000 := by
  rw [score, if_pos hs]
  split
  · exact tableBound i _ _
  · decide

lemma mono (i : Agent) : Monotone (score i) := by
  intro S B h
  by_cases eq : B.card ≤ S.card
  · rw [eq_of_subset_of_card_le h eq]
  by_cases big : 4 ≤ B.card
  · have mx : score i B = 10000 := by
      rw [score, if_neg (by omega), if_neg (fun e => by have := e.1; omega)]
    rw [mx]
    by_cases sm : S.card ≤ 2
    · exact (small i S sm).trans (by decide)
    rw [score, if_neg sm]
    split <;> decide
  by_cases triple : B.card = 3
  · apply (small i S (by omega)).trans
    rw [score, if_neg (by omega)]
    split <;> decide
  by_cases e : S.card = 0
  · rw [card_eq_zero.mp e, zero]
    exact Nat.zero_le _
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨y,z,_,rfl⟩ := card_eq_two.mp (show B.card = 2 by omega)
  have mem := singleton_subset_iff.mp h
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact (singlePair i _ _).1
  · exact (singlePair i _ _).2

def weak : Agent → Lot := ![{0,1,2}, {2,3,4}, {4,5,6}]

-- Two markers in each of the last two rows give the same packing.
def key (i : Agent) (b : Good) : Fin 7 :=
  if i = 0 then b else if i = 1 then (if b = 4 then 4 else 3)
  else if b = 4 then 5 else 6

def J : Fin 7 → Agent := ![1,1,2,2,0,0,0]
def K : Fin 7 → Agent := ![2,2,1,0,2,1,1]
def X : Fin 7 → Lot := ![{3,5}, {0,4}, {4,6}, {0,1}, {0,2}, {0,3}, {0,4}]
def Y : Fin 7 → Lot := ![{2,4}, {2,3}, {0,5}, {4,5}, {1,5}, {1,2}, {1,2}]
def T : Fin 7 → Lot := ![{0,1,6}, {1,5,6}, {1,2,3}, {2,3,6}, {3,4,6}, {4,5,6}, {3,5,6}]
def cap : Fin 7 → ℕ := ![220,860,750,770,700,700,801]

lemma best (r : Fin 7) : score (J r) (X r) + score (K r) (Y r) = cap r := by
  fin_cases r <;> decide +kernel

lemma pairValue (i : Agent) : ∀ x y : Good, x < y → score i {x,y} = table i x y := by
  fin_cases i <;> decide +kernel

-- Move set operations out of the comparison over the 90 feasible ordered packings.
lemma comparePairs (i : Agent) (b : Good) :
    b ∈ weak i → ∀ x y : Good, x < y → b ≠ x → b ≠ y →
      ∀ z w : Good, z < w → b ≠ z → b ≠ w → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
        table (J (key i b)) x y + table (K (key i b)) z w < cap (key i b) ∨
        ({x,y} : Lot) = X (key i b) ∧ ({z,w} : Lot) = Y (key i b) := by
  fin_cases i <;> fin_cases b <;> decide +kernel

lemma ordered (S : Lot) (size : S.card = 2) : ∃ x y : Good, x < y ∧ S = {x,y} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨x,y,h,rfl⟩
  · exact ⟨y,x,h,by ext; simp [or_comm]⟩

lemma packing (i : Agent) (b : Good) (hb : b ∈ weak i) (P Q : Lot)
    (pc : P.card = 2) (qc : Q.card = 2) (d : Disjoint P Q) (op : b ∉ P) (oq : b ∉ Q)
    (diff : P ≠ X (key i b) ∨ Q ≠ Y (key i b)) :
    score (J (key i b)) P + score (K (key i b)) Q <
      score (J (key i b)) (X (key i b)) + score (K (key i b)) (Y (key i b)) := by
  obtain ⟨x,y,xy,rfl⟩ := ordered P pc
  obtain ⟨z,w,zw,rfl⟩ := ordered Q qc
  rw [pairValue _ x y xy, pairValue _ z w zw, best]
  have hd := disjoint_left.mp d
  have hx : x ∉ ({z,w} : Lot) := hd (show x ∈ ({x,y} : Lot) by simp)
  have hy : y ∉ ({z,w} : Lot) := hd (show y ∈ ({x,y} : Lot) by simp)
  simp only [mem_insert, mem_singleton, not_or] at op oq hx hy
  rcases comparePairs i b hb x y xy op.1 op.2 z w zw oq.1 oq.2 hx.1 hx.2 hy.1 hy.2 with l|e
  · exact l
  · exact False.elim (diff.elim (fun p => p e.1) (fun q => q e.2))

lemma weakSpec (i : Agent) : (weak i).card = 3 ∧
    ∀ b ∈ weak i, ∀ x : Good, x ∉ weak i → score i {b} < score i {x} := by
  fin_cases i <;> decide +kernel

lemma menu (i : Agent) (b : Good) :
    b ∈ weak i →
    let r := key i b
    let j := J r
    let k := K r
    let A := X r
    let B := Y r
    let C := T r
    let m := score i A + score j B + score k C
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
    b ∉ A ∧ b ∉ B ∧ C = (A ∪ B)ᶜ ∧ C.card = 3 ∧
    score i A + score k B + score j C < m ∧
    score j A + score i B + score k C < m ∧
    score j A + score k B + score i C < m ∧
    score k A + score i B + score j C < m ∧
    score k A + score j B + score i C < m ∧
    ∀ x ∈ C, score j B < score j {x} := by
  fin_cases i <;> fin_cases b <;> decide +kernel

end ThreeWeak
open ThreeWeak

open Finset in
/-- There are three monotone natural-valued functions of sets of seven goods with value zero on the empty set. For every row i there is a set W of three goods, each strictly cheaper as a singleton than every good outside W. For every b in W one can order the other two rows as j,k and find two disjoint pairs A,B avoiding b with the following properties. Among ordered disjoint pairs avoiding b, A,B uniquely maximize the sum of the values to j,k respectively. Let C be the remaining triple. Among the six assignments of A,B,C, giving them to i,j,k respectively uniquely maximizes total value. Row j strictly prefers C after any deletion of at most two goods to B. -/
theorem efc_three_weak_markers :
    ∃ v : Fin 3 → Finset (Fin 7) → ℕ, (∀ i, v i ∅ = 0 ∧ Monotone (v i)) ∧
      ∀ i : Fin 3, ∃ W : Finset (Fin 7), W.card = 3 ∧
        (∀ b ∈ W, ∀ x : Fin 7, x ∉ W → v i {b} < v i {x}) ∧
        ∀ b ∈ W, ∃ (j k : Fin 3) (A B C : Finset (Fin 7)),
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
          b ∉ A ∧ b ∉ B ∧ C = (A ∪ B)ᶜ ∧ C.card = 3 ∧
          (∀ P Q : Finset (Fin 7), P.card = 2 → Q.card = 2 → Disjoint P Q →
            b ∉ P → b ∉ Q → (P ≠ A ∨ Q ≠ B) → v j P + v k Q < v j A + v k B) ∧
          (let m := v i A + v j B + v k C
           v i A + v k B + v j C < m ∧
           v j A + v i B + v k C < m ∧
           v j A + v k B + v i C < m ∧
           v k A + v i B + v j C < m ∧
           v k A + v j B + v i C < m) ∧
          ∀ R ⊆ C, R.card ≤ 2 → v j B < v j (C \ R) := by
  refine ⟨score, fun i => ⟨ThreeWeak.zero i, ThreeWeak.mono i⟩, ?_⟩
  intro i
  refine ⟨weak i, (weakSpec i).1, (weakSpec i).2, ?_⟩
  intro b hb
  obtain ⟨ij,ik,jk,ac,bc,d,oa,ob,co,cc,f₁,f₂,f₃,f₄,f₅,gt⟩ := menu i b hb
  let r := key i b
  refine ⟨J r, K r, X r, Y r, T r, ij, ik, jk, ac, bc, d, oa, ob, co, cc,
    packing i b hb, ⟨f₁,f₂,f₃,f₄,f₅⟩, ?_⟩
  intro R _ lim
  have miss : ¬ T r ⊆ R := by
    intro h
    have l := card_le_card h
    have s : (T r).card = 3 := cc
    omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp miss
  exact (gt x hx).trans_le
    (ThreeWeak.mono _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,nx⟩)))
