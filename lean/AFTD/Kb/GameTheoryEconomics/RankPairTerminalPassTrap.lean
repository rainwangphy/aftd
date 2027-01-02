import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairFromShifted
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rank_pair_terminal_pass_trap

Topic: social_choice   Node: 9c41649fc37a

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Experiments 101849 and 101867. Obstruction to an adjacent-pass proof of rank_pair_exterior_terminal from arbitrary joined precursors. This list admits a solution with a separate sum-preserving change of four rows.

A strictly increasing twelve-row list with proper prefix excess at least three and total 134 has a joined precursor, with a unit missing from its first row and an appended (11,12). After deleting that pair, mark the deficient row. At each pass exchange either label u there for u+1 in another row, moving the mark to that row. No finite sequence leads to a choice of distinct labels 1 through 11, one in each unmarked row.
-/

open Finset
namespace ExteriorTrap
abbrev Board := Fin 12 → ℕ × ℕ
abbrev Config := Board × Fin 12
def states : Fin 28 → Config :=
  ![(![(0, 2),(0, 5),(3, 4),(1, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],0),
    (![(0, 3),(0, 5),(2, 4),(1, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],2),
    (![(1, 2),(0, 5),(3, 4),(0, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],3),
    (![(1, 2),(0, 5),(3, 4),(1, 7),(4, 5),(2, 8),(0, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],6),
    (![(0, 3),(0, 5),(3, 4),(1, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(2, 12),(9, 10),(9, 11)],9),
    (![(0, 3),(0, 4),(2, 5),(1, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],1),
    (![(0, 3),(0, 5),(2, 5),(1, 7),(4, 4),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],4),
    (![(1, 2),(0, 5),(3, 4),(0, 8),(4, 5),(2, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],5),
    (![(1, 2),(0, 5),(3, 4),(0, 8),(4, 5),(2, 8),(1, 10),(6, 7),(6, 7),(3, 12),(9, 10),(9, 11)],8),
    (![(1, 2),(0, 5),(3, 4),(1, 7),(4, 5),(2, 8),(0, 11),(6, 7),(6, 8),(3, 12),(9, 10),(9, 10)],11),
    (![(0, 3),(1, 4),(2, 5),(0, 7),(4, 5),(2, 8),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],3),
    (![(0, 3),(1, 4),(2, 5),(1, 7),(4, 5),(2, 8),(0, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],6),
    (![(1, 2),(0, 5),(2, 4),(0, 8),(4, 5),(3, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],2),
    (![(1, 2),(0, 5),(3, 4),(0, 8),(4, 5),(3, 7),(1, 10),(6, 7),(6, 8),(2, 12),(9, 10),(9, 11)],9),
    (![(1, 2),(0, 5),(3, 4),(0, 8),(4, 5),(2, 8),(1, 10),(6, 6),(7, 7),(3, 12),(9, 10),(9, 11)],7),
    (![(1, 2),(0, 5),(3, 4),(1, 7),(4, 5),(2, 8),(0, 11),(6, 7),(6, 8),(3, 12),(9, 9),(10, 10)],10),
    (![(0, 3),(1, 4),(2, 5),(0, 8),(4, 5),(2, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],5),
    (![(0, 3),(1, 4),(2, 5),(0, 8),(4, 5),(2, 8),(1, 10),(6, 7),(6, 7),(3, 12),(9, 10),(9, 11)],8),
    (![(0, 3),(1, 4),(2, 5),(1, 7),(4, 5),(2, 8),(0, 11),(6, 7),(6, 8),(3, 12),(9, 10),(9, 10)],11),
    (![(1, 2),(0, 4),(2, 5),(0, 8),(4, 5),(3, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],1),
    (![(1, 2),(0, 5),(2, 5),(0, 8),(4, 4),(3, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],4),
    (![(0, 2),(1, 4),(2, 5),(0, 8),(4, 5),(3, 7),(1, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],0),
    (![(0, 3),(1, 4),(2, 5),(0, 8),(4, 5),(3, 7),(1, 10),(6, 7),(6, 8),(2, 12),(9, 10),(9, 11)],9),
    (![(0, 3),(1, 4),(2, 5),(0, 8),(4, 5),(2, 8),(1, 10),(6, 6),(7, 7),(3, 12),(9, 10),(9, 11)],7),
    (![(0, 3),(1, 4),(2, 5),(1, 7),(4, 5),(2, 8),(0, 11),(6, 7),(6, 8),(3, 12),(9, 9),(10, 10)],10),
    (![(1, 2),(1, 4),(2, 5),(0, 8),(4, 5),(3, 7),(0, 10),(6, 7),(6, 8),(3, 12),(9, 10),(9, 11)],6),
    (![(1, 2),(1, 4),(2, 5),(0, 8),(4, 5),(3, 7),(0, 11),(6, 7),(6, 8),(3, 12),(9, 10),(9, 10)],11),
    (![(1, 2),(1, 4),(2, 5),(0, 8),(4, 5),(3, 7),(0, 11),(6, 7),(6, 8),(3, 12),(9, 9),(10, 10)],10)]
def masks : Fin 28 → ℕ := ![4153,4153,4153,4153,57,4105,8175,4601,7999,6201,4105,4105,4601,505,7999,6201,4553,7999,6153,4553,8175,4553,457,7999,6153,4553,6601,6601]
def nextIdx : Fin 28 → Bool → Fin 12 → Fin 28 :=
  ![(fun b => if b then ![0,0,0,2,0,0,3,0,0,0,0,0] else ![0,0,1,0,0,0,0,0,0,4,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,4,0,0] else ![0,5,0,0,6,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,3,0,0,0,0,0] else ![0,0,0,0,0,7,0,0,8,0,0,0]),
    (fun b => if b then ![0,0,0,2,0,0,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,9]),
    (fun b => if b then ![0,0,1,0,0,0,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,10,0,0,11,0,0,0,0,0] else ![0,0,1,0,6,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,5,1,0,0,0,0,0,0,0,0,0] else ![0,5,1,0,0,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,12,0,0,0,0,0,0,13,0,0] else ![0,0,0,2,0,0,0,0,8,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,14,0,0,0,0] else ![0,0,0,2,0,7,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,15,0] else ![0,0,0,0,0,0,3,0,0,0,0,0]),
    (fun b => if b then ![0,5,0,0,0,0,11,0,0,0,0,0] else ![0,0,0,0,0,16,0,0,17,0,0,0]),
    (fun b => if b then ![0,5,0,10,0,0,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,18]),
    (fun b => if b then ![0,0,0,0,0,7,0,0,0,13,0,0] else ![0,19,0,0,20,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,12,0,0,7,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,8,0,0,0] else ![0,0,0,0,0,0,0,0,8,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,0,9] else ![0,0,0,0,0,0,0,0,0,0,0,9]),
    (fun b => if b then ![21,0,0,0,0,0,0,0,0,22,0,0] else ![0,0,0,10,0,0,0,0,17,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,23,0,0,0,0] else ![0,0,0,10,0,16,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,24,0] else ![0,0,0,0,0,0,11,0,0,0,0,0]),
    (fun b => if b then ![21,0,0,0,0,0,25,0,0,0,0,0] else ![0,0,12,0,20,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,19,12,0,0,0,0,0,0,0,0,0] else ![0,19,12,0,0,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,19,0,0,0,0,25,0,0,0,0,0] else ![0,0,0,0,0,16,0,0,0,22,0,0]),
    (fun b => if b then ![21,0,0,0,0,16,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,17,0,0,0] else ![0,0,0,0,0,0,0,0,17,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,0,18] else ![0,0,0,0,0,0,0,0,0,0,0,18]),
    (fun b => if b then ![21,19,0,0,0,0,0,0,0,0,0,0] else ![0,0,0,0,0,0,0,0,0,0,0,26]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,27,0] else ![0,0,0,0,0,0,25,0,0,0,0,0]),
    (fun b => if b then ![0,0,0,0,0,0,0,0,0,0,0,26] else ![0,0,0,0,0,0,0,0,0,0,0,26])]

def slot (s : Config) (b : Bool) : ℕ :=
  if b then (s.1 s.2).1 else (s.1 s.2).2
def can (s : Config) (b : Bool) (j : Fin 12) : Bool :=
  s.2 != j && (slot s b + 1 == (s.1 j).1 || slot s b + 1 == (s.1 j).2)
def sortPair (a c : ℕ) := (min a c, max a c)
def step (s : Config) (b : Bool) (j : Fin 12) : Config :=
  let u := slot s b
  (fun i => if i = s.2 then sortPair (u+1) (slot s (!b))
            else if i = j then sortPair u ((s.1 j).1 + (s.1 j).2 - (u+1))
            else s.1 i, j)
def Pass (s t : Config) : Prop :=
  ∃ b j, can s b j = true ∧ step s b j = t
def Finish (s : Config) : Prop :=
  ∃ f : Fin 12 → ℕ, (∀ i, i ≠ s.2 → f i ∈ Icc 1 11 ∧
    (f i = (s.1 i).1 ∨ f i = (s.1 i).2)) ∧ Set.InjOn f {i | i ≠ s.2}
def rows (s : Config) (v : ℕ) : Finset (Fin 12) :=
  univ.filter fun i => i ≠ s.2 ∧ v.testBit (s.1 i).1 ∧ v.testBit (s.1 i).2
def labels (v : ℕ) : Finset ℕ := (Icc 1 11).filter (fun i => v.testBit i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem closed (k : Fin 28) (t : Config) (h : Pass (states k) t) :
    ∃ l, states l = t := by
  have cert : ∀ p b j, can (states p) b j = true →
      (states (nextIdx p b j)).2 = j ∧
      ∀ i, (states (nextIdx p b j)).1 i = (step (states p) b j).1 i := by
    decide +kernel
  obtain ⟨b,j,ok,rfl⟩ := h
  exact ⟨nextIdx k b j, Prod.ext (funext (cert k b j ok).2) (cert k b j ok).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fails (k : Fin 28) : ¬ Finish (states k) := by
  have small : ∀ p, (labels (masks p)).card < (rows (states p) (masks p)).card := by
    decide +kernel
  rintro ⟨f,g,inj⟩
  apply (small k).not_ge
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨_,hne,a,b⟩ := mem_filter.mp hi
    obtain ⟨bound,h⟩ := g i hne
    apply mem_filter.mpr
    refine ⟨bound,?_⟩
    rcases h with h|h
    · rw [h]
      exact a
    · rw [h]
      exact b
  · exact inj.mono fun i hi => (mem_filter.mp hi).2.1

def sums : Fin 12 → ℕ := ![3,5,7,8,9,10,11,13,14,15,19,20]
def L : Fin 13 → Fin 13 := ![0,5,3,7,4,2,1,6,8,12,10,9,11]
def R : Fin 13 → Fin 13 := ![2,0,4,1,5,8,10,7,6,3,9,11,12]
noncomputable def leftPerm : Equiv.Perm (Fin 13) := Equiv.ofBijective L
  (Finite.injective_iff_bijective.mp (fun {i j} => (show ∀ i j, L i = L j → i=j by decide +kernel) i j))
noncomputable def rightPerm : Equiv.Perm (Fin 13) := Equiv.ofBijective R
  (Finite.injective_iff_bijective.mp (fun {i j} => (show ∀ i j, R i = R j → i=j by decide +kernel) i j))
end ExteriorTrap

open ExteriorTrap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in

theorem rank_pair_terminal_pass_trap :
    StrictMono sums ∧ (∀ k : Fin 12, 0 < k.val →
      2 * (∑ i ∈ Iio k, i.val) + 3 ≤ ∑ i ∈ Iio k, sums i) ∧
    (∑ i, sums i) = 134 ∧ RankShift.Joined leftPerm rightPerm ∧
    (∀ i : Fin 12, (leftPerm i.castSucc).val + (rightPerm i.castSucc).val +
       (if i.val = 0 then 1 else 0) = sums i ∧ (states 0).1 i =
       sortPair (leftPerm i.castSucc).val (rightPerm i.castSucc).val) ∧
    leftPerm 12 = 11 ∧ rightPerm 12 = 12 ∧ (states 0).2 = 0 ∧
    ∀ s, Relation.ReflTransGen Pass (states 0) s → ¬ Finish s := by
  refine ⟨?_,by decide +kernel,by decide +kernel,?_,by decide +kernel,rfl,rfl,rfl,?_⟩
  · intro i j
    exact (show ∀ i j, i < j → sums i < sums j by decide +kernel) i j
  · intro a b lo hi R' h
    rw [show a = 0 by omega, show b = 12 by omega]
    exact (show R' 0 ↔ R' 5 from (h 1).symm).trans
      ((show R' 5 ↔ R' 4 from (h 4).symm).trans
      ((show R' 4 ↔ R' 3 from (h 2).symm).trans (show R' 3 ↔ R' 12 from (h 9).symm)))
  intro s hs
  have inside : ∃ k, states k = s := by
    induction hs with
    | refl => exact ⟨0,rfl⟩
    | tail _ pass ih =>
      obtain ⟨k,rfl⟩ := ih
      exact ExteriorTrap.closed k _ pass
  obtain ⟨k,rfl⟩ := inside
  exact fails k
