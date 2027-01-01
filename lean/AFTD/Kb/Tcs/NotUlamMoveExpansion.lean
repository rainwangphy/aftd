import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_move_expansion

Topic: combinatorics   Node: e384c61dcb7a

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. At n−d=3 the one-move neighborhood misses a factor-five expansion. Experiment 97408.

It is false that the union of radius-one balls around a family of permutations having pairwise common ordered triples always has size at least five times that of the family.
-/

namespace UMove
open Finset UBound

abbrev I := Fin 17
abbrev Letter := Fin 5
private def code (i : I) : ℕ :=
  ([0x4688, 0x3888, 0x44c8, 0x3508, 0x28c8,
   0x4650, 0x4458, 0x3460, 0x42d0, 0x18d0,
   0x4681, 0x4642, 0x4443, 0x3444, 0x4611,
   0x40d1, 0x8d1] : List ℕ)[i.val]?.getD 0

def rank (i : I) (x : Letter) : Letter :=
  ⟨(code i >>> (3*x.val)) % 8 % 5,by omega⟩

lemma bij (i : I) : Function.Bijective (rank i) := by
  have aux : ∀ j : I, ∀ x y : Letter, rank j x = rank j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => aux i _ _

noncomputable def row (i : I) : Word 5 := (Equiv.ofBijective (rank i) (bij i)).symm

lemma inj : Function.Injective row := by
  have h : ∀ i j : I, (∀ x : Letter, rank i x = rank j x) → i = j := by decide +kernel
  intro i j eq
  exact h i j fun x => congrArg (fun p : Word 5 => p.symm x) eq

noncomputable def ball : Fam 5 := univ.image row

lemma near {a : Word 5} (ha : a ∈ ball) : UBound.dist (1 : Word 5) a univ ≤ 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have h : ∀ i : I, ∃ x : Letter, ∀ j k : Letter, j ≠ x → k ≠ x →
      (j < k ↔ rank i j < rank i k) := by decide +kernel
  obtain ⟨x,hx⟩ := h i
  rw [← card_singleton x]
  apply dist_le
  intro y hy z hz
  exact hx y z (by simpa using hy) (by simpa using hz)

lemma anti : Anti ball 2 := by
  intro a ha b hb
  have h := (dist_triangle a (1 : Word 5) b univ).trans
    (Nat.add_le_add ((dist_symm ..).trans_le (near ha)) (near hb))
  rw [dist_univ] at h
  omega

def asc (p : List Letter) : Bool :=
  decide (∃ i j k : Letter, i < j ∧ j < k ∧ p[i.val]?.getD 0 < p[j.val]?.getD 0 ∧
    p[j.val]?.getD 0 < p[k.val]?.getD 0)

def tails := (List.finRange 5).permutations'.filter asc

def record (a : Word 5) := (List.finRange 5).map a.symm

lemma include_tail (a : Word 5) (h : UBound.dist (1 : Word 5) a univ ≤ 2) :
    record a ∈ tails.toFinset := by
  obtain ⟨D,hs,sz,ag⟩ := deletion (1 : Word 5) a univ
  have sub : ∀ U : Pool 5, U.card ≤ 2 → ∃ i j k : Letter,
      i ∉ U ∧ j ∉ U ∧ k ∉ U ∧ i < j ∧ j < k := by
    intro U
    have hh : ∀ b c d e f : Bool,
        let V := univ.filter (fun i : Letter => (![b,c,d,e,f] i : Bool))
        V.card ≤ 2 → ∃ i j k : Letter, i ∉ V ∧ j ∉ V ∧ k ∉ V ∧ i < j ∧ j < k := by
      decide +kernel
    let p (i : Letter) := decide (i ∈ U)
    have eq : univ.filter (fun i : Letter => (![p 0,p 1,p 2,p 3,p 4] i : Bool)) = U := by
      ext i
      fin_cases i <;> simp [p]
    have z := hh (p 0) (p 1) (p 2) (p 3) (p 4)
    dsimp only at z
    rw [eq] at z
    exact z
  obtain ⟨i,j,k,hi,hj,hk,u,v⟩ := sub D (sz.trans_le h)
  have comp {x y : Letter} (hx : x ∉ D) (hy : y ∉ D) (xy : x < y) :
      a.symm x < a.symm y :=
    (ag x (mem_sdiff.mpr ⟨mem_univ _,hx⟩) y (mem_sdiff.mpr ⟨mem_univ _,hy⟩)).mp xy
  rw [List.mem_toFinset,tails,List.mem_filter]
  refine ⟨List.mem_permutations'.mpr (Equiv.Perm.map_finRange_perm a.symm),?_⟩
  unfold asc
  apply decide_eq_true
  refine ⟨i,j,k,u,v,?_⟩
  simpa [record,List.getElem?_eq_getElem] using And.intro (comp hi hj u) (comp hj hk v)

end UMove

open UBound Finset UMove

theorem not_ulam_move_expansion :
    ¬ (∀ (n : ℕ) (h : 4 ≤ n) (G : Fam n), Anti G (n-3) →
      5*G.card ≤ (univ.filter fun p : Word n => ∃ a ∈ G, UBound.dist a p univ ≤ 1).card) := by
  intro h
  have le := h 5 (by decide) UMove.ball UMove.anti
  have sz : UMove.ball.card = 17 := by
    rw [UMove.ball,card_image_of_injective _ UMove.inj,card_univ,Fintype.card_fin]
  have count : tails.length = 78 := by decide +kernel
  rw [sz] at le
  apply (show ¬(5*17 ≤ 78) by decide)
  refine le.trans ((card_le_card_of_injOn record (t:=tails.toFinset) ?_ ?_).trans
    ((List.toFinset_card_le _).trans count.le))
  · intro p hp
    obtain ⟨a,ha,d⟩ := (mem_filter.mp hp).2
    exact include_tail p ((dist_triangle _ a _ _).trans (Nat.add_le_add (near ha) d))
  · intro p _ q _ he
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    have eq := congrArg (fun l : List Letter => l[i.val]?) he
    simpa [record,List.getElem?_eq_getElem] using eq
