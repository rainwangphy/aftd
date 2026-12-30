import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting

/-!
# necklace_exact_prefix_without_support

Topic: fair_division   Node: 8f5c23647b3f

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Conjecture 1.2 and Section 6.2. A step in the investigation of quota rounding for common valuations.

There are examples both with nine ordered beads, three colors and three recipients, and with fifteen ordered beads, two colors and five recipients, with the following property. There is a coloring and there are two assignments a and b that are each fair, meaning that each color has the same count for all recipients. For every fair assignment s there exist a recipient, a prefix of length between zero and the total number of beads inclusive, and an integer u such that the counts for this recipient on that prefix in a and b have sum 2u, but the count in s differs from u. There is no restriction on the supports or the number of cuts of s.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace NeckExact
open Finset
variable {n t k : ℕ}

def bit (s : Fin n → Fin t) (i : Fin t) (b : Fin n) : ℤ :=
  if s b = i then 1 else 0

lemma bit_nn (s : Fin n → Fin t) (i : Fin t) (b : Fin n) : 0 ≤ bit s i b := by
  unfold bit; split <;> norm_num

lemma col (s : Fin n → Fin t) (b : Fin n) : ∑ i, bit s i b = 1 := by
  simp [bit]

def pref (s : Fin n → Fin t) (i : Fin t) (j : ℕ) : ℤ :=
  ∑ b, if b.val < j then bit s i b else 0

def num (c : Fin n → Fin k) (s : Fin n → Fin t) (i : Fin t) (u : Fin k) : ℤ :=
  ∑ b, if c b = u then bit s i b else 0

lemma num_eq (c : Fin n → Fin k) (s : Fin n → Fin t) (i : Fin t) (u : Fin k) :
    num c s i u = ((bundle_of s i).filter (fun b => c b = u)).card := by
  simp [num,bit,← ite_and,bundle_of,filter_filter,and_comm]

lemma fair (c : Fin n → Fin k) (q : Fin k → ℤ) (s : Fin n → Fin t)
    (h : ∀ i u, num c s i u = q u) : is_fair_necklace_splitting c s := by
  intro i j u
  have e := (h i u).trans (h j u).symm
  rw [num_eq,num_eq] at e
  exact_mod_cast e

lemma read (c : Fin n → Fin k) (q : Fin k → ℤ) (a s : Fin n → Fin t)
    (h : ∀ i u, num c a i u = q u) (hs : is_fair_necklace_splitting c s) (ht : 0 < t) :
    ∀ i u, num c s i u = q u := by
  intro i u
  have tot (x : Fin n → Fin t) : ∑ i, num c x i u =
      ∑ b, if c b = u then (1 : ℤ) else 0 := by
    unfold num; rw [sum_comm]
    apply sum_congr rfl
    intro b _
    split
    · simp [col]
    · simp
  have e : ∀ j, num c s j u = num c s i u := fun j => by rw [num_eq,num_eq,hs j i u]
  have ht' := (tot s).trans (tot a).symm
  simp [e,h] at ht'
  exact ht'.resolve_right ht.ne'

lemma sum3 (g : Fin 3 → ℤ) : ∑ i, g i = g 0 + (g 1 + (g 2)) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  <;> rfl

lemma sum5 (g : Fin 5 → ℤ) : ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + (g 4)))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  <;> rfl

lemma sum9 (g : Fin 9 → ℤ) : ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8)))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  <;> rfl

lemma sum15 (g : Fin 15 → ℤ) : ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14)))))))))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  <;> rfl

namespace Ex0
def c : Fin 9 → Fin 3 := ![1,0,2,1,1,0,2,2,0]
def a : Fin 9 → Fin 3 := ![2,2,2,1,0,0,0,1,1]
def b : Fin 9 → Fin 3 := ![1,0,1,0,2,2,0,2,1]
def q : Fin 3 → ℤ := ![1,1,1]

lemma ha : ∀ i u, num c a i u = q u := by decide +kernel
lemma hb : ∀ i u, num c b i u = q u := by decide +kernel

lemma block (s : Fin 9 → Fin 3) (hs : is_fair_necklace_splitting c s)
    (h : ∀ i j u, j ≤ 9 → pref a i j + pref b i j = 2 * u → pref s i j = u) : False := by
  have hq := read c q a s ha hs (by decide)
  have b0 := col s 0
  have b2 := col s 2
  have b6 := col s 6
  have b7 := col s 7
  have p0_1 := h 0 1 0 (by decide) (by decide +kernel)
  have p0_6 := h 0 6 2 (by decide) (by decide +kernel)
  have p0_7 := h 0 7 3 (by decide) (by decide +kernel)
  have p1_3 := h 1 3 1 (by decide) (by decide +kernel)
  have p1_8 := h 1 8 2 (by decide) (by decide +kernel)
  have p1_9 := h 1 9 3 (by decide) (by decide +kernel)
  have p2_2 := h 2 2 1 (by decide) (by decide +kernel)
  have p2_5 := h 2 5 2 (by decide) (by decide +kernel)
  have p2_8 := h 2 8 3 (by decide) (by decide +kernel)
  have p2_9 := h 2 9 3 (by decide) (by decide +kernel)
  have q1_0 := hq 1 0
  have q1_1 := hq 1 1
  have q2_0 := hq 2 0
  have q2_2 := hq 2 2
  have c0 : c 0 = 1 := rfl
  have c1 : c 1 = 0 := rfl
  have c2 : c 2 = 2 := rfl
  have c3 : c 3 = 1 := rfl
  have c4 : c 4 = 1 := rfl
  have c5 : c 5 = 0 := rfl
  have c6 : c 6 = 2 := rfl
  have c7 : c 7 = 2 := rfl
  have c8 : c 8 = 0 := rfl
  have q0 : q 0 = 1 := rfl
  have q1 : q 1 = 1 := rfl
  have q2 : q 2 = 1 := rfl
  simp +decide [pref,num,sum9,sum3,c0,c1,c2,c3,c4,c5,c6,c7,c8,q0,q1,q2] at b0 b2 b6 b7 p0_1 p0_6 p0_7 p1_3 p1_8 p1_9 p2_2 p2_5 p2_8 p2_9 q1_0 q1_1 q2_0 q2_2
  have lower : 2 * bit s 1 2 - (bit s 0 0 + bit s 0 7 + bit s 1 5 + bit s 2 8) = 1 := by
    linear_combination -b0 + -b6 + -b7 + -p0_6 + p0_7 + p1_3 + -p1_8 + (2) * p1_9 + (-2) * q1_0 + -q1_1 + p2_2 + -p2_5 + p2_8 + -q2_0
  have lower0 : 0 ≤ bit s 0 0 + bit s 0 7 + bit s 1 5 + bit s 2 8 := by
    have := bit_nn s 0 0
    have := bit_nn s 0 7
    have := bit_nn s 1 5
    have := bit_nn s 2 8
    omega
  have upper : -2 * bit s 1 2 - (bit s 0 2 + bit s 1 1) = -1 := by
    linear_combination b0 + -b2 + -p0_1 + -p1_3 + -p2_2 + p2_5 + -p2_9 + q2_0 + q2_2
  have upper0 : 0 ≤ bit s 0 2 + bit s 1 1 := by
    have := bit_nn s 0 2
    have := bit_nn s 1 1
    omega
  omega

end Ex0

namespace Ex1
def c : Fin 15 → Fin 2 := ![1,0,1,0,0,1,1,1,1,0,1,1,1,1,0]
def a : Fin 15 → Fin 5 := ![1,2,2,3,0,4,4,0,0,4,3,1,2,3,1]
def b : Fin 15 → Fin 5 := ![2,4,4,2,3,0,3,4,3,0,1,0,1,2,1]
def q : Fin 2 → ℤ := ![1,2]

lemma ha : ∀ i u, num c a i u = q u := by decide +kernel
lemma hb : ∀ i u, num c b i u = q u := by decide +kernel

lemma block (s : Fin 15 → Fin 5) (hs : is_fair_necklace_splitting c s)
    (h : ∀ i j u, j ≤ 15 → pref a i j + pref b i j = 2 * u → pref s i j = u) : False := by
  have hq := read c q a s ha hs (by decide)
  have b1 := col s 1
  have b14 := col s 14
  have b2 := col s 2
  have b3 := col s 3
  have b4 := col s 4
  have b5 := col s 5
  have b6 := col s 6
  have b7 := col s 7
  have b8 := col s 8
  have b9 := col s 9
  have p0_2 := h 0 2 0 (by decide) (by decide +kernel)
  have p0_3 := h 0 3 0 (by decide) (by decide +kernel)
  have p0_9 := h 0 9 2 (by decide) (by decide +kernel)
  have p1_14 := h 1 14 2 (by decide) (by decide +kernel)
  have p1_15 := h 1 15 3 (by decide) (by decide +kernel)
  have p2_10 := h 2 10 2 (by decide) (by decide +kernel)
  have p2_14 := h 2 14 3 (by decide) (by decide +kernel)
  have p2_15 := h 2 15 3 (by decide) (by decide +kernel)
  have p2_2 := h 2 2 1 (by decide) (by decide +kernel)
  have p2_4 := h 2 4 2 (by decide) (by decide +kernel)
  have p3_2 := h 3 2 0 (by decide) (by decide +kernel)
  have p3_3 := h 3 3 0 (by decide) (by decide +kernel)
  have p3_9 := h 3 9 2 (by decide) (by decide +kernel)
  have p4_1 := h 4 1 0 (by decide) (by decide +kernel)
  have p4_10 := h 4 10 3 (by decide) (by decide +kernel)
  have p4_3 := h 4 3 1 (by decide) (by decide +kernel)
  have q0_0 := hq 0 0
  have q2_0 := hq 2 0
  have q3_0 := hq 3 0
  have c0 : c 0 = 1 := rfl
  have c1 : c 1 = 0 := rfl
  have c2 : c 2 = 1 := rfl
  have c3 : c 3 = 0 := rfl
  have c4 : c 4 = 0 := rfl
  have c5 : c 5 = 1 := rfl
  have c6 : c 6 = 1 := rfl
  have c7 : c 7 = 1 := rfl
  have c8 : c 8 = 1 := rfl
  have c9 : c 9 = 0 := rfl
  have c10 : c 10 = 1 := rfl
  have c11 : c 11 = 1 := rfl
  have c12 : c 12 = 1 := rfl
  have c13 : c 13 = 1 := rfl
  have c14 : c 14 = 0 := rfl
  have q0 : q 0 = 1 := rfl
  have q1 : q 1 = 2 := rfl
  simp +decide [pref,num,sum15,sum5,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,q0,q1] at b1 b14 b2 b3 b4 b5 b6 b7 b8 b9 p0_2 p0_3 p0_9 p1_14 p1_15 p2_10 p2_14 p2_15 p2_2 p2_4 p3_2 p3_3 p3_9 p4_1 p4_10 p4_3 q0_0 q2_0 q3_0
  have lower : 2 * bit s 2 1 - (bit s 0 0 + 2 * bit s 1 3 + 2 * bit s 1 4 + bit s 1 5 + bit s 1 6 + bit s 1 7 + bit s 1 8 + bit s 1 9 + bit s 2 4 + 2 * bit s 2 5 + 2 * bit s 2 6 + 2 * bit s 2 7 + 2 * bit s 2 8 + bit s 3 0 + bit s 4 3 + bit s 4 4 + bit s 4 14) = 1 := by
    linear_combination (-2) * b3 + (-2) * b4 + -b5 + -b6 + -b7 + -b8 + -b9 + -b14 + -p0_2 + -p0_3 + p0_9 + q0_0 + -p1_14 + p1_15 + p2_4 + -p2_10 + p2_14 + -p2_15 + (2) * q2_0 + -p3_2 + -p3_3 + p3_9 + q3_0 + -p4_3 + p4_10
  have lower0 : 0 ≤ bit s 0 0 + 2 * bit s 1 3 + 2 * bit s 1 4 + bit s 1 5 + bit s 1 6 + bit s 1 7 + bit s 1 8 + bit s 1 9 + bit s 2 4 + 2 * bit s 2 5 + 2 * bit s 2 6 + 2 * bit s 2 7 + 2 * bit s 2 8 + bit s 3 0 + bit s 4 3 + bit s 4 4 + bit s 4 14 := by
    have := bit_nn s 0 0
    have := bit_nn s 1 3
    have := bit_nn s 1 4
    have := bit_nn s 1 5
    have := bit_nn s 1 6
    have := bit_nn s 1 7
    have := bit_nn s 1 8
    have := bit_nn s 1 9
    have := bit_nn s 2 4
    have := bit_nn s 2 5
    have := bit_nn s 2 6
    have := bit_nn s 2 7
    have := bit_nn s 2 8
    have := bit_nn s 3 0
    have := bit_nn s 4 3
    have := bit_nn s 4 4
    have := bit_nn s 4 14
    omega
  have upper : -2 * bit s 2 1 - (bit s 0 1 + bit s 0 2 + bit s 1 1 + bit s 1 2 + bit s 2 4 + bit s 2 9 + bit s 2 14 + bit s 3 1 + bit s 3 2) = -1 := by
    linear_combination -b1 + -b2 + -p2_2 + p2_4 + -q2_0 + -p4_1 + p4_3
  have upper0 : 0 ≤ bit s 0 1 + bit s 0 2 + bit s 1 1 + bit s 1 2 + bit s 2 4 + bit s 2 9 + bit s 2 14 + bit s 3 1 + bit s 3 2 := by
    have := bit_nn s 0 1
    have := bit_nn s 0 2
    have := bit_nn s 1 1
    have := bit_nn s 1 2
    have := bit_nn s 2 4
    have := bit_nn s 2 9
    have := bit_nn s 2 14
    have := bit_nn s 3 1
    have := bit_nn s 3 2
    omega
  omega

end Ex1

lemma pref_eq (x : Fin n → Fin t) (i : Fin t) (j : ℕ) :
    pref x i j = ((univ.filter fun b => b.val < j ∧ x b = i).card : ℤ) := by
  simp [pref,bit,← ite_and]

end NeckExact

open Finset NeckExact in
theorem necklace_exact_prefix_without_support :
    (∃ (c : Fin 9 → Fin 3) (a b : Fin 9 → Fin 3),
      is_fair_necklace_splitting c a ∧ is_fair_necklace_splitting c b ∧
      ∀ s : Fin 9 → Fin 3, is_fair_necklace_splitting c s →
      ∃ (i : Fin 3) (j : ℕ) (u : ℤ), j ≤ 9 ∧
        ((univ.filter fun b' => b'.val < j ∧ a b' = i).card : ℤ) +
          ((univ.filter fun b' => b'.val < j ∧ b b' = i).card : ℤ) = 2 * u ∧
        ((univ.filter fun b' => b'.val < j ∧ s b' = i).card : ℤ) ≠ u) ∧
    (∃ (c : Fin 15 → Fin 2) (a b : Fin 15 → Fin 5),
      is_fair_necklace_splitting c a ∧ is_fair_necklace_splitting c b ∧
      ∀ s : Fin 15 → Fin 5, is_fair_necklace_splitting c s →
      ∃ (i : Fin 5) (j : ℕ) (u : ℤ), j ≤ 15 ∧
        ((univ.filter fun b' => b'.val < j ∧ a b' = i).card : ℤ) +
          ((univ.filter fun b' => b'.val < j ∧ b b' = i).card : ℤ) = 2 * u ∧
        ((univ.filter fun b' => b'.val < j ∧ s b' = i).card : ℤ) ≠ u) := by
  constructor
  · refine ⟨Ex0.c,Ex0.a,Ex0.b,fair _ _ _ Ex0.ha,fair _ _ _ Ex0.hb,?_⟩
    intro s hs
    by_contra! h
    apply Ex0.block s hs
    intro i j u hj he
    rw [pref_eq,pref_eq] at he
    rw [pref_eq]
    exact h i j u hj he
  · refine ⟨Ex1.c,Ex1.a,Ex1.b,fair _ _ _ Ex1.ha,fair _ _ _ Ex1.hb,?_⟩
    intro s hs
    by_contra! h
    apply Ex1.block s hs
    intro i j u hj he
    rw [pref_eq,pref_eq] at he
    rw [pref_eq]
    exact h i j u hj he
