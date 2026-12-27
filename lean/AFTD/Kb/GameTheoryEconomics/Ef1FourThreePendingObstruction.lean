import AFTD.Prelude

/-!
# ef1_four_three_pending_obstruction

Topic: fair_division   Node: d849b8aaa4fe

Provenance: helper lemma. Test of stability for the local route toward ef1_arbitrary_valuations_four_agents, modeled on Lemmas 4–5 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Only the fixed-base extension is obstructed.

There is a common valuation of seven items and a partition of items 3 to 6 into four fixed slots such that item 0 added to any slot p makes p uniquely best. Then placing just item 1 makes its destination uniquely best, and placing just item 2 instead gives unique best slots which vary with its destination. Yet no placement of all three items 0,1,2 extends these fixed slots to an EF1 matching, even with one deletion from either bundle including the fixed items.
-/

namespace EfFixed
open Finset

abbrev Bundles := Fin 4 → Finset (Fin 7)

def addAt (B : Bundles) (g : Fin 7) (p k : Fin 4) :=
  if k = p then insert g (B k) else B k

def Best (v : Finset (Fin 7) → ℝ) (B : Bundles) (p : Fin 4) :=
  ∀ k, k ≠ p → v (B k) < v (B p)

def Good (v : Finset (Fin 7) → ℝ) (B : Bundles) :=
  ∃ σ : Equiv.Perm (Fin 4), ∀ i j,
    v (B j) ≤ v (B (σ i)) ∨
    ∃ g ∈ B (σ i) ∪ B j, v ((B j).erase g) ≤ v ((B (σ i)).erase g)

def base (k : Fin 4) : Finset (Fin 7) :=
  if k = 3 then {5,6} else if k = 2 then {3,4} else ∅

def val (B : Finset (Fin 7)) : ℕ :=
  if 1 ∈ B then 5 else if 0 ∈ B then (if 2 ∈ B then 0 else 4)
  else if 5 ∈ B ∨ 6 ∈ B then 3 else if 3 ∈ B ∨ 4 ∈ B then 2 else 1

noncomputable def pref (B : Finset (Fin 7)) : ℝ := val B

def runner (x : Fin 4) : Fin 4 := if x = 3 then 2 else 3

lemma bestX (x : Fin 4) : Best pref (addAt base 0 x) x := by
  intro k hk
  unfold pref
  exact_mod_cast (show ∀ x k : Fin 4, k ≠ x →
    val (addAt base 0 x k) < val (addAt base 0 x x) from by decide +kernel) x k hk

lemma bestY (x y : Fin 4) : Best pref (addAt (addAt base 0 x) 1 y) y := by
  intro k hk
  unfold pref
  exact_mod_cast (show ∀ x y k : Fin 4, k ≠ y →
    val (addAt (addAt base 0 x) 1 y k) < val (addAt (addAt base 0 x) 1 y y)
    from by decide +kernel) x y k hk

lemma bestZ (x z : Fin 4) :
    Best pref (addAt (addAt base 0 x) 2 z) (if z = x then runner x else x) := by
  intro k hk
  unfold pref
  exact_mod_cast (show ∀ x z k : Fin 4, k ≠ (if z = x then runner x else x) →
    val (addAt (addAt base 0 x) 2 z k) <
    val (addAt (addAt base 0 x) 2 z (if z = x then runner x else x))
    from by decide +kernel) x z k hk

def F (x y z : Fin 4) : Bundles := addAt (addAt (addAt base 0 x) 1 y) 2 z

def score (x y z k d : Fin 4) : ℕ :=
  if d ≠ 1 ∧ k = y then 5 else if d ≠ 0 ∧ k = x then
    (if d ≠ 2 ∧ k = z then 0 else 4)
  else if k = 3 then 3 else if k = 2 then 2 else 1

def code (g : Fin 7) : Fin 4 :=
  if g = 0 then 0 else if g = 1 then 1 else if g = 2 then 2 else 3

lemma evalF (x y z k : Fin 4) : val (F x y z k) = score x y z k 3 := by
  unfold F val addAt base score
  split_ifs <;> simp_all

lemma evalErase (x y z k : Fin 4) (g : Fin 7) :
    val ((F x y z k).erase g) = score x y z k (code g) := by
  have hm (a : Fin 7) : a ∈ F x y z k ↔
      (a = 2 ∧ k = z) ∨ (a = 1 ∧ k = y) ∨ (a = 0 ∧ k = x) ∨ a ∈ base k := by
    unfold F addAt
    split_ifs <;> simp_all <;> grind
  have hb : (5 : Fin 7) ∈ ((F x y z k).erase g) ∨ (6 : Fin 7) ∈ ((F x y z k).erase g) ↔ k = 3 := by
    simp [hm,base]
    split_ifs <;> simp_all <;> grind
  have hc : (3 : Fin 7) ∈ ((F x y z k).erase g) ∨ (4 : Fin 7) ∈ ((F x y z k).erase g) ↔ k = 2 := by
    simp [hm,base]
    split_ifs <;> simp_all <;> grind
  have h0 : code g ≠ 0 ↔ 0 ≠ g := by unfold code; split_ifs <;> grind
  have h1 : code g ≠ 1 ↔ 1 ≠ g := by unfold code; split_ifs <;> grind
  have h2 : code g ≠ 2 ↔ 2 ≠ g := by unfold code; split_ifs <;> grind
  simp only [val,score,hb,hc,h0,h1,h2]
  have hbase : (0 : Fin 7) ∉ base k ∧ (1 : Fin 7) ∉ base k ∧ (2 : Fin 7) ∉ base k := by
    unfold base; split_ifs <;> decide
  simp [hm,hbase.1,hbase.2.1,hbase.2.2]

set_option maxHeartbeats 800000 in
lemma witness : ∀ x y z : Fin 4, ∃ p q : Fin 4, ∀ d : Fin 4,
    score x y z q d < score x y z p d := by decide +kernel

lemma fail (x y z : Fin 4) : ¬ Good pref (F x y z) := by
  obtain ⟨p,q,h⟩ := witness x y z
  rintro ⟨σ,hσ⟩
  specialize hσ (σ.symm q) p
  rw [Equiv.apply_symm_apply] at hσ
  rcases hσ with h₀|⟨g,_,hg⟩
  · apply (lt_irrefl (pref (F x y z p)))
    refine lt_of_le_of_lt h₀ ?_
    unfold pref
    rw [evalF,evalF]
    exact_mod_cast h 3
  · apply (lt_irrefl (pref ((F x y z p).erase g)))
    refine lt_of_le_of_lt hg ?_
    unfold pref
    rw [evalErase,evalErase]
    exact_mod_cast h (code g)
end EfFixed

open EfFixed in
theorem ef1_four_three_pending_obstruction :
    ∃ (v : Finset (Fin 7) → ℝ) (A : Bundles),
      (∀ g, g < 3 → ∀ k, g ∉ A k) ∧
      (∀ g, 3 ≤ g → ∃! k, g ∈ A k) ∧
      ∀ p : Fin 4,
        let B := addAt A 0 p
        Best v B p ∧
        (∀ q, Best v (addAt B 1 q) q) ∧
        (∃ b : Fin 4 → Fin 4, (∀ q, Best v (addAt B 2 q) (b q)) ∧
          ¬ ∃ s, ∀ q, b q = s) ∧
        ∀ q r, ¬ Good v (addAt (addAt B 1 q) 2 r) := by
  refine ⟨pref,base,by decide +kernel,?_,fun p =>
    ⟨bestX p,bestY p,⟨_,bestZ p,?_⟩,fail p⟩⟩
  · unfold ExistsUnique
    decide +kernel
  · exact (show ∀ p : Fin 4, ¬ ∃ s : Fin 4, ∀ q : Fin 4,
      (if q = p then runner p else p) = s from by decide) p
