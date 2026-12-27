import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPositiveUnion
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_one_favorite

Topic: fair_division   Node: f596eb74e28d

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

Four agents with six items have an EF1 allocation with one deletion total per comparison if one singleton is weakly best for every agent and every other singleton lies weakly below empty.
-/

namespace EfRich
open Ef1SmallPairs Finset EfRepeat
variable {v : Profile} {A B C D : Agent} {a b c d : Item}

def Apex (u : Val) (a : Item) := ∀ z, z ≠ a → u {z} ≤ u ∅ ∧ u {z} ≤ u {a}

def Next (u : Val) (a b : Item) := b ≠ a ∧ ∀ z, z ≠ a → u {z} ≤ u {b}

lemma uniquePlay (s : Four A B C D) (h : ∀ i, Apex (v i) a) (fb : Next (v B) a b)
    (hc : Rest a b c) (hd : Rest a b d) (e : c ≠ d)
    (pc : Room (v C) a b c) (pd : Room (v D) a b d) : Solution v :=
  ef1_four_repeated_favorite s ⟨fb.1.symm,hc.1.symm,hd.1.symm,hc.2.symm,hd.2.symm,e⟩
    (fun z za _ => h A z za) (fun z za _ => h B z za) fb.2 pc pd
    (.inl ⟨.inr (h C _ fb.1).1,.inr (h D _ fb.1).1⟩)

lemma uniqueCase (h : ∀ i, Apex (v i) a) : Solution v := by
  have f (i : Agent) : ∃ b, Next (v i) a b := by
    obtain ⟨b,hb,g⟩ := best (n:=4) le_rfl (v i) {a} (by simp)
    exact ⟨b,by simpa using hb,fun z za => g _ (by simp [za])⟩
  choose q hq using f
  by_cases hi : Function.Injective q
  · have s : Four 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
    exact uniquePlay s h (hq 1) (c:=q 2) (d:=q 3)
      ⟨(hq 2).1,hi.ne s.bc.symm⟩ ⟨(hq 3).1,hi.ne s.bd.symm⟩ (hi.ne s.cd)
      (.inr fun z za _ => .inl ((hq 2).2 z za)) (.inr fun z za _ => .inl ((hq 3).2 z za))
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨B,C,eq,ne⟩ := hi
  obtain ⟨A,u⟩ := (show ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j by decide +kernel) B C
  obtain ⟨D,s⟩ := nextAgent u.1 u.2 ne
  obtain ⟨d,hd,gd⟩ := best (n:=4) le_rfl (v D) {a,q B} (card_le_two.trans (by decide))
  obtain ⟨c,hc⟩ := fresh (n:=4) le_rfl {d,a,q B} (card_le_three.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hd hc
  refine uniquePlay s h (hq B) hc.2 hd hc.1 ?_ (.inr fun z za zb => .inl (gd _ (by simp [za,zb])))
  right
  intro z za _
  exact .inr ⟨(h C z za).1,(h C z za).2,by rw [eq]; exact (hq C).2 z za⟩

end EfRich

open EfRich Ef1SmallPairs in
theorem ef1_four_one_favorite (v : Fin 4 → Finset (Fin 6) → ℝ) (a : Fin 6)
    (h : ∀ i z, z ≠ a → v i {z} ≤ v i ∅ ∧ v i {z} ≤ v i {a}) : Solution v := by
  exact uniqueCase h
