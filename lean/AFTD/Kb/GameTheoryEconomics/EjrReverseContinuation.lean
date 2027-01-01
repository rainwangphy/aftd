import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrReverseWindowInvariant

/-!
# ejr_reverse_continuation

Topic: social_choice   Node: 1de9f69400aa

Provenance: helper lemma. OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare the unfiltered reverse rule in Proposition 2 of https://www.cse.unsw.edu.au/~haziz/invseqpav.pdf and arXiv:2609.35331. Experiments 97796, 97809 and 97816. See state/campaigns/ejr_committee_monotone_chain_exists/backward.md.

Let q be a natural number, possibly zero and r=40q. In each of r rows a group H of 10q voters approves 2q candidates together with one leaf voter, and one further link together with a common center of two voters. The center has another 4q candidates each shared with its own six voters. These are all approvals. The electorate N is r(10q+1)+24q+2 and there are m=r(2q+1)+4q candidates. Use counts p per row from 0 to 2q for the leaf candidates, b per row from 0 to 1 for the links and d from 0 to 4q for the other center candidates. The center has h=d+sum b hits. Size s sums all counts and inclusion compares them coordinatewise. Removing a present candidate loses 10q/(p+b)+1/p in its row for a leaf candidate, 10q/(p+b)+2/h for a link and 6+2/h for an extra center candidate, exactly its harmonic score loss. From every count vector x within capacities there exists a nested sequence through all sizes from its size down to zero, starting at x and removing a minimum loss candidate at each step.
-/

open Finset EJRBackward
namespace EJRBackward

theorem subtractOne {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (hi : 0 < f i) :
    ∃ g : Fin n → ℕ, g ≤ f ∧ g i < f i ∧ (∑ j, g j) + 1 = ∑ j, f j := by
  let g := fun j => if j = i then f j - 1 else f j
  refine ⟨g, fun j => ?_, by simp [g]; omega, ?_⟩
  · unfold g
    split
    · exact Nat.sub_le _ _
    · exact le_rfl
  · have e : ∑ j, (g j + if j = i then 1 else 0) = ∑ j, f j := by
      apply sum_congr rfl
      intro j _
      unfold g
      by_cases h : j = i
      · subst j; simp; omega
      simp [h]
    simpa [sum_add_distrib] using e

theorem nextMove {q : ℕ} (x : State q) (cx : capacity x) (hc : 0 < count x) :
    ∃ y : State q, below y x ∧ count x = count y + 1 ∧ capacity y ∧ move x y := by
  let P := (univ.filter (fun i => 0 < x.p i)).image (priceP x)
  let B := (univ.filter (fun i => 0 < x.b i)).image (priceB x)
  let D : Finset ℚ := if 0 < x.d then {priceD x} else ∅
  let S := (P ∪ B) ∪ D
  have mem (c : ℚ) : c ∈ S ↔
      (∃ i, 0 < x.p i ∧ priceP x i = c) ∨
      (∃ i, 0 < x.b i ∧ priceB x i = c) ∨ 0 < x.d ∧ priceD x = c := by
    by_cases h : 0 < x.d <;> simp [S, P, B, D, h, eq_comm]
    exact or_comm.trans or_assoc
  have ne : S.Nonempty := by
    by_cases h : ∃ i, 0 < x.p i
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, (mem _).mpr (Or.inl ⟨i,hi,rfl⟩)⟩
    by_cases g : ∃ i, 0 < x.b i
    · obtain ⟨i, hi⟩ := g
      exact ⟨_, (mem _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))⟩
    have p (i) : x.p i = 0 := Nat.eq_zero_of_not_pos (fun e => h ⟨i,e⟩)
    have b (i) : x.b i = 0 := Nat.eq_zero_of_not_pos (fun e => g ⟨i,e⟩)
    simp [count, hub, p, b] at hc
    exact ⟨_, (mem _).mpr (Or.inr (Or.inr ⟨hc,rfl⟩))⟩
  obtain ⟨c, hm, hl⟩ := exists_min_image S id ne
  have best : minimumCost x c :=
    ⟨fun i hi => hl _ ((mem _).mpr (Or.inl ⟨i,hi,rfl⟩)),
      fun i hi => hl _ ((mem _).mpr (Or.inr (Or.inl ⟨i,hi,rfl⟩))),
      fun hd => hl _ ((mem _).mpr (Or.inr (Or.inr ⟨hd,rfl⟩)))⟩
  rcases (mem c).mp hm with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨hd,rfl⟩
  · obtain ⟨f,hf,hu,hs⟩ := subtractOne x.p i hi
    refine ⟨⟨f,x.b,x.d⟩, ⟨le_rfl,hf,le_rfl⟩, ?_,
      ⟨cx.1,fun j => (hf j).trans (cx.2.1 j),cx.2.2⟩, Or.inl ⟨i,hu,best⟩⟩
    simp only [count, hub]
    omega
  · obtain ⟨f,hf,hu,hs⟩ := subtractOne x.b i hi
    refine ⟨⟨x.p,f,x.d⟩, ⟨le_rfl,le_rfl,hf⟩, ?_,
      ⟨cx.1,cx.2.1,fun j => (hf j).trans (cx.2.2 j)⟩, Or.inr (Or.inl ⟨i,hu,best⟩)⟩
    simp only [count, hub]
    omega
  · refine ⟨⟨x.p,x.b,x.d-1⟩, ⟨Nat.sub_le _ _,le_rfl,le_rfl⟩, ?_,
      ⟨(Nat.sub_le _ _).trans cx.1,cx.2⟩, Or.inr (Or.inr ⟨Nat.sub_lt hd one_pos,best⟩)⟩
    simp only [count, hub]
    omega

end EJRBackward

theorem ejr_reverse_continuation {q : ℕ} (x : EJRBackward.State q)
    (cx : capacity x) : ∃ F : ℕ → EJRBackward.State q,
    F (count x) = x ∧ (∀ k ≤ count x, capacity (F k) ∧ count (F k) = k) ∧
    ∀ k < count x, below (F k) (F (k+1)) ∧ EJRBackward.move (F (k+1)) (F k) := by
  generalize hh : count x = m
  induction m generalizing x with
  | zero =>
    exact ⟨fun _ => x,rfl,fun k hk => ⟨cx, by change count x = k; omega⟩,fun k hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨y,hb,hc,cy,hm⟩ := nextMove x cx (by omega)
    obtain ⟨F,he,h1,h2⟩ := ih y cy (by omega)
    refine ⟨fun k => if k ≤ n then F k else x, if_neg (by omega), ?_, ?_⟩
    · intro k hk
      dsimp only
      split
      · exact h1 k (by omega)
      · exact ⟨cx,by omega⟩
    · intro k hk
      dsimp only
      rw [if_pos (show k ≤ n by omega)]
      by_cases u : k = n
      · subst k
        rw [he, if_neg (by omega)]
        exact ⟨hb,hm⟩
      rw [if_pos (show k+1 ≤ n by omega)]
      exact h2 k (by omega)
