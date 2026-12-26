import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1CommonSignPartition

/-!
# ef1_common_sign_except_one

Topic: fair_division   Node: 1b1b1f6eaece

Provenance: original. Related work: OP-4560, arbitrary valuations and the identical-valuation question in Section 6 of https://hexagonmath.org/2612.03439v2. The two-color partition argument starts by pairing singletons on opposite sides of the empty value.

Let n,m be natural numbers with m at most 2n. Given arbitrary real valuations on bundles of m items for n agents, distinguish a single agent d. For each bundle either all agents other than d value it at most as highly as empty or all agents other than d value it at least as highly as empty. At most n items have a singleton valued strictly above empty by some agent other than d and at most n have a singleton valued strictly below empty by some agent other than d. Then a complete allocation to the n agents exists such that for all i,j, i weakly prefers its own bundle to j’s either immediately or after deleting one item of the union from both bundles wherever it occurs.
-/

open Finset

theorem ef1_common_sign_except_one {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (d : Fin n) (hm : m ≤ 2*n)
    (hs : ∀ X, (∀ i ≠ d, v i X ≤ v i ∅) ∨ (∀ i ≠ d, v i ∅ ≤ v i X))
    (hp : (Finset.univ.filter (fun x : Fin m => ∃ i ≠ d, v i ∅ < v i {x})).card ≤ n)
    (hl : (Finset.univ.filter (fun x : Fin m => ∃ i ≠ d, v i {x} < v i ∅)).card ≤ n) :
    ∃ a : Fin m → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  let w (i : Fin n) (X : Finset (Fin m)) := if i = d then (0:ℝ) else v i X
  have hs' (X : Finset (Fin m)) : (∀ i, w i X ≤ w i ∅) ∨ (∀ i, w i ∅ ≤ w i X) := by
    rcases hs X with h|h
    · left
      intro i
      by_cases e : i = d
      · simp [w,e]
      simpa [w,e] using h i e
    right
    intro i
    by_cases e : i = d
    · simp [w,e]
    simpa [w,e] using h i e
  have hp' : (univ.filter (fun x : Fin m => ∃ i, w i ∅ < w i {x})).card ≤ n := by
    apply le_trans _ hp
    apply card_le_card
    intro x hx
    obtain ⟨hu,i,hi⟩ := mem_filter.mp hx
    by_cases e : i = d
    · simp [w,e] at hi
    exact mem_filter.mpr ⟨hu,i,e,by simpa [w,e] using hi⟩
  have hl' : (univ.filter (fun x : Fin m => ∃ i, w i {x} < w i ∅)).card ≤ n := by
    apply le_trans _ hl
    apply card_le_card
    intro x hx
    obtain ⟨hu,i,hi⟩ := mem_filter.mp hx
    by_cases e : i = d
    · simp [w,e] at hi
    exact mem_filter.mpr ⟨hu,i,e,by simpa [w,e] using hi⟩
  obtain ⟨a,ha⟩ := ef1_common_sign_partition w hm hs' hp' hl'
  let A (i : Fin n) := univ.filter (fun g => a g = i)
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => v d (A i)) ⟨d,mem_univ _⟩
  refine ⟨fun g => Equiv.swap d b (a g),fun i j => ?_⟩
  dsimp only
  simp only [Equiv.swap_apply_eq_iff]
  by_cases e : i = d
  · subst i
    rw [Equiv.swap_apply_left]
    exact Or.inl (hb _ (mem_univ _))
  simpa only [w,if_neg e] using ha i (Equiv.swap d b i) (Equiv.swap d b j)
