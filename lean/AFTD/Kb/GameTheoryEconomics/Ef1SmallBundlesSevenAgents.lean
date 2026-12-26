import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1PivotTwoMarks
import AFTD.Kb.GameTheoryEconomics.Ef1FillSingletons

/-!
# ef1_small_bundles_seven_agents

Topic: fair_division   Node: 8aae5834b3d2

Provenance: original. Related work: OP-4560, unrestricted four-agent question. Inspired by Theorem 2 and Table 2 in https://hexagonmath.org/2612.03439v2. The proof concerns all valuations with the stated weak inequalities on small bundles.

For every n between four and seven inclusive, let each of n agents have an arbitrary real set function on n+2 items. Suppose for each agent every bundle of size at most two is worth at most the empty bundle. There is a complete allocation of all items to these agents with the following property for every ordered pair i,j. Agent i weakly prefers its own bundle to j’s, either immediately or after removing a single item from their union from both bundles wherever present.
-/

open Finset

theorem ef1_small_bundles_seven_agents {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 7)
    (v : (Fin n) → Finset (Fin (n + 2)) → ℝ)
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅) :
    ∃ a : (Fin (n + 2)) → (Fin n), ∀ i j : (Fin n),
      let A : (Fin n) → Finset (Fin (n + 2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  by_contra hno
  obtain ⟨q,hq⟩ := ef1_pair_obstruction_forces_star hn v hs hno
  choose r hr hmax using fun i => Ef1SmallPairs.best hn (v i) {q} (by simp)
  have hr' (i : (Fin n)) : r i ≠ q := by simpa using hr i
  obtain ⟨a,b,c,ha,hb,hab,hmark⟩ := ef1_pivot_two_marks hn hu q r hr'
  let T : Finset (Fin (n + 2)) := {q,a,b}
  let E : Finset (Fin (n + 2)) := univ \ T
  let F : Finset (Fin n) := univ.erase c
  let D := F.filter (fun i => r i ∈ E)
  have hc : F.card = E.card := by
    have ht : T.card = 3 := by simp [T,ha.symm,hb.symm,hab]
    unfold F E
    rw [card_erase_of_mem (mem_univ _), card_sdiff_of_subset (subset_univ _),
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hd (i : (Fin n)) (h : i ∈ D) : i ≠ c ∧ r i ≠ q ∧ r i ≠ a ∧ r i ≠ b := by
    simpa [D,F,E,T] using h
  obtain ⟨f,hf,hfix,hin,hsu⟩ := ef1_fill_singletons F E hc D (filter_subset _ _) r
    (fun _ h => (mem_filter.mp h).2)
    (fun i hi j hj => hmark i j (hd i hi).1 (hd j hj).1
      (hd i hi).2.2.1 (hd i hi).2.2.2)
  have hout (i : (Fin n)) (hi : i ∈ F) : f i ∉ T := (mem_sdiff.mp (hf i hi)).2
  let X (i : (Fin n)) := if i = c then T else {f i}
  have xc : X c = T := by simp [X]
  have xs (i : (Fin n)) (hi : i ∈ F) : X i = {f i} := by simp [X,(mem_erase.mp hi).1]
  have splitX (i : (Fin n)) : i = c ∨ i ∈ F := by
    by_cases h : i = c
    · exact Or.inl h
    exact Or.inr (by simp [F,h])
  apply hno
  apply Ef1SmallPairs.realize X
  · intro g
    by_cases hg : g ∈ T
    · refine ⟨c, by simpa [xc] using hg, fun i hi => ?_⟩
      dsimp only at hi
      rcases splitX i with e|h
      · exact e
      rw [xs i h,mem_singleton] at hi
      exact (hout i h (hi ▸ hg)).elim
    obtain ⟨i,hi,he⟩ := hsu g (by simp [E,hg])
    refine ⟨i, by simp [xs i hi,he], fun j hj => ?_⟩
    dsimp only at hj
    rcases splitX j with e|h
    · rw [e,xc] at hj
      exact (hg hj).elim
    rw [xs j h,mem_singleton] at hj
    exact hin j h i hi (hj.symm.trans he.symm)
  intro i j
  rcases splitX i with e|hi
  · rw [e,xc]
    rcases splitX j with d|hj
    · rw [d,xc]; exact Or.inl le_rfl
    rw [xs j hj]
    have hj' : f j ≠ q ∧ f j ≠ a ∧ f j ≠ b := by simpa [T] using hout j hj
    have he : T.erase b = {q,a} := by
      unfold T
      rw [erase_insert_of_ne hb.symm,erase_insert_of_ne hab]
      simp
    exact Or.inr (Or.inl ⟨b,by simp [T],by
      rw [he]; exact ((hq a ha c).1 (f j) (by simp [hj'.1,hj'.2.1])).le⟩)
  rw [xs i hi]
  rcases splitX j with d|hj
  · rw [d,xc]
    have hi' : f i ≠ q ∧ f i ≠ a ∧ f i ≠ b := by simpa [T] using hout i hi
    have he : T.erase q = {a,b} := by simp [T,ha.symm,hb.symm]
    refine Or.inr (Or.inr ⟨q,by simp [T],?_⟩)
    rw [he]
    apply le_of_lt
    apply (hq (f i) hi'.1 i).2 {a,b} (card_eq_two.mpr ⟨a,b,hab,rfl⟩)
      (by simp [ha.symm,hb.symm]) (by simp [hi'.2.1,hi'.2.2])
    intro z hz
    have hz' := hmax i z (by simp [hz])
    by_cases hrab : r i ∈ ({a,b} : Finset (Fin (n + 2)))
    · exact Or.inr ⟨r i,hrab,hz'⟩
    have he' : r i ∈ E := by
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_insert.mp h).elim (hr' i) hrab⟩
    exact Or.inl (by rwa [hfix i (mem_filter.mpr ⟨hi,he'⟩)])
  rw [xs j hj]
  exact Ef1SmallPairs.single _ (hs i _ (by simp))
