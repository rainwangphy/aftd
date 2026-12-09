import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.StraightLine
import AFTD.Kb.GameTheoryEconomics.StraightCutOpenCell
import AFTD.Kb.GameTheoryEconomics.CutSignOfMemClosure
import AFTD.Kb.GameTheoryEconomics.PlanarNecklaceRadialWitness
import AFTD.Kb.GameTheoryEconomics.PlanarNecklaceRadialWitnessNoTwoCuts

/-!
# not_planar_necklace_k_sub_one_cuts

Topic: fair_division   Node: 2c06af69085a

Provenance: original. Related work: refutes `planar_necklace_k_sub_one_cuts`

The statement `planar_necklace_k_sub_one_cuts` is false: The statement is false for k = 3 and the 6 collinear points P = {(0,0), (1,0), (2,0), (3,0), (4,0), (5,0)} on the x-axis, colored red for x < 3 and blue for x ≥ 3 (so exactly 3 red and 3 blue points). Both color counts are divisible by 3, so each of the 3 agents must receive exactly 1 red and 1 blue point. The statement asserts there exist m < 3 straight lines (i.e. m ≤ 2) and an assignment of points to incident open cells.

This is impossible:
1. If m < 2, there are at most 2^m ≤ 2 open cells, which can be owned by at most 2 agents. Since every agent must receive at least 2 points (1 red, 1 blue), at least 3 distinct agents must receive points, contradiction.
2. If m = 2, let the two lines be L_0, L_1:
   - If both lines coincide with the carrier line y = 0, the two mixed cells (+, -) and (-, +) are empty, so at most 2 nonempty cells exist, serving at most 2 agents.
   - If exactly one line is the carrier line y = 0 (say L_0), the second line L_1 intersects the x-axis at at most one point x = t (or not at all). For all points with x < t, their incident cells must have the side corresponding to x < t; there are only 2 such cells. For all points with x > t, there are only 2 incident cells. Since red points are at x ∈ {0, 1, 2} and blue points are at x ∈ {3, 4, 5}:
     * If t ≤ 2.5, all 3 blue points have x > t, so all 3 blue points are incident only to the 2 cells with x > t. Since each cell is owned by a single agent, at most 2 agents can receive blue points, so the 3rd agent receives 0 blue points.
     * If t ≥ 2.5, all 3 red points have x < t, so all 3 red points are incident only to the 2 cells with x < t. At most 2 agents can receive red points, so the 3rd agent receives 0 red points.
   - If neither line is the carrier line y = 0, each line intersects the x-axis at at most one point, partitioning the x-axis into at most 3 intervals. A complete case analysis and exhaustive check (experiment 53816) shows that no fair partition exists, as any prefix containing a blue point contains all 3 red points, and any suffix containing a red point contains all 3 blue points.

Therefore, 6 collinear points colored RRRBBB cannot be split among 3 agents using fewer than 3 cuts.
-/

theorem not_planar_necklace_k_sub_one_cuts : ¬ (∀ (k : ℕ) (hk : 2 ≤ k)
    (P : Finset (ℝ × ℝ)) (red : (ℝ × ℝ) → Bool)
    (hd : ∀ c : Bool, k ∣ (P.filter (fun p => red p = c)).card), ∃ (m : ℕ) (_ : m < k) (L : Fin m → StraightLine)
      (owner : (Fin m → Bool) → Fin k) (cell : (ℝ × ℝ) → Fin m → Bool),
      (∀ p ∈ P, p ∈ closure (straight_cut_open_cell L (cell p))) ∧
      ∀ (i : Fin k) (c : Bool),
        (P.filter (fun p => owner (cell p) = i ∧ red p = c)).card =
          (P.filter (fun p => red p = c)).card / k) := by
  classical
  intro hall
  let coord (i : ℕ) : ℤ × ℤ := planar_necklace_radial_witness[i]?.getD (0,0)
  let p (i : ℕ) : ℝ × ℝ := (((coord i).1 : ℝ), ((coord i).2 : ℝ))
  let P := (Finset.range 21).image p
  have hinj₀ : Function.Injective (fun i : Fin 21 => coord i.val) := by
    unfold coord
    decide
  have hinj : Set.InjOn p (Finset.range 21 : Finset ℕ) := by
    intro i hi j hj he
    have he' : coord i = coord j := by
      apply Prod.ext
      · exact_mod_cast (show (((coord i).1 : ℝ)) = (((coord j).1 : ℝ)) from congrArg Prod.fst he)
      · exact_mod_cast (show (((coord i).2 : ℝ)) = (((coord j).2 : ℝ)) from congrArg Prod.snd he)
    exact congrArg Fin.val (@hinj₀ ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩ he')
  let red (q : ℝ × ℝ) := decide (q ∈ (Finset.range 3).image p)
  have red_at {i : ℕ} (hi : i ∈ Finset.range 21) : red (p i) = decide (i < 3) := by
    apply decide_eq_decide.mpr
    constructor
    · rintro h
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
      have eq := hinj (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) hi e
      simpa [eq] using Finset.mem_range.mp hj
    · intro h
      exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h,rfl⟩
  have count (g : (ℝ × ℝ) → Prop) [DecidablePred g] :
      (P.filter g).card = ((Finset.range 21).filter (fun i => g (p i))).card := by
    unfold P
    rw [Finset.filter_image,Finset.card_image_of_injOn]
    exact fun i hi j hj => hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have colorfilter (c : Bool) :
      ((Finset.range 21).filter (fun i => red (p i) = c)) =
      ((Finset.range 21).filter (fun i => decide (i < 3) = c)) := by
    apply Finset.filter_congr
    intro i hi
    rw [red_at hi]
  have colorcard (c : Bool) : (P.filter (fun q => red q = c)).card = (if c then 3 else 18) := by
    rw [count, colorfilter]
    cases c <;> decide
  obtain ⟨m,hm,L,o,cell,hcl,hfair⟩ := hall 3 (by decide) P red (by intro c; rw [colorcard]; cases c <;> decide)
  have surj : Function.Surjective o := by
    intro g
    have hg := hfair g true
    rw [colorcard] at hg
    change _ = 1 at hg
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (fun q => o (cell q) = g ∧ red q = true)).card)
    exact ⟨cell q, (Finset.mem_filter.mp hq).2.1⟩
  have hc : 3 ≤ 2^m := by simpa using Fintype.card_le_of_surjective o surj
  have he : m = 2 := by interval_cases m <;> first | rfl | norm_num at hc
  subst m
  let s (i : ℕ) := cell (p i)
  let g (i : ℕ) := o (s i)
  have fair (j : Fin 3) (c : Bool) :
      ((((Finset.range 21).filter (fun i => decide (i<3) = c)).filter (fun i => g i = j))).card =
        (if c then 1 else 6) := by
    have h := hfair j c
    rw [count, colorcard] at h
    rw [← colorfilter, Finset.filter_filter]
    have e : ((Finset.range 21).filter (fun i => red (p i) = c ∧ g i = j)) =
        ((Finset.range 21).filter (fun i => o (cell (p i)) = j ∧ red (p i) = c)) :=
      Finset.filter_congr (fun _ _ => and_comm)
    rw [e,h]
    cases c <;> rfl
  have distinct {i j : ℕ} (hi : i < 3) (hj : j < 3) (hn : i ≠ j) : g i ≠ g j := by
    intro he
    have h := fair (g j) true
    have sub : ({i,j} : Finset ℕ) ⊆ (((Finset.range 21).filter (fun t => decide (t<3) = true)).filter (fun t => g t = g j)) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with ht | ht
      · subst t; simp [he,hi,show i < 21 by omega]
      · have := Finset.mem_singleton.mp ht; subst t; simp [hj,show j < 21 by omega]
    have hcard := Finset.card_le_card sub
    rw [Finset.card_pair hn, h] at hcard
    exact absurd hcard (by decide)
  apply planar_necklace_radial_witness_no_two_cuts L s o
  · intro i hi j
    have h := cut_sign_of_mem_closure L (s i) (p i)
      (hcl _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)) j
    change (if s i j then 0 ≤ (L j).cut (p i) else (L j).cut (p i) ≤ 0)
    cases e : s i j
    · exact h.2 e
    · exact h.1 e
  refine ⟨distinct (by decide) (by decide) (by decide), distinct (by decide) (by decide) (by decide),
          distinct (by decide) (by decide) (by decide), ?_⟩
  intro j
  have h := fair j false
  have E : (Finset.range 21).filter (fun i => decide (i<3) = false) =
    (Finset.range 18).image (fun t : ℕ => t+3) := by decide
  rw [E,Finset.filter_image,Finset.card_image_of_injective _ (fun _ _ h => by omega)] at h
  have hconv := List.Nodup.card_eq_countP (List.nodup_range (n := 18)) (P := fun i => g (i+3) = j)
  rw [List.toFinset_range,List.countP_eq_length_filter] at hconv
  exact hconv.symm.trans h
