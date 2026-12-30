import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionSchedule
import AFTD.Kb.Tcs.ColoringProfileProjectionPaired
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileFourContactOptimum
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph

/-!
# coloring_profile_five_paired

Topic: information   Node: c01b7caa08ee

Provenance: original. Related work: OP-4256, IN-3388. Toward coloring_profile_nested_shared_optimum using the deletion method of OP-3937. Related work in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. The latter theorem applies for a large number of rows compared to their maximum size. Rechecked on 2026-12-29. Exact example of two tight contacts from experiment 92369. Even a single ordered terminal comparison after two initial unit steps misses the optimum.

For every natural n>0 set s=(635n,635n,999n,999n,1539n) on Fin 5 and z=1/(2160n). Three claims hold. There are no real B,C with ColoringProjection.Allows z 0 B (s 0), ColoringProjection.Allows z B C (s 1) and ColoringHigh.tests z C ((s 2)z) ((s 3)z) ((s 4)z). There exist a natural q and an injective family A indexed by Fin 5 of subsets of Fin q, covering Fin q with the respective sizes s, such that ColoringAnchor.nested A holds and z satisfies IsGraphIndepRadius for coloring_profile_covered_graph of the image of all indices under A. For every natural q and every family D indexed by Fin 5 of subsets of Fin q of respective sizes s, every r satisfying IsGraphIndepRadius for coloring_profile_covered_graph of the image of all indices under D satisfies z≤r. The lower bound has no injectivity or covering assumption.
-/

open ColoringHigh ColoringProjection ColoringAnchor Finset in
set_option maxHeartbeats 1400000 in
theorem coloring_profile_five_paired (n : ℕ) (hn : 0 < n) :
    let s : Fin 5 → ℕ := ![635*n,635*n,999*n,999*n,1539*n]
    let z : ℝ := 1/(2160*(n:ℝ))
    (¬ ∃ B C : ℝ, Allows z 0 B (s 0) ∧ Allows z B C (s 1) ∧
      tests z C ((s 2:ℝ)*z) ((s 3:ℝ)*z) ((s 4:ℝ)*z)) ∧
    (∃ (q : ℕ) (A : Fin 5 → Finset (Fin q)), Function.Injective A ∧
      (∀ k, (A k).card = s k) ∧ univ.biUnion A = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z ∧ nested A) ∧
    ∀ (q : ℕ) (D : Fin 5 → Finset (Fin q)), (∀ k, (D k).card = s k) →
      ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r → z ≤ r := by
  intro s z
  have pos : 0 < z := by unfold z; positivity
  have nz : (n:ℝ) ≠ 0 := by positivity
  have sc (i : ℕ) : ((i*n:ℕ):ℝ)*z = (i:ℝ)/2160 := by
    rw [Nat.cast_mul]
    unfold z
    field_simp
  have zl : z ≤ 1/2160 := by
    unfold z
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a : s 0 = 635*n := rfl
  have b : s 1 = 635*n := rfl
  have c : s 2 = 999*n := rfl
  have d : s 3 = 999*n := rfl
  have e : s 4 = 1539*n := rfl
  have f : grid z (275/2160) := ⟨275*n,by rw [sc]; norm_num⟩
  have g : grid z (279/2160) := ⟨279*n,by rw [sc]; norm_num⟩
  constructor
  · rintro ⟨B,C,hB,hC,h⟩
    rw [a] at hB
    rw [b] at hC
    simp only [c,d,e,sc] at h
    have j := hB.2.2.2 (275*n) (by omega)
    have k := hC.2.2.2 (274*n) (by omega)
    have l := h _ _ g g le_rfl (by norm_num) (by norm_num) (by norm_num)
    simp only [sc] at j k
    norm_num [chain] at j k l
    linarith only [j,k,l]
  let k : Fin 5 → ℕ := ![275*n,275*n,279*n,279*n,1539*n]
  have v : valid s k 4 := by
    refine ⟨rfl,?_,?_⟩
    · rw [e]
      intro i
      fin_cases i <;> norm_num [k] <;> omega
    · intro i
      fin_cases i <;> norm_num [s,k] <;> omega
  have size (i : Fin 5) : 2 ≤ s i := by
    fin_cases i <;> norm_num [s] <;> omega
  have small (i : Fin 5) : (s i:ℝ)*z < 1 := by
    fin_cases i
    · change ((635*n:ℕ):ℝ)*z < 1
      rw [sc]; norm_num
    · change ((635*n:ℕ):ℝ)*z < 1
      rw [sc]; norm_num
    · change ((999*n:ℕ):ℝ)*z < 1
      rw [sc]; norm_num
    · change ((999*n:ℕ):ℝ)*z < 1
      rw [sc]; norm_num
    · change ((1539*n:ℕ):ℝ)*z < 1
      rw [sc]; norm_num
  apply coloring_profile_projection_schedule size pos small v
  have first : tests z 0 (635/2160) (635/2160) (1-121/2160) := by
    apply ColoringFour.test_four (x:=5/6) (y:=5/6) (w:=11/60) pos f
    all_goals norm_num [ColoringFour.slope4] <;> try linarith
    all_goals have h := le_min pos.le (show (0:ℝ) ≤ 1/60 by norm_num)
    all_goals nlinarith
  have second : tests z (121/2160) (999/2160) (999/2160) (1-621/2160) := by
    apply ColoringFour.test_four (x:=2/3) (y:=2/3) (w:=5/12) pos g
    all_goals norm_num [ColoringFour.slope4] <;> try linarith
    all_goals have h := le_min pos.le (show (0:ℝ) ≤ 1/12 by norm_num)
    all_goals nlinarith
  have p : k 0 = 275*n := rfl
  have q : k 1 = 275*n := rfl
  have r : k 2 = 279*n := rfl
  have w : k 3 = 279*n := rfl
  have path : ColoringSchedule.Path s k z (insert 1 (insert 0 ∅)) (121/2160) := by
    refine ColoringSchedule.Path.pair (i:=0) (j:=1) ColoringSchedule.Path.start
      (by simp) (by simp) (by simp) (by rw [p,q]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try simp only [a,b,p,q,sc]
    all_goals norm_num [chain] <;> try linarith
    all_goals (norm_num at first; exact first)
  have indices : univ.erase (4:Fin 5) = insert 3 (insert 2 (insert 1 (insert 0 ∅))) := by
    decide
  rw [indices,e,sc,show 1-((1539:ℕ):ℝ)/2160=621/2160 by norm_num]
  refine ColoringSchedule.Path.pair (i:=2) (j:=3) path (by simp) (by simp)
    ?_ (by rw [r,w]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mem_insert,notMem_empty,or_false]
    rintro i (rfl|rfl) <;> simp only [p,q,r] <;> omega
  all_goals try simp only [c,d,r,w,sc]
  all_goals norm_num [chain] <;> try linarith
  all_goals (norm_num at second; exact second)
