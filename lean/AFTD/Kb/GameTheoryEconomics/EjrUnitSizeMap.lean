import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_unit_size_map

Topic: social_choice   Node: cca726a3417d

Provenance: original. Related work: OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

For a profile A of approval ballots on m candidates, a size map assigns to each committee W a natural target t(W) at most m, monotonically under inclusion. A fixed EJR committee has exactly t(W) members and satisfies EJR at that size. Assume at least one voter. If inserting any one candidate in any committee raises its target by at most one, then there exists a fixed EJR committee.
-/

namespace EJRSizeMap
open Finset EJRHarm
variable {n m : ℕ}
abbrev Panel (m : ℕ) := Finset (Fin m)
def net (A : Fin n → Panel m) (W : Panel m) := score A W - (n : ℚ) * harmonic W.card
lemma crosses (t : Panel m → ℕ) (ht : Monotone t) (cap : ∀ W, t W ≤ m) :
    ∃ W, t W = W.card := by
  classical
  let S := univ.filter (fun W : Panel m => t W ≤ W.card)
  have whole : univ ∈ S := mem_filter.mpr ⟨mem_univ _,by simpa using cap univ⟩
  obtain ⟨W,hW,minW⟩ := exists_min_image S Finset.card ⟨_,whole⟩
  refine ⟨W,le_antisymm (mem_filter.mp hW).2 ?_⟩
  by_contra! h
  obtain ⟨c,hc⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  have e := card_erase_of_mem hc
  have le := ht (erase_subset c W)
  have sm := minW (W.erase c) (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  omega
lemma pick (A : Fin n → Panel m) (t : Panel m → ℕ) (ht : Monotone t)
    (cap : ∀ W, t W ≤ m) :
    ∃ W, t W = W.card ∧
      (∀ V, t V = V.card → net A V ≤ net A W) ∧
      (∀ V, t V = V.card → V.card < W.card → net A V < net A W) := by
  classical
  let S := univ.filter (fun W : Panel m => t W = W.card)
  obtain ⟨U,hu⟩ := crosses t ht cap
  obtain ⟨X,hX,maxX⟩ := exists_max_image S (net A) ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  let T := S.filter (fun W => net A W = net A X)
  obtain ⟨W,hW,minW⟩ := exists_min_image T Finset.card ⟨X,mem_filter.mpr ⟨hX,rfl⟩⟩
  obtain ⟨sw,eq⟩ := mem_filter.mp hW
  have best (V : Panel m) (hv : t V = V.card) : net A V ≤ net A W :=
    (maxX V (mem_filter.mpr ⟨mem_univ _,hv⟩)).trans eq.ge
  refine ⟨W,(mem_filter.mp sw).2,best,?_⟩
  intro V hv lt
  refine lt_of_le_of_ne (best V hv) ?_
  intro tie
  exact lt.not_ge (minW V (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,tie.trans eq⟩))

lemma loss_le (A : Fin n → Panel m) {W U : Panel m} (h : W ⊆ U)
    {d : Fin m} (hd : d ∈ W) : loss A U d ≤ loss A W d := by
  have f (X : Panel m) (hx : d ∈ X) : loss A X d =
      ∑ i, ((A i ∩ ({d} : Panel m)).card : ℚ) / ((A i ∩ X).card : ℚ) := by
    rw [← sum_loss A X {d} (singleton_subset_iff.mpr hx),sum_singleton]
  rw [f U (h hd),f W hd]
  apply sum_le_sum
  intro i _
  by_cases ha : d ∈ A i
  · have pos : 0 < (A i ∩ W).card := card_pos.mpr ⟨d,mem_inter.mpr ⟨ha,hd⟩⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast card_le_card (Finset.inter_subset_inter (Subset.refl _) h))
  · simp [ha]
lemma removal (A : Fin n → Panel m) (W : Panel m) (size : 0 < W.card)
    {d : Fin m} (hd : d ∈ W) (good : net A (W.erase d) < net A W) :
    (n : ℚ) / W.card < loss A W d := by
  unfold net at good
  rw [card_erase_of_mem hd] at good
  have eq : (n : ℚ) / W.card =
      n * (harmonic W.card - harmonic (W.card - 1)) := by
    rw [removed _ size]; ring
  unfold loss
  rw [eq]
  linarith

lemma strict_insertion (A : Fin n → Panel m) (hn : 0 < n) {W : Panel m} (pos : 0 < W.card)
    {c : Fin m} (hc : c ∉ W)
    (gain : score A W + (n : ℚ)/W.card ≤ score A (insert c W)) :
    net A W < net A (insert c W) := by
  have den : (n : ℚ)/(W.card+1) < (n : ℚ)/W.card :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  unfold net
  rw [card_insert_of_notMem hc,harmonic_succ,Nat.cast_succ]
  rw [div_eq_mul_inv] at den
  linarith
lemma force_jump (A : Fin n → Panel m) (hn : 0 < n) (t : Panel m → ℕ) (ht : Monotone t)
    (W : Panel m) (fix : t W = W.card)
    (best : ∀ V, t V = V.card → net A V ≤ net A W)
    (tie : ∀ V, t V = V.card → V.card < W.card → net A V < net A W)
    (fail : ¬ is_ejr_committee A (t W) W) :
    (∃ c ∉ W, t W + 2 ≤ t (insert c W) ∧
      score A W + (n : ℚ)/W.card ≤ score A (insert c W)) ∨
    (∃ d ∈ W, t (W.erase d) + 2 ≤ t W ∧ loss A W d ≤ (n : ℚ)/W.card) := by
  rw [fix] at fail
  obtain ⟨r,hr,G,g,bad⟩ : ∃ r, 1 ≤ r ∧ ∃ G, is_ejr_cohesive_group A W.card r G ∧
      ∀ i ∈ G, (A i ∩ W).card < r := by
    by_contra! h
    exact fail ⟨rfl,h⟩
  have pos : 0 < W.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos hr hn) g.1)
  obtain ⟨c,hc,gain⟩ := breach A hn hr G g bad
  by_cases jump : t W + 2 ≤ t (insert c W)
  · exact Or.inl ⟨c,hc,jump,gain⟩
  right
  by_contra! no
  let U := insert c W
  have wu : W ⊆ U := subset_insert _ _
  have size : U.card = W.card + 1 := card_insert_of_notMem hc
  have val : t U = W.card := by
    have hne : t U ≠ U.card := fun e =>
      (strict_insertion A hn pos hc gain).not_ge (best U e)
    have lb := ht wu
    change ¬t W + 2 ≤ t U at jump
    omega
  have paid (d : Fin m) (hd : d ∈ W) (cheap : loss A W d ≤ (n : ℚ)/W.card) :
      (n : ℚ)/W.card ≤ loss A U d := by
    have nfix : t (W.erase d) ≠ (W.erase d).card := by
      intro e
      exact cheap.not_gt (removal A W pos hd (tie _ e (card_erase_lt_of_mem hd)))
    have big : ¬ t (W.erase d) + 2 ≤ t W := fun h => cheap.not_gt (no d hd h)
    have card := card_erase_of_mem hd
    have upper := ht (erase_subset d W)
    have same : t (W.erase d) = W.card := by omega
    have sub : W.erase d ⊆ U.erase d := erase_subset_erase d wu
    have eq : t (U.erase d) = W.card :=
      le_antisymm ((ht (erase_subset d U)).trans val.le) (same.ge.trans (ht sub))
    have sz : (U.erase d).card = W.card := by rw [card_erase_of_mem (wu hd),size,Nat.add_sub_cancel]
    have alt := best _ (eq.trans sz.symm)
    unfold net at alt
    rw [sz] at alt
    change _ ≤ score A U - score A (U.erase d)
    change score A W + _ ≤ score A U at gain
    linarith
  have floorW (d : Fin m) (hd : d ∈ W) : (n : ℚ)/W.card ≤ loss A W d := by
    rcases le_total ((n : ℚ)/W.card) (loss A W d) with le|le
    · exact le
    · exact (paid d hd le).trans (loss_le A wu hd)
  have bound : (∑ _ ∈ W, (n : ℚ)/W.card) = (n : ℚ) := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (W.card : ℚ) ≠ 0)]
  have cheap (d : Fin m) (hd : d ∈ W) : loss A W d ≤ (n : ℚ)/W.card := by
    by_contra! lt
    have more := sum_lt_sum floorW ⟨d,hd,lt⟩
    rw [bound] at more
    exact (all_loss A W).not_gt more
  have sum := sum_le_sum (s := W) (fun d hd => paid d hd (cheap d hd))
  rw [bound] at sum
  have capU := all_loss A U
  have inc : 0 < loss A U c := by
    change 0 < score A (insert c W) - score A ((insert c W).erase c)
    rw [erase_insert hc]
    linarith [show 0 < (n : ℚ)/W.card by positivity]
  unfold U at capU inc sum
  rw [sum_insert hc] at capU
  linarith
end EJRSizeMap

theorem ejr_unit_size_map {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (t : Finset (Fin m) → ℕ) (ht : Monotone t) (cap : ∀ W, t W ≤ m)
    (unit : ∀ W c, t (insert c W) ≤ t W + 1) :
    ∃ W, is_ejr_committee A (t W) W := by
  obtain ⟨W,fix,best,tie⟩ := EJRSizeMap.pick A t ht cap
  refine ⟨W,?_⟩
  by_contra fail
  rcases EJRSizeMap.force_jump A hn t ht W fix best tie fail with
    ⟨c,_,h,_⟩ | ⟨d,hd,h,_⟩
  · have hi := unit W c
    omega
  · have hi := unit (W.erase d) d
    rw [Finset.insert_erase hd] at hi
    omega
