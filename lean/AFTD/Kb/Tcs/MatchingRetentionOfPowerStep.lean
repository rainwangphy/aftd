import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_of_power_step

Topic: combinatorics   Node: cf6fa453ac7e

Provenance: helper lemma. IN-3377, OP-4566. New route via disjoint powers and their blockers toward arXiv:1801.05471 Conjecture 3. See blocker-gap.md and experiments 91136, 91140, 91710, 91715.

For a hypergraph on n sites with nonempty edges and matching number p, assume on every full-rank restriction with p positive some site can be deleted without increasing the sum of the power gaps at fixed p. Then at most 2ⁿ⁻ᵖ subsets retain p disjoint edges.
-/

namespace Retain.Power
open Finset Retain.Reserve
open scoped Classical

variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {X W : Finset V} {p j : ℕ}

/-- A witness for j edges leaving a set meeting every p-packing on W. -/
def followed (H : Finset (Finset V)) (W : Finset V) (p j : ℕ) (X : Finset V) : Prop :=
  ∃ U ∈ X.powerset, Pack H U j ∧ ¬ Pack H (W \ (X \ U)) p

/-- The leftover blocker is possible even for a maximum packing on X. -/
def exceptional (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (X : Finset V) : Prop :=
  followed H W p (level H X) X

noncomputable def Vj (H : Finset (Finset V)) (W : Finset V) (p j : ℕ) : ℤ :=
  (total H W j : ℤ) - (cnt W (followed H W p j) : ℤ) -
    ((p.choose j * total H W p : ℕ) : ℤ)

noncomputable def sumV (H : Finset (Finset V)) (W : Finset V) (p : ℕ) : ℤ :=
  ∑ j ∈ range (p+1), Vj H W p j

lemma followed_pack (h : followed H W p j X) : Pack H X j := by
  obtain ⟨U,u,r,_⟩ := h
  exact grow r (mem_powerset.mp u)

lemma followed_of_succ (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hx : X ⊆ W) (h : Pack H X (j+1)) : followed H W p j X := by
  obtain ⟨U,u,r,t⟩ := split_pack (k := j) (l := 1) hne h
  refine ⟨U,u,r,fun b => hp ?_⟩
  exact grow (join_pack hne b t disjoint_sdiff_self_left)
    (union_subset sdiff_subset (sdiff_subset.trans hx))

lemma layer_eq (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) (j : ℕ) :
    (total H W j : ℤ) - (cnt W (followed H W p j) : ℤ) =
      (cnt W (fun X => level H X = j ∧ ¬ exceptional H W p X) : ℤ) := by
  have s := cnt_split W (fun X => Pack H X j) (followed H W p j)
  have a : cnt W (fun X => Pack H X j ∧ followed H W p j X) =
      cnt W (followed H W p j) :=
    le_antisymm (cnt_le fun _ _ h => h.2) (cnt_le fun _ _ h => ⟨followed_pack h,h⟩)
  have b : cnt W (fun X => Pack H X j ∧ ¬ followed H W p j X) =
      cnt W (fun X => level H X = j ∧ ¬ exceptional H W p X) := by
    refine le_antisymm (cnt_le ?_) (cnt_le ?_)
    · intro X hx h
      have eq : level H X = j := le_antisymm
        (Nat.le_of_not_lt fun k => h.2 (followed_of_succ hne hp hx k)) h.1
      exact ⟨eq,by unfold exceptional; rw [eq]; exact h.2⟩
    · intro X _ h
      refine ⟨h.1.ge,?_⟩
      rw [← h.1]
      exact h.2
  rw [a,b] at s
  unfold total
  omega

lemma count_layers (hp : ¬ Pack H W (p+1)) :
    (∑ j ∈ range (p+1), cnt W (fun X => level H X = j ∧ ¬ exceptional H W p X)) =
      cnt W (fun X => ¬ exceptional H W p X) := by
  unfold cnt
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  have hj : level H X ∈ range (p+1) := by
    apply mem_range.mpr
    exact lt_of_not_ge fun h => hp (grow (show Pack H X (p+1) from h) (mem_powerset.mp hx))
  rw [sum_eq_single_of_mem (level H X) hj]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]

lemma sumV_regular (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) :
    sumV H W p = (cnt W (fun X => ¬ exceptional H W p X) : ℤ) -
      ((2^p * total H W p : ℕ) : ℤ) := by
  unfold sumV Vj
  rw [sum_sub_distrib]
  simp_rw [layer_eq hne hp]
  rw [← Nat.cast_sum, ← Nat.cast_sum, count_layers hp, ← sum_mul, Nat.sum_range_choose]

lemma sumV_eq (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) :
    sumV H W p = ((2^W.card : ℕ) : ℤ) - (cnt W (exceptional H W p) : ℤ) -
      ((2^p * total H W p : ℕ) : ℤ) := by
  rw [sumV_regular hne hp]
  have s := card_filter_add_card_filter_not (s := W.powerset) (exceptional H W p)
  rw [card_powerset] at s
  unfold cnt
  omega

lemma exceptional_restrict {U : Finset V} (h : U ⊆ W) (e : exceptional H W p X) :
    exceptional H U p X := by
  obtain ⟨T,t,r,b⟩ := e
  exact ⟨T,t,r,fun f => b (grow f (sdiff_subset_sdiff_left _ h))⟩

/-- The two sources of credit for the p-packings in the upper section are
upper masks with no leftover blocker and lower masks which lose their
leftover blocker on enlarging the ground. -/
lemma erase_iff (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    {v : V} (hv : v ∈ W) :
    sumV H (W.erase v) p ≤ sumV H W p ↔
      2^p * cnt (W.erase v) (fun X => Pack H (insert v X) p) ≤
        cnt (W.erase v) (fun X => ¬ exceptional H W p (insert v X)) +
        cnt (W.erase v) (fun X => ¬ exceptional H W p X ∧ exceptional H (W.erase v) p X) := by
  let U := W.erase v
  have hs : U ⊆ W := erase_subset v W
  have hm : v ∉ U := notMem_erase v W
  have hi : insert v U = W := insert_erase hv
  have hp' : ¬ Pack H U (p+1) := fun h => hp (grow h hs)
  have t : total H W p = total H U p + cnt U (fun X => Pack H (insert v X) p) := by
    simpa only [hi] using cnt_insert hm (fun X => Pack H X p)
  have a := cnt_insert hm (fun X => ¬ exceptional H W p X)
  rw [hi] at a
  have b := cnt_split U (fun X => ¬ exceptional H W p X) (exceptional H U p)
  have c : cnt U (fun X => ¬ exceptional H W p X ∧ ¬ exceptional H U p X) =
      cnt U (fun X => ¬ exceptional H U p X) :=
    le_antisymm (cnt_le fun _ _ e => e.2)
      (cnt_le fun _ _ e => ⟨fun k => e (exceptional_restrict hs k),e⟩)
  rw [c] at b
  rw [sumV_regular hne hp', sumV_regular hne hp, t, Nat.mul_add, a, ← b]
  dsimp only [U]
  omega

lemma sumV_no_pack (hn : ¬ Pack H W p) : sumV H W p = 0 := by
  have eq (j : ℕ) : cnt W (followed H W p j) = total H W j := by
    refine le_antisymm (cnt_le fun _ _ h => followed_pack h) (cnt_le ?_)
    intro X _ h
    exact ⟨X,mem_powerset.mpr (Subset.refl _),h,fun f => hn (grow f sdiff_subset)⟩
  simp [sumV,Vj,eq,cnt_no hn]

lemma sumV_zero (H : Finset (Finset V)) (W : Finset V) : sumV H W 0 = 0 := by
  have h : cnt W (followed H W 0 0) = 0 := by
    unfold cnt
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨U,_,_,b⟩ := (mem_filter.mp hx).2
    exact b pack_zero
  simp [sumV,Vj,h]

/-- The rank parameter stays fixed even when deletion lowers the matching number. -/
def Step (H : Finset (Finset V)) (W : Finset V) (p : ℕ) : Prop :=
  ∃ v ∈ W, sumV H (W.erase v) p ≤ sumV H W p

lemma sumV_nonneg (hstep : ∀ U ⊆ W, 0 < p → Pack H U p → Step H U p) :
    0 ≤ sumV H W p := by
  by_cases h : p = 0
  · subst p
    exact (sumV_zero H W).symm.le
  have aux (U : Finset V) : U ⊆ W → 0 ≤ sumV H U p := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro hu
      by_cases r : Pack H U p
      · obtain ⟨v,hv,e⟩ := hstep U hu (Nat.pos_of_ne_zero h) r
        exact (ih (U.erase v) (erase_ssubset hv) ((erase_subset v U).trans hu)).trans e
      · exact (sumV_no_pack r).symm.le
  exact aux W (Subset.refl _)

lemma reduces (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hstep : ∀ U ⊆ W, 0 < p → Pack H U p → Step H U p) :
    2^p * total H W p + cnt W (exceptional H W p) ≤ 2^W.card := by
  have z := sumV_nonneg hstep
  rw [sumV_eq hne hp] at z
  omega

end Retain.Power

open Retain Retain.Power in
/-- For a hypergraph on n sites with nonempty edges and matching number p, assume on every full-rank restriction with p positive some site can be deleted without increasing the sum of the power gaps at fixed p. Then at most 2ⁿ⁻ᵖ subsets retain p disjoint edges. -/
theorem matching_retention_of_power_step (n : ℕ) (H : Finset (Finset (Fin n)))
    (hne : ∀ e ∈ H, e.Nonempty)
    (hstep : ∀ W : Finset (Fin n), 0 < hypergraph_matching_number H →
      Pack H W (hypergraph_matching_number H) → Step H W (hypergraph_matching_number H)) :
    2 ^ hypergraph_matching_number H *
      ((Finset.univ : Finset (Fin n)).powerset.filter fun X =>
        hypergraph_matching_number (H.filter fun e => e ⊆ X) =
          hypergraph_matching_number H).card ≤ 2 ^ n := by
  have h0 : ¬ Pack H Finset.univ (hypergraph_matching_number H + 1) := by
    unfold Pack
    rw [on_univ]
    exact Nat.not_succ_le_self _
  have h := Retain.Power.reduces hne h0 (fun U _ => hstep U)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    (le_trans (Nat.le_add_right _ _) h)
  intro X hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,he.ge⟩
