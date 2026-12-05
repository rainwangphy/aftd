import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalPermutationSlotCard
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# terminalFits_iff_record_order

Topic: graphs   Node: 400e693ef305

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

For a terminal order with distinct degree-one vertices in a tree, the slot condition together with the prescribed terminal hull sizes is equivalent to the actual growth record with those sizes and the prescribed vertex at each growth draw. The growth record uses the actual cardinalities of the hulls along a labelled leaf permutation.
-/

open Finset SimpleGraph

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q m : ℕ}

def terminalScheduledRecord (G : SimpleGraph V) (word : Fin m → V) (e : dwellSchedule q m)
    (d : Fin q → ℕ) : Prop :=
  (∀ j : Fin m, (coreDrawHull G word (j.val+1)).card ≠ (coreDrawHull G word j.val).card ↔ j ∈ dwellGrowth e) ∧
  ∀ i, (coreDrawHull G word ((e.val i).val+1)).card = d i

theorem terminal_schedule_prefix (ht : G.IsTree) (word : Fin m → V) (z : Fin q → V)
    (e : dwellSchedule q m) (hstart : ∀ i, word (e.val i) = z i)
    (hhold : ∀ j : Fin m, j ∉ dwellGrowth e → word j ∈ coreDrawHull G word j.val ∨
      word j ∈ coreDrawHull G z (dwellPhase e.val j.val)) :
    ∀ j, j ≤ m → coreDrawHull G word j = coreDrawHull G z (dwellPhase e.val j) := by
  intro k
  induction k with
  | zero => simp [dwellPhase,coreDrawHull_zero]
  | succ k ih =>
    intro hk
    let j : Fin m := ⟨k,by omega⟩
    have he := ih (Nat.le_of_succ_le hk)
    by_cases hg : j ∈ dwellGrowth e
    · obtain ⟨i,hi⟩ := dwellGrowth_mem.mp hg
      have hph : dwellPhase e.val k = i.val := by change dwellPhase e.val j.val = _; rw [←hi,dwellPhase_at e.prop.1]
      have hph' : dwellPhase e.val (k+1)=i.val+1 := by
        change dwellPhase e.val (j.val+1)=_
        rw [dwellPhase_step,if_pos hg]; exact congrArg (·+1) hph
      have hw : word j = z i := hi ▸ hstart i
      rw [hph] at he
      rw [hph']
      change tree_metric_hull G (coreDrawPrefix word (j.val+1)) = tree_metric_hull G (coreDrawPrefix z (i.val+1))
      rw [coreDrawPrefix_step,coreDrawPrefix_step,hw]
      exact tree_metric_hull_insert_congr ht he _
    · have hh := hhold j hg
      change _ ∈ coreDrawHull G word k ∨ _ ∈ coreDrawHull G z (dwellPhase e.val k) at hh
      have hm : word j ∈ coreDrawHull G word k := hh.elim id (he ▸ id)
      have hph := dwellPhase_step e j
      simp only [if_neg hg,add_zero] at hph
      change coreDrawHull G word (j.val+1) = coreDrawHull G z (dwellPhase e.val (j.val+1))
      rw [(coreDrawHull_hold ht word j).mpr hm,hph]
      exact he

theorem terminal_order_of_observed_growth (ht : G.IsTree)
    (t : Fin q ↪ V) (hd : ∀ i, G.degree (t i)=1)
    (word : Fin m → V) (ha : ∀ i, ∃ l, word l=t i) (e : dwellSchedule q m)
    (hg : ∀ j : Fin m, (coreDrawHull G word (j.val+1)).card ≠ (coreDrawHull G word j.val).card ↔ j ∈ dwellGrowth e) :
    ∃ p : Equiv.Perm (Fin q), ∀ i, word (e.val i)=t (p i) := by
  classical
  let L (i : Fin q) := univ.filter (fun j => word j=t i)
  have hL (i : Fin q) : (L i).Nonempty := by obtain ⟨j,hj⟩ := ha i; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let first (i : Fin q) := (L i).min' (hL i)
  have hfirst (i : Fin q) : word (first i)=t i := (mem_filter.mp (show first i ∈ L i from min'_mem (L i) (hL i))).2
  have seen (i : Fin q) : first i ∈ dwellGrowth e := by
    apply (hg _).mp
    rw [ne_eq,coreDrawHull_size_hold ht,hfirst]
    intro hh
    obtain ⟨j,hj,hz⟩ := (coreDrawPrefix_mem ..).mp ((tree_metric_hull_terminal_iff ht _ (hd i)).mp hh)
    have he : first i ≤ j := min'_le (L i) j (mem_filter.mpr ⟨mem_univ _,hz⟩)
    exact (not_lt_of_ge he) hj
  choose f hf using fun i => dwellGrowth_mem.mp (seen i)
  have hword (i : Fin q) : word (e.val (f i)) = t i := by rw [hf,hfirst]
  have hinj : Function.Injective f := by
    intro i j hij
    apply t.injective
    rw [←hword i,←hword j,hij]
  let F := Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨F.symm,fun i => ?_⟩
  have h := hword (F.symm i)
  change word (e.val (F (F.symm i)))=_ at h
  simpa using h

noncomputable def terminalFits (G : SimpleGraph V) (a : Fin m → V) (z : Fin q → V)
    (e : dwellSchedule q m) (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ j, p j ∈ terminalAllowed G a z e j

theorem terminalFits_start (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m)
    (p : Equiv.Perm (Fin m)) (hf : terminalFits G a z e p) (i : Fin q) : a (p (e.val i))=z i := by
  have hh := hf (e.val i)
  rw [terminalAllowed_at] at hh
  exact (mem_filter.mp hh).2

theorem terminalFits_prefix (ht : G.IsTree) (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m)
    (p : Equiv.Perm (Fin m)) (hf : terminalFits G a z e p) :
    ∀ j, j ≤ m → coreDrawHull G (fun k => a (p k)) j = coreDrawHull G z (dwellPhase e.val j) := by
  apply terminal_schedule_prefix ht _ _ _ (terminalFits_start a z e p hf)
  intro j hj
  have hh := hf j
  rw [terminalAllowed_hold _ _ _ _ _ hj] at hh
  exact Or.inr (mem_filter.mp hh).2

theorem core_dwell_checked_terminalFits_iff_record_order (ht : G.IsTree) (a : Fin m → V)
    (z : Fin q → V) (hz : Function.Injective z) (hd : ∀ i, G.degree (z i)=1) (e : dwellSchedule q m)
    (p : Equiv.Perm (Fin m)) (d : Fin q → ℕ) :
    terminalFits G a z e p ∧ (∀ i, (coreDrawHull G z (i.val+1)).card = d i) ↔
      terminalScheduledRecord G (fun j => a (p j)) e d ∧ (∀ i, a (p (e.val i)) = z i) := by
  classical
  let word := fun j => a (p j)
  have phaseAfter (i : Fin q) : dwellPhase e.val ((e.val i).val+1)=i.val+1 := by
    have h := (dwellGrowth_mem (e := e)).mpr ⟨i,rfl⟩
    rw [dwellPhase_step,if_pos h,dwellPhase_at e.prop.1]
  constructor
  · rintro ⟨hf,hs⟩
    have pre := terminalFits_prefix ht a z e p hf
    have starts := terminalFits_start a z e p hf
    refine ⟨⟨?_,?_⟩,starts⟩
    · intro j
      rw [ne_eq,coreDrawHull_size_hold ht,pre _ j.isLt.le]
      by_cases hg : j ∈ dwellGrowth e
      · obtain ⟨i,rfl⟩ := dwellGrowth_mem.mp hg
        rw [starts,dwellPhase_at e.prop.1]
        exact iff_of_true (terminal_prefix_fresh ht z hz hd i) hg
      · have hh := hf j
        rw [terminalAllowed_hold _ _ _ _ _ hg] at hh
        exact iff_of_false (not_not_intro (mem_filter.mp hh).2) hg
    · intro i
      rw [pre _ (e.val i).isLt,phaseAfter,hs]
  · rintro ⟨⟨hg,hs⟩,starts⟩
    have hold (j : Fin m) (hn : j ∉ dwellGrowth e) : word j ∈ coreDrawHull G word j.val :=
      (coreDrawHull_size_hold ht word j).mp (not_ne_iff.mp (mt (hg j).mp hn))
    have pre := terminal_schedule_prefix ht word z e starts (fun j hj => Or.inl (hold j hj))
    constructor
    · intro j
      by_cases hn : j ∈ dwellGrowth e
      · obtain ⟨i,rfl⟩ := dwellGrowth_mem.mp hn
        rw [terminalAllowed_at]; exact mem_filter.mpr ⟨mem_univ _,starts i⟩
      · rw [terminalAllowed_hold _ _ _ _ _ hn]
        exact mem_filter.mpr ⟨mem_univ _,pre _ j.isLt.le ▸ hold j hn⟩
    · intro i
      have hh := congrArg card (pre _ (e.val i).isLt)
      rw [phaseAfter] at hh
      exact hh.symm.trans (hs i)

end

open Finset SimpleGraph in
theorem terminalFits_iff_record_order {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q m : ℕ} (ht : G.IsTree) (a : Fin m → V)
    (z : Fin q → V) (hz : Function.Injective z) (hd : ∀ i, G.degree (z i)=1) (e : dwellSchedule q m)
    (p : Equiv.Perm (Fin m)) (d : Fin q → ℕ) :
    terminalFits G a z e p ∧ (∀ i, (coreDrawHull G z (i.val+1)).card = d i) ↔
      terminalScheduledRecord G (fun j => a (p j)) e d ∧ (∀ i, a (p (e.val i)) = z i) := by
  exact core_dwell_checked_terminalFits_iff_record_order ht a z hz hd e p d
