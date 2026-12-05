import AFTD.Prelude
import AFTD.Kb.Tcs.OrderedLaminarSlotCount
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# terminal_permutation_slot_card

Topic: graphs   Node: 172806dab7ea

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

For an ordered list of all distinct positive-mass degree-one terminals whose final hull has full attachment mass, prescribe the indexed growth times in a labelled leaf permutation and require each growth draw to attach at its next specified terminal. The other draws must attach in the currently spanned hull. The count equals the product of terminal attachment multiplicities times the dwell kernel evaluated at the actual growth schedule and the schedule of prefix hull masses.
-/

open Finset SimpleGraph

def dwellGrowth {q m : ℕ} (e : dwellSchedule q m) : Finset (Fin m) := univ.image e.val

theorem dwellGrowth_mem {q m : ℕ} {e : dwellSchedule q m} {j : Fin m} :
    j ∈ dwellGrowth e ↔ ∃ i, e.val i=j := by simp [dwellGrowth]

theorem dwellPhase_mono {q m : ℕ} (e : Fin q → Fin m) : Monotone (dwellPhase e) := by
  intro a b hab
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 hab⟩

theorem dwellPhase_step {q m : ℕ} (e : dwellSchedule q m) (j : Fin m) :
    dwellPhase e.val (j.val+1) = dwellPhase e.val j.val + (if j ∈ dwellGrowth e then 1 else 0) := by
  classical
  by_cases h : j ∈ dwellGrowth e
  · obtain ⟨i,hi⟩ := dwellGrowth_mem.mp h
    have hset : univ.filter (fun k => (e.val k).val < j.val+1) =
        insert i (univ.filter (fun k => (e.val k).val < j.val)) := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hk
        by_cases he : e.val k=j
        · exact Or.inl (e.prop.1.injective (he.trans hi.symm))
        · exact Or.inr (by have : (e.val k).val ≠ j.val := fun eq => he (Fin.ext eq); omega)
      · rintro (rfl|hh)
        · rw [hi]; omega
        · omega
    unfold dwellPhase
    rw [hset,card_insert_of_notMem (by simp [hi]),if_pos h]
  · have hset : univ.filter (fun k => (e.val k).val < j.val+1) =
        univ.filter (fun k => (e.val k).val < j.val) := by
      ext k
      have hne : (e.val k).val ≠ j.val := fun eq => h (dwellGrowth_mem.mpr ⟨k,Fin.ext eq⟩)
      simp only [mem_filter,mem_univ,true_and]; omega
    simp only [dwellPhase,hset,if_neg h,add_zero]

theorem terminal_prefix_fresh {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) {q : ℕ} (z : Fin q → V) (hz : Function.Injective z)
    (hd : ∀ i, G.degree (z i) = 1) (i : Fin q) : z i ∉ coreDrawHull G z i.val := by
  intro hm
  obtain ⟨j,hj,he⟩ := (coreDrawPrefix_mem ..).mp ((tree_metric_hull_terminal_iff ht _ (hd i)).mp hm)
  exact (ne_of_lt (show j < i from hj)) (hz he)

noncomputable def terminalHullMass {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ}
    (G : SimpleGraph V) (a : Fin m → V) (z : Fin q → V) (i : ℕ) : ℕ :=
  (univ.filter (fun l => a l ∈ coreDrawHull G z i)).card

theorem terminalHullMass_mono {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) (z : Fin q → V) : Monotone (terminalHullMass G a z) := by
  intro i j h
  apply card_le_card
  intro l hl
  exact mem_filter.mpr ⟨mem_univ _,coreDrawHull_mono G z h (mem_filter.mp hl).2⟩

theorem terminalHullMass_growth {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) {q m : ℕ} (a : Fin m → V) (z : Fin q → V)
    (hz : Function.Injective z) (hd : ∀ i, G.degree (z i)=1) (ha : ∀ i, ∃ l, a l=z i) (i : Fin q) :
    terminalHullMass G a z i.val < terminalHullMass G a z (i.val+1) := by
  obtain ⟨l,hl⟩ := ha i
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,coreDrawHull_mono G z (Nat.le_succ _) (mem_filter.mp hx).2⟩
  · intro he
    have hmem : l ∈ univ.filter (fun x => a x ∈ coreDrawHull G z (i.val+1)) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [hl]
      exact tree_metric_hull_extensive _ _ ((coreDrawPrefix_mem ..).mpr ⟨i,by omega,rfl⟩)
    rw [←he] at hmem
    exact terminal_prefix_fresh ht z hz hd i (hl ▸ (mem_filter.mp hmem).2)

noncomputable def terminalMassSchedule {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) {q m : ℕ} (a : Fin m → V) (z : Fin q → V)
    (hz : Function.Injective z) (hd : ∀ i, G.degree (z i)=1) (ha : ∀ i, ∃ l, a l=z i) :
    dwellSchedule q m := by
  let u (i : Fin q) : Fin m := ⟨terminalHullMass G a z i.val,
    (terminalHullMass_growth ht a z hz hd ha i).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩
  refine ⟨u,?_,?_⟩
  · intro i j hij
    exact (terminalHullMass_growth ht a z hz hd ha i).trans_le
      (terminalHullMass_mono G a z (show i.val+1 ≤ j.val from hij))
  · intro i hi
    simp [u,hi,terminalHullMass,coreDrawHull_zero]

noncomputable def terminalAllowed {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ}
    (G : SimpleGraph V) (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m) (j : Fin m) : Finset (Fin m) := by
  classical
  exact if j ∈ dwellGrowth e then univ.filter (fun l => ∀ i, e.val i=j → a l=z i)
    else univ.filter (fun l => a l ∈ coreDrawHull G z (dwellPhase e.val j.val))

theorem terminalAllowed_at {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m) (i : Fin q) :
    terminalAllowed G a z e (e.val i) = univ.filter (fun l => a l = z i) := by
  classical
  ext l
  have h := (dwellGrowth_mem (e := e)).mpr ⟨i,rfl⟩
  simp [terminalAllowed,h,e.prop.1.injective.eq_iff]

theorem terminalAllowed_hold {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m) (j : Fin m) (hj : j ∉ dwellGrowth e) :
    terminalAllowed G a z e j = univ.filter (fun l => a l ∈ coreDrawHull G z (dwellPhase e.val j.val)) := by
  classical
  simp [terminalAllowed,hj]

theorem terminalAllowed_earlier {V : Type*} [Fintype V] [DecidableEq V] {q m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) (z : Fin q → V) (e : dwellSchedule q m) {k j : Fin m} (hk : k < j) {l : Fin m}
    (h : l ∈ terminalAllowed G a z e k) : a l ∈ coreDrawHull G z (dwellPhase e.val j.val) := by
  classical
  by_cases hnew : k ∈ dwellGrowth e
  · obtain ⟨i,rfl⟩ := dwellGrowth_mem.mp hnew
    rw [terminalAllowed_at] at h
    rw [(mem_filter.mp h).2]
    exact tree_metric_hull_extensive _ _ ((coreDrawPrefix_mem ..).mpr
      ⟨i,(dwellPhase_mem e.prop.1 i j.val).mp hk,rfl⟩)
  · rw [terminalAllowed_hold _ _ _ _ _ hnew] at h
    exact coreDrawHull_mono G z (dwellPhase_mono e.val hk.le) (mem_filter.mp h).2

open Finset SimpleGraph in
theorem terminal_permutation_slot_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) {q m : ℕ} (a : Fin m → V) (z : Fin q → V)
    (hz : Function.Injective z) (hd : ∀ i, G.degree (z i)=1) (ha : ∀ i, ∃ l, a l=z i)
    (hfull : terminalHullMass G a z q=m) (e : dwellSchedule q m) :
    (univ.filter (fun p : Equiv.Perm (Fin m) => ∀ j, p j ∈ terminalAllowed G a z e j)).card =
      (∏ i, (univ.filter (fun l => a l=z i)).card) * dwellKernel e (terminalMassSchedule ht a z hz hd ha) := by
  classical
  let A := terminalAllowed G a z e
  let P (j : Fin m) : Finset (Fin m) := if j ∈ dwellGrowth e then ∅ else Iio j
  have hrel (i j : Fin m) (hj : j < i) (x : Fin m) (hx : x ∈ A j) : x ∈ A i ↔ j ∈ P i := by
    by_cases hi : i ∈ dwellGrowth e
    · obtain ⟨u,rfl⟩ := dwellGrowth_mem.mp hi
      simp only [P,if_pos hi,notMem_empty,iff_false]
      change x ∉ terminalAllowed _ _ _ _ _
      rw [terminalAllowed_at]
      intro hh
      have hprev := terminalAllowed_earlier G a z e hj hx
      rw [dwellPhase_at e.prop.1,(mem_filter.mp hh).2] at hprev
      exact terminal_prefix_fresh ht z hz hd u hprev
    · have hprev := terminalAllowed_earlier G a z e hj hx
      simp [A,P,terminalAllowed_hold _ _ _ _ _ hi,hi,hj,hprev]
  let E : ordered_slot_fillings A ≃ {p : Equiv.Perm (Fin m) // ∀ j, p j ∈ A j} :=
    (Equiv.embeddingEquivOfFinite (Fin m)).subtypeEquiv (fun _ => Iff.rfl)
  rw [←Fintype.card_subtype,←Fintype.card_congr E]
  rw [ordered_laminar_slot_count A P (by intro i j; by_cases h : i ∈ dwellGrowth e <;> simp [P,h]) hrel]
  let f := fun j => (A j).card - (P j).card
  change (∏ j, f j) = _
  rw [←prod_filter_mul_prod_filter_not (univ : Finset (Fin m)) (fun j => j ∈ dwellGrowth e) f]
  congr 1
  · have hs : univ.filter (fun j => j ∈ dwellGrowth e) = univ.image e.val := by ext; simp [dwellGrowth]
    rw [hs,prod_image (fun _ _ _ _ h => e.prop.1.injective h)]
    apply prod_congr rfl
    intro i _
    have h := (dwellGrowth_mem (e := e)).mpr ⟨i,rfl⟩
    simp [f,A,P,terminalAllowed_at,h]
  · have hset : univ.filter (fun j => j ∉ dwellGrowth e) =
        univ.filter (fun j : Fin m => ∀ i, e.val i ≠ j) := by ext; simp [dwellGrowth_mem]
    unfold dwellKernel
    rw [hset]
    apply prod_congr rfl
    intro j hj
    have hn : j ∉ dwellGrowth e := by simpa [dwellGrowth_mem] using (mem_filter.mp hj).2
    have hstep := dwellPhase_step e j
    simp only [if_neg hn,add_zero] at hstep
    have hnxt : dwellNext e.val (terminalMassSchedule ht a z hz hd ha).val j =
        terminalHullMass G a z (dwellPhase e.val j.val) := by
      unfold dwellNext
      rw [hstep]
      split_ifs with h
      · rfl
      · have hh := dwellPhase_le e.val j.val
        rw [show dwellPhase e.val j.val=q by omega,hfull]
    simp [f,P,A,hn,terminalAllowed_hold _ _ _ _ _ hn,hnxt,terminalHullMass]
