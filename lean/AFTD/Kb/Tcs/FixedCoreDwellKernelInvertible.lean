import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreTriangularWeightRecovery
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.TimeLtDef
import AFTD.Kb.Physics.Time

/-!
# fixed_core_dwell_kernel_invertible

Topic: graphs   Node: 38eaf5541f07

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

A schedule lists strictly increasing zero-based growth times in a leaf permutation, starting at zero whenever it is nonempty. For each hold time take the predicted hull mass at that stage minus the number of previously used labels. The product over hold times defines a finite matrix on schedules. Equality under this matrix implies equality of arbitrary natural weight arrays.
-/

open Finset

/-- A schedule lists in order the positions at which distinct terminals appear.
Time is the number of labels already drawn; position zero is the first draw. -/
def dwellSchedule (q m : ℕ) := {e : Fin q → Fin m // StrictMono e ∧ ∀ i, i.val=0 → (e i).val=0}

noncomputable instance dwellScheduleFintype (q m : ℕ) : Fintype (dwellSchedule q m) := by
  classical
  unfold dwellSchedule
  infer_instance

def dwellPhase {q m : ℕ} (e : Fin q → Fin m) (j : ℕ) : ℕ :=
  (univ.filter fun i => (e i).val < j).card

theorem dwellPhase_mem {q m : ℕ} {e : Fin q → Fin m} (he : StrictMono e) (i : Fin q) (j : ℕ) :
    (e i).val < j ↔ i.val < dwellPhase e j := by
  constructor
  · intro hi
    have sub : Iic i ⊆ univ.filter (fun k => (e k).val < j) := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (he.monotone (mem_Iic.mp hk)) hi⟩
    have hc := card_le_card sub
    simpa [dwellPhase,Fin.card_Iic,Nat.succ_le_iff] using hc
  · contrapose!
    intro hi
    have sub : univ.filter (fun k => (e k).val < j) ⊆ Iio i := by
      intro k hk
      exact mem_Iio.mpr (he.lt_iff_lt.mp (show (e k).val < (e i).val from lt_of_lt_of_le (mem_filter.mp hk).2 hi))
    have hc := card_le_card sub
    simpa [dwellPhase] using hc

theorem dwellPhase_at {q m : ℕ} {e : Fin q → Fin m} (he : StrictMono e) (i : Fin q) :
    dwellPhase e (e i).val = i.val := by
  have h : (univ.filter (fun k => (e k).val < (e i).val)) = Iio i := by
    ext k
    simp [← Fin.lt_def,he.lt_iff_lt]
  unfold dwellPhase
  rw [h,Fin.card_Iio]

theorem dwellPhase_le {q m : ℕ} (e : Fin q → Fin m) (j : ℕ) : dwellPhase e j ≤ q := by
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

def dwellNext {q m : ℕ} (e u : Fin q → Fin m) (j : Fin m) : ℕ :=
  if h : dwellPhase e (j.val+1) < q then (u ⟨dwellPhase e (j.val+1),h⟩).val else m

def dwellKernel {q m : ℕ} (e u : dwellSchedule q m) : ℕ :=
  ∏ j ∈ univ.filter (fun j : Fin m => ∀ i, e.val i ≠ j), (dwellNext e.val u.val j - j.val)

theorem dwellNext_gt_on_diagonal {q m : ℕ} (e : dwellSchedule q m) (j : Fin m) :
    j.val < dwellNext e.val e.val j := by
  unfold dwellNext
  split_ifs with h
  · let i : Fin q := ⟨dwellPhase e.val (j.val+1),h⟩
    have hh := (dwellPhase_mem e.prop.1 i (j.val+1)).not.mpr (Nat.lt_irrefl _)
    change j.val < (e.val i).val
    omega
  · exact j.isLt

theorem dwellKernel_positive {q m : ℕ} (e : dwellSchedule q m) : 0 < dwellKernel e e := by
  unfold dwellKernel
  apply prod_pos
  intro j _
  exact Nat.sub_pos_of_lt (dwellNext_gt_on_diagonal e j)

theorem dwellKernel_support {q m : ℕ} (e u : dwellSchedule q m) (h : dwellKernel e u ≠ 0) :
    ∀ i, (e.val i).val ≤ (u.val i).val := by
  classical
  intro i
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    induction i using Fin.induction with
    | zero => rw [e.prop.2 _ rfl]; omega
    | succ i ih =>
      let z := e.val i.succ
      have hp : (e.val i.castSucc).val < z.val := e.prop.1 (Fin.castSucc_lt_succ (i := i))
      have hu : (u.val i.castSucc).val < (u.val i.succ).val := u.prop.1 (Fin.castSucc_lt_succ (i := i))
      by_cases hh : z.val = (e.val i.castSucc).val + 1
      · omega
      let prev : Fin m := ⟨z.val-1,by have := z.isLt; omega⟩
      have heq : prev.val+1 = z.val := by change z.val-1+1=z.val; omega
      have hnone : ∀ k, e.val k ≠ prev := by
        intro k he
        have hbefore : k < i.succ := e.prop.1.lt_iff_lt.mp (by
          change (e.val k).val < z.val
          rw [he]; change z.val-1 < z.val; omega)
        have hle : k ≤ i.castSucc := by change k.val ≤ i.val; change k.val < i.val+1 at hbefore; omega
        have hbad := e.prop.1.monotone hle
        rw [he] at hbad
        change z.val-1 ≤ _ at hbad
        omega
      have hnz : dwellNext e.val u.val prev - prev.val ≠ 0 := by
        by_contra! hn
        apply h
        unfold dwellKernel
        exact prod_eq_zero (i := prev) (f := fun j : Fin m => dwellNext e.val u.val j - j.val) (mem_filter.mpr ⟨mem_univ _,hnone⟩) hn
      have phase : dwellPhase e.val (prev.val+1) = i.succ.val :=
        heq ▸ dwellPhase_at e.prop.1 i.succ
      have hnxt : dwellNext e.val u.val prev = (u.val i.succ).val := by
        unfold dwellNext
        simp [phase]; rfl
      rw [hnxt] at hnz
      change _ - (z.val-1) ≠ 0 at hnz
      omega

open Finset SimpleGraph in
theorem fixed_core_dwell_kernel_invertible {q m : ℕ} (w v : dwellSchedule q m → ℕ)
    (he : ∀ e, ∑ u, dwellKernel e u * w u = ∑ u, dwellKernel e u * v u) : w=v := by
  classical
  apply fixed_core_triangular_weight_recovery (fun e : dwellSchedule q m => ∑ i, (e.val i).val)
    dwellKernel w v dwellKernel_positive _ he
  intro e u hne hnz
  apply sum_lt_sum
  · intro i _; exact dwellKernel_support e u hnz i
  · by_contra! h
    apply hne
    apply Subtype.ext
    funext i
    exact Fin.ext (le_antisymm (dwellKernel_support e u hnz i) (h i (mem_univ i)))
