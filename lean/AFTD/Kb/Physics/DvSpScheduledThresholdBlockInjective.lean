import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledThresholdHolder
import AFTD.Kb.Physics.DvSpUniformInverseContraction
import AFTD.Kb.Physics.DvSpScheduledThresholdExists
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_scheduled_threshold_block_injective

Topic: quantum_mechanics   Node: 9879087c39d5

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

If the interior fixed points r i are pairwise distinct, then for all sufficiently large k the map sending an infinite word w to the threshold of the schedule repeating each letter k times is injective.
-/

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval
variable {ι : Type} [Finite ι] [Nonempty ι]
variable {H : ι → SeriesParallelTree} {l h : ℝ}

private theorem constant_word (H : ι → SeriesParallelTree) {i : ι} {x : ℝ}
    (fix : ev (H i) x=x) (k : ℕ) : run H (fun _=>i) x k=x:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [step,ih];exact fix

private theorem separated {C q : ℝ} (hq : q∈Ioo (0:ℝ) 1) {r : ι → ℝ} (inj : Function.Injective r) :
    ∀ᶠ k : ℕ in atTop,∀ i j, i≠j → 2*(C*q^k) < |r i-r j|:=by
  have t : Tendsto (fun n : ℕ=>2*(C*q^n)) atTop (𝓝 0):=by simpa using (tiny (C:=C) hq).const_mul 2
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases ne : i=j
  · exact Eventually.of_forall (fun k e=>False.elim (e ne))
  exact (t.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (inj.ne ne))))).mono
    (fun k p _=>p)

private theorem read_block {C q : ℝ} (s : Shrinks H l h C q)
    (r : ι → ℝ) (hr : ∀ i,r i∈Icc l h ∧ ev (H i) (r i)=r i)
    {k : ℕ} (hk : 0<k) (w : ℕ → ι) {x : ℝ}
    (stay : ∀ n,run H (fun a=>w (a/k)) x n∈Icc l h) (j : ℕ) :
    |run H (fun a=>w (a/k)) x (j*k) - r (w j)| ≤ C*q^k:=by
  let u:=fun a=>w (a/k)
  have p (a : ℕ) (ha : a<k) : u (j*k+a)=w j:=by
    dsimp [u];rw [add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt ha,zero_add]
  apply s k (fun _=>w j) _ _ (stay _) (hr _).1
  · rw [←prefix_run H (fun a=>u (j*k+a)) (fun _=>w j) _ k p,tail_run]
    exact stay _
  rw [constant_word _ (hr _).2]
  exact (hr _).1

end
end DvShear

/-- Block coding: for large block length, the word-to-threshold map of the k-fold repetition schedule is injective. -/
theorem dv_sp_scheduled_threshold_block_injective {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i)
    (R : (ℕ → Fin (m+1)) → ℝ)
    (hR : (∀ w, ∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ Set.Icc (⨅ i, r i) (⨆ i, r i)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (0:ℝ) (R w), Filter.Tendsto (dv_sp_scheduled_orbit (H ∘ w) c) Filter.atTop (nhds 0)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (R w) 1, ∃ n, dv_sp_scheduled_orbit (H ∘ w) c n = 1))
    (hrinj : Function.Injective r) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      Function.Injective (fun w : ℕ → Fin (m+1) => R (fun j => w (j / k))) := by
  obtain ⟨C,q,_,hq,s⟩:=DvShear.shrink H hH r hr
  obtain ⟨K,e⟩:=Filter.eventually_atTop.1 (DvShear.separated (C:=C) hq hrinj)
  have fix (i) : r i∈Set.Icc (⨅ j,r j) (⨆ j,r j) ∧ dv_sp_concurrence_eval (H i) (r i)=r i:=
    ⟨⟨ciInf_le (Set.finite_range r).bddBelow i,le_ciSup (Set.finite_range r).bddAbove i⟩,(hr i).2⟩
  refine ⟨K+1,by omega,?_⟩
  intro k hk w v same
  have kp : 0<k:=by omega
  let U:=fun j=>w (j/k)
  let V:=fun j=>v (j/k)
  change R U=R V at same
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have equal (a : ℕ) (ha : a<j*k) : U a=V a:=ih _ ((Nat.div_lt_iff_lt_mul kp).mpr ha)
    have left:=DvShear.read_block s r fix kp w (x:=R U) (hR.1 U) j
    have right:=DvShear.read_block s r fix kp v (x:=R V) (hR.1 V) j
    change |DvShear.run H U (R U) (j*k)-r (w j)| ≤ _ at left
    rw [same,DvShear.prefix_run H U V _ _ equal,abs_sub_comm] at left
    by_contra ne
    have big:=e k (by omega) _ _ ne
    have tri:=abs_sub_le (r (w j)) (DvShear.run H V (R V) (j*k)) (r (v j))
    exact big.not_ge (tri.trans ((add_le_add left right).trans_eq (by ring)))
