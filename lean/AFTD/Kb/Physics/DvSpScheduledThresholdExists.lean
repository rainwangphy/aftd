import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbitSucc
import AFTD.Kb.Physics.DvSpScheduledOrbitZero
import AFTD.Kb.Physics.DvSpUniformInverseContraction
import AFTD.Kb.Physics.DvSpBridgeCountZeroSaturates
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# dv_sp_scheduled_threshold_exists

Topic: quantum_mechanics   Node: e2dbdd6cbf83

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

For a finite family of bridge-free motifs with min path length at least two and interior fixed points r i, every infinite schedule w has a threshold R w with the three dynamical properties of the target's first clause.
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

theorem prefix_run (H : ι → SeriesParallelTree) (w v : ℕ → ι) (x : ℝ) (n : ℕ)
    (p : ∀ j<n,w j=v j) : run H w x n=run H v x n:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,step,p n (by omega),ih (fun j hj=>p j (by omega))]

theorem tail_run (H : ι → SeriesParallelTree) (w : ℕ → ι) (x : ℝ) (n k : ℕ) :
    run H (fun j=>w (n+j)) (run H w x n) k=run H w x (n+k):=by
  induction k with
  | zero => rfl
  | succ k ih => rw [step,ih,Nat.add_succ,step H w]

private theorem exists_trap (f : Band H l h) (w : ℕ → ι) :
    ∃ x,∀ n, run H w x n∈Icc l h:=by
  have cont (n : ℕ) : Continuous (fun x=>run H w x n):=by
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact (eval_continuous (H (w n))).comp ih
  have ll : l∈Icc (0:ℝ) 1:=⟨f.lp.le,f.lh.trans f.ho.le⟩
  have hh : h∈Icc (0:ℝ) 1:=⟨f.lp.le.trans f.lh,f.ho.le⟩
  have el (n) : run H w l n≤l:=by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (eval_mono (H (w n)) (closed H w ll _) ll ih).trans (f.left _)
  have eh (n) : h≤run H w h n:=by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (f.right (w n)).trans (eval_mono (H (w n)) hh (closed H w hh _) ih)
  let T:=fun n : ℕ=>Icc l h ∩ (fun x=>run H w x n) ⁻¹' Icc l h
  have sub (n) : T (n+1)⊆T n:=by
    rintro x ⟨hx,a⟩
    exact ⟨hx,f.back (w n) (closed H w (Ioo_subset_Icc_self (f.interior hx)) n) a⟩
  have ne (n) : (T n).Nonempty:=by
    obtain ⟨x,hx,e⟩:=intermediate_value_Icc f.lh (cont n).continuousOn
      (show l∈Icc (run H w l n) (run H w h n) from ⟨el n,f.lh.trans (eh n)⟩)
    change run H w x n=l at e
    exact ⟨x,hx,show run H w x n∈Icc l h by rw [e];exact ⟨le_rfl,f.lh⟩⟩
  have cl (n) : IsClosed (T n):=isClosed_Icc.inter (isClosed_Icc.preimage (cont n))
  have k : IsCompact (T 0):=isCompact_Icc.of_isClosed_subset (cl _) inter_subset_left
  obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T sub ne k cl
  exact ⟨x,fun n=>(mem_iInter.mp hx n).2⟩

def Shrinks (H : ι → SeriesParallelTree) (l h C q : ℝ) : Prop :=
    ∀ n (w : ℕ → ι) (x y : ℝ), x∈Icc l h → y∈Icc l h →
      run H w x n∈Icc l h → run H w y n∈Icc l h → |x-y|≤C*q^n

theorem tiny {C q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ=>C*q^n) atTop (𝓝 0):=by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C

theorem unique_stay {C q : ℝ} (hq : q∈Ioo (0:ℝ) 1) (s : Shrinks H l h C q)
    (w : ℕ → ι) {x y : ℝ} (hx : ∀ n,run H w x n∈Icc l h) (hy : ∀ n,run H w y n∈Icc l h) :
    x=y:=by
  by_contra ne
  obtain ⟨n,hn⟩:=((tiny (C:=C) hq).eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr ne)))).exists
  exact hn.not_ge (s n w x y (hx 0) (hy 0) (hx n) (hy n))

end
end DvShear

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval
variable {ι : Type} [Finite ι] [Nonempty ι]
variable {H : ι → SeriesParallelTree} {l h : ℝ}

private theorem low (f : Band H l h) (w : ℕ → ι) {x : ℝ} (hx : x∈Icc 0 1) (lt : x<l) :
    Tendsto (run H w x) atTop (𝓝 0):=by
  have k (n : ℕ) : run H w x n<l ∧ run H w x (n+1)≤run H w x n:=by
    induction n with
    | zero =>
      refine ⟨lt,?_⟩
      rw [step]
      change ev (H (w 0)) x ≤ x
      rcases hx.1.lt_or_eq with p|p
      · exact (f.dn _ _ ⟨p,lt⟩).le
      rw [←p,eval_zero]
    | succ n ih =>
      have t:=ih.2.trans_lt ih.1
      refine ⟨t,?_⟩
      rw [step _ _ _ (n+1)]
      rcases (closed H w hx (n+1)).1.lt_or_eq with p|p
      · exact (f.dn _ _ ⟨p,t⟩).le
      rw [←p,eval_zero]
  have mono:=antitone_nat_of_succ_le (f:=run H w x) (fun n=>(k n).2)
  let a:=⨅ n,run H w x n
  have bot : 0≤a:=le_ciInf (fun i=>(closed H w hx i).1)
  have lim : Tendsto (run H w x) atTop (𝓝 a):=tendsto_atTop_ciInf mono
    ⟨0,by rintro _ ⟨n,rfl⟩;exact (closed H w hx n).1⟩
  have le:=mono.le_of_tendsto lim
  have al : a<l:=(le 0).trans_lt lt
  rcases bot.lt_or_eq with p|p
  · have e : ∀ᶠ n in atTop,∀ i,ev (H i) (run H w x n)<a:=by
      apply eventually_all.mpr
      intro i
      exact ((eval_continuous (H i)).continuousAt.tendsto.comp lim).eventually (gt_mem_nhds (f.dn i _ ⟨p,al⟩))
    obtain ⟨n,hn⟩:=e.exists
    exact False.elim ((hn (w n)).not_ge (le (n+1)))
  exact p.symm ▸ lim

private theorem high (f : Band H l h) (hb : ∀ i,sp_tree_terminal_bridge_count (H i)=0)
    (w : ℕ → ι) {x : ℝ} (hx : x∈Icc 0 1) (lt : h<x) : ∃ n,run H w x n=1:=by
  by_contra! bad
  have k (n : ℕ) : h<run H w x n ∧ run H w x n≤run H w x (n+1):=by
    have top : run H w x n<1:=(closed H w hx n).2.lt_of_ne (bad n)
    have bot : h<run H w x n:=by
      induction n with
      | zero => exact lt
      | succ n ih =>
        have m:=(closed H w hx n).2.lt_of_ne (bad n)
        exact (ih m).trans (f.up (w n) _ ⟨ih m,m⟩)
    exact ⟨bot,(f.up (w n) _ ⟨bot,top⟩).le⟩
  have mono:=monotone_nat_of_le_succ (f:=run H w x) (fun n=>(k n).2)
  let a:=⨆ n,run H w x n
  have top : a≤1:=ciSup_le (fun i=>(closed H w hx i).2)
  have lim : Tendsto (run H w x) atTop (𝓝 a):=tendsto_atTop_ciSup mono
    ⟨1,by rintro _ ⟨n,rfl⟩;exact (closed H w hx n).2⟩
  have le:=mono.ge_of_tendsto lim
  have al : h<a:=lt.trans_le (le 0)
  rcases top.lt_or_eq with p|p
  · have e : ∀ᶠ n in atTop,∀ i,a<ev (H i) (run H w x n):=by
      apply eventually_all.mpr
      intro i
      exact ((eval_continuous (H i)).continuousAt.tendsto.comp lim).eventually (lt_mem_nhds (f.up i _ ⟨al,p⟩))
    obtain ⟨n,hn⟩:=e.exists
    exact (hn (w n)).not_ge (le (n+1))
  have e : ∀ᶠ n in atTop,∀ i,ev (H i) (run H w x n)=1:=by
    apply eventually_all.mpr
    intro i
    obtain ⟨b,_,bl,sat⟩:=dv_sp_bridge_count_zero_saturates _ (hb i)
    filter_upwards [lim.eventually (lt_mem_nhds (bl.trans_eq p.symm))] with n hn
    exact sat _ ⟨hn.le,(closed H w hx n).2⟩
  obtain ⟨n,hn⟩:=e.exists
  exact bad (n+1) (hn (w n))

end
end DvShear

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval
variable {ι : Type} [Finite ι] [Nonempty ι]
variable {H : ι → SeriesParallelTree} {l h : ℝ}

theorem shrink {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1 ∧ ev (H i) (r i) = r i) :
    ∃ C q : ℝ, 0<C ∧ q∈Ioo 0 1 ∧ Shrinks H (⨅ i,r i) (⨆ i,r i) C q:=by
  obtain ⟨C,q,hc,hq,g⟩:=dv_sp_uniform_inverse_contraction H hH r hr
  exact ⟨C,q,hc,hq,fun n w x y hx hy a b=>g n w _ _ x y a b hx hy rfl rfl⟩

private theorem basins (f : Band H l h) (hb : ∀ i,sp_tree_terminal_bridge_count (H i)=0)
    {C q : ℝ} (hq : q∈Ioo (0:ℝ) 1) (s : Shrinks H l h C q)
    (w : ℕ → ι) {r : ℝ} (stay : ∀ n,run H w r n∈Icc l h) :
    (∀ c∈Ioo 0 r,Tendsto (run H w c) atTop (𝓝 0)) ∧
    (∀ c∈Ioo r 1,∃ n, run H w c n=1):=by
  have r1 : r∈Ioo (0:ℝ) 1:=f.interior (stay 0)
  have r0:=Ioo_subset_Icc_self r1
  constructor
  · intro c hc
    have mem : c∈Icc (0:ℝ) 1:=⟨hc.1.le,(hc.2.trans r1.2).le⟩
    have ex : ∃ n,run H w c n<l:=by
      by_contra! no
      apply hc.2.ne
      apply unique_stay hq s w _ stay
      exact fun n=>⟨no n,(ordered H w mem r0 hc.2.le n).trans (stay n).2⟩
    obtain ⟨n,e⟩:=ex
    have a:=low f (fun j=>w (n+j)) (closed H w mem n) e
    apply (tendsto_add_atTop_iff_nat n).mp
    rw [funext (tail_run H w c n)] at a
    simpa only [add_comm n] using a
  intro c hc
  have mem : c∈Icc (0:ℝ) 1:=⟨(r1.1.trans hc.1).le,hc.2.le⟩
  have ex : ∃ n,h<run H w c n:=by
    by_contra! no
    apply hc.1.ne
    apply unique_stay hq s w stay
    exact fun n=>⟨(stay n).1.trans (ordered H w r0 mem hc.1.le n),no n⟩
  obtain ⟨n,e⟩:=ex
  obtain ⟨k,v⟩:=high f hb (fun j=>w (n+j)) (closed H w mem n) e
  exact ⟨n+k,(tail_run H w c n k).symm.trans v⟩

end
end DvShear

/-- Threshold existence for an arbitrary schedule: a critical input whose orbit stays in J, with everything below converging to 0 and everything above hitting 1. -/
theorem dv_sp_scheduled_threshold_exists {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i) :
    ∃ R : (ℕ → Fin (m+1)) → ℝ,
      (∀ w, ∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ Set.Icc (⨅ i, r i) (⨆ i, r i)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (0:ℝ) (R w), Filter.Tendsto (dv_sp_scheduled_orbit (H ∘ w) c) Filter.atTop (nhds 0)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (R w) 1, ∃ n, dv_sp_scheduled_orbit (H ∘ w) c n = 1) := by
  have b:=DvShear.band H (fun i=>(hH i).1) r hr
  obtain ⟨C,q,_,hq,s⟩:=DvShear.shrink H hH r hr
  choose R stay using DvShear.exists_trap b
  have d:=fun w=>DvShear.basins b (fun i=>(hH i).1) hq s w (stay w)
  exact ⟨R,stay,fun w=>(d w).1,fun w=>(d w).2⟩
