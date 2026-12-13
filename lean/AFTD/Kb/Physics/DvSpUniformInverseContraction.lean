import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbitSucc
import AFTD.Kb.Physics.DvSpLogElasticityFirstFactorMono
import AFTD.Kb.Physics.DvSpLogElasticitySecondFactorMono
import AFTD.Kb.Physics.DvSpSchmidtLossDerivative
import AFTD.Kb.Physics.DvSpSchmidtLossScaledAddStrict
import AFTD.Kb.Physics.DvSpBridgeZeroPowerStrict
import AFTD.Kb.Physics.DvSpHierarchicalPhaseClassification
import AFTD.Kb.Physics.DvSpBridgeZeroFixedPointUnique
import AFTD.Kb.Physics.DvSpBridgeCountOne
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.DvSpBridgeCountZeroSaturates
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.DvSpParallelSchmidtLossAdd
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxBddAbove
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxBddAbove
import AFTD.Kb.GameTheoryEconomics.LoomisMuBAuxBddBelow
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAuxBddBelow
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Tcs.C

/-!
# dv_sp_uniform_inverse_contraction

Topic: quantum_mechanics   Node: 88ad50c9e58e

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

There are C>0 and q in (0,1) such that whenever two points x,y of J have length-n schedule images a,b that also lie in J, then |x−y| ≤ C q^n.
-/

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private def shift (d z t : ℝ) := t*z+d*(t-1)
private def slope (d x z t : ℝ) :=
    dvTmpD (t*x)*x*dvTmpF (shift d z t)-dvTmpF (t*x)*(dvTmpD (shift d z t)*(z+d))

private theorem negative {x z t : ℝ} (hz : 0<z) (hx : z<x) (ht : 0<t) :
    slope 0 x z t<0:=by
  have a:=mul_pos ht hz
  have b:=mul_pos ht (hz.trans hx)
  have h:=dvTmp_elasticity_strict dvTmpA_mono dvTmpB_mono
    (show t*z∈Ioi (0:ℝ) from a) (show t*x∈Ioi (0:ℝ) from b) (mul_lt_mul_of_pos_left hx ht)
  have k:=(div_lt_div_iff₀ (dvTmpF_pos _ a) (dvTmpF_pos _ b)).mp h
  apply lt_of_mul_lt_mul_left _ ht.le
  simp only [slope,shift,zero_mul,add_zero,mul_zero]
  linarith only [k]

private theorem smooth {x : ℝ} (hx : 0<x) : ContinuousAt dvTmpD x:=by
  have t : Continuous dvTmpZ:=by unfold dvTmpZ;fun_prop
  unfold dvTmpD
  exact ((continuousAt_const.sub t.continuousAt).neg).div t.continuousAt (dvTmpZ_props x hx).1.ne'

private theorem slack {K : Set ℝ} (hk : IsCompact K)
    (X Z : ℝ → ℝ) (S : ℝ)
    (hx : ∀ y∈K,ContinuousAt X y) (hz : ∀ y∈K,ContinuousAt Z y)
    (gap : ∀ y∈K,0<Z y ∧ Z y<X y) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ p∈K ×ˢ Icc 1 S,slope d (X p.1) (Z p.1) p.2 < 0:=by
  apply (hk.prod isCompact_Icc).eventually_forall_of_forall_eventually
  rintro ⟨y,t⟩ ⟨a,b⟩
  change y∈K at a
  change t∈Icc 1 S at b
  have ht : 0<t:=lt_of_lt_of_le zero_lt_one b.1
  obtain ⟨p,q⟩:=gap y a
  let P : ℝ × ℝ × ℝ:=(0,y,t)
  have Xc : ContinuousAt (fun w : ℝ × ℝ × ℝ => X w.2.1) P:=
    (hx y a).comp (continuous_fst.comp continuous_snd).continuousAt
  have Zc : ContinuousAt (fun w : ℝ × ℝ × ℝ => Z w.2.1) P:=
    (hz y a).comp (continuous_fst.comp continuous_snd).continuousAt
  let A := fun w : ℝ × ℝ × ℝ => w.2.2*X w.2.1
  let B := fun w : ℝ × ℝ × ℝ => shift w.1 (Z w.2.1) w.2.2
  have ac : ContinuousAt A P:=by unfold A;fun_prop
  have bc : ContinuousAt B P:=by unfold B shift;fun_prop
  have ap : 0<A P:=mul_pos ht (p.trans q)
  have bp : 0<B P:=by simpa [B,P,shift] using mul_pos ht p
  have cont : ContinuousAt (fun w : ℝ × ℝ × ℝ => slope w.1 (X w.2.1) (Z w.2.1) w.2.2) P:=by
    exact ((((smooth ap).comp ac).mul Xc).mul ((dvTmpF_deriv _ bp).continuousAt.comp bc)).sub
      (((dvTmpF_deriv _ ap).continuousAt.comp ac).mul (((smooth bp).comp bc).mul (Zc.add continuous_fst.continuousAt)))
  exact cont.eventually (gt_mem_nhds (negative p q ht))

end
end DvShear

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem scaled {x z d s : ℝ} (hz : 0<z) (hx : 0<x) (hd : 0<d)
    (hs : 1<s) (h : ∀ t∈Icc 1 s,slope d x z t < 0) :
    dvTmpF (s*x) ≤ dvTmpF (shift d z s) * (dvTmpF x / dvTmpF z):=by
  have sp (t : ℝ) (ht : t∈Icc 1 s) : 0<shift d z t:=by
    have h1 : 0<t:=zero_lt_one.trans_le ht.1
    exact add_pos_of_pos_of_nonneg (mul_pos h1 hz) (mul_nonneg hd.le (sub_nonneg.mpr ht.1))
  let f:=fun t : ℝ=>dvTmpF (t*x)/dvTmpF (shift d z t)
  have derivs (t : ℝ) (ht : t∈Icc 1 s) :
      HasDerivAt f (slope d x z t/(dvTmpF (shift d z t))^2) t:=by
    have tp : 0<t:=zero_lt_one.trans_le ht.1
    have a : HasDerivAt (fun u : ℝ=>u*x) x t:=by simpa using (hasDerivAt_id' t).mul_const x
    have b : HasDerivAt (shift d z) (z+d) t:=by
      simpa only [one_mul,mul_one,Pi.add_def,show shift d z = (fun u => u*z + d*(u-1)) from rfl] using (((hasDerivAt_id' t).mul_const z).add (((hasDerivAt_id' t).sub_const 1).const_mul d))
    exact ((dvTmpF_deriv _ (mul_pos tp hx)).comp t a).div ((dvTmpF_deriv _ (sp t ht)).comp t b)
      (dvTmpF_pos _ (sp t ht)).ne'
  have anti : StrictAntiOn f (Icc 1 s):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht=>(derivs t ht).continuousAt.continuousWithinAt
    intro t ht
    have m:=interior_subset ht
    rw [(derivs t m).deriv]
    exact div_neg_of_neg_of_pos (h t m) (sq_pos_of_pos (dvTmpF_pos _ (sp t m)))
  have top : s∈Icc 1 s:=⟨hs.le,le_rfl⟩
  have k:=anti (show (1:ℝ)∈Icc 1 s from ⟨le_rfl,hs.le⟩) top hs
  change dvTmpF (s*x)/dvTmpF (shift d z s)<dvTmpF (1*x)/dvTmpF (shift d z 1) at k
  rw [one_mul,show shift d z 1=z by simp [shift]] at k
  rw [mul_comm (dvTmpF (shift d z s))]
  exact (div_lt_iff₀ (dvTmpF_pos _ (sp s top))).mp k |>.le

end
end DvShear

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval
private def loss (H : SeriesParallelTree) (y : ℝ) := -Real.log (ev H y)
private theorem below (H : SeriesParallelTree) {y : ℝ} (hy : y∈Ioo 0 1) (hu : ev H y<1) :
    0<loss H y:=neg_pos.mpr (Real.log_neg (eval_unit H _ hy).1 hu)
private theorem lc (H : SeriesParallelTree) {y : ℝ} (hy : y∈Ioo 0 1) :
    ContinuousAt (loss H) y:=
  ((eval_continuous H).continuousAt.log (eval_unit H _ hy).1.ne').neg

private theorem unsat (A B : SeriesParallelTree) {y : ℝ} (hy : y∈Ioo 0 1)
    (hu : ev (.parallel A B) y<1) :
    ev A y<1 ∧ ev B y<1 ∧ dvTmpF (loss (.parallel A B) y)=dvTmpF (loss A y)+dvTmpF (loss B y):=by
  have a:=eval_unit A y hy
  have b:=eval_unit B y hy
  change dv_sp_parallel (ev A y) (ev B y)<1 at hu
  have u : ev A y<1:=a.2.lt_of_ne (by
    intro h
    rw [h,parallel_one_left _ ⟨b.1.le,b.2⟩] at hu;exact lt_irrefl _ hu)
  have v : ev B y<1:=b.2.lt_of_ne (by
    intro h
    rw [h,parallel_one_right _ ⟨a.1.le,a.2⟩] at hu;exact lt_irrefl _ hu)
  refine ⟨u,v,?_⟩
  unfold loss
  rw [dvTmp_loss_of_concurrence _ (eval_unit _ _ hy).1,dvTmp_loss_of_concurrence _ a.1,
    dvTmp_loss_of_concurrence _ b.1]
  exact dv_sp_parallel_schmidt_loss_add _ _ ⟨a.1,u⟩ ⟨b.1,v⟩ hu

private theorem distinct (A B : SeriesParallelTree) {y : ℝ} (hy : y∈Ioo 0 1)
    (hu : ev (.parallel A B) y<1) :
    loss (.parallel A B) y<loss A y ∧ loss (.parallel A B) y<loss B y:=by
  obtain ⟨a,b,e⟩:=unsat A B hy hu
  have x:=below A hy a
  have v:=below B hy b
  have z:=below _ hy hu
  constructor
  · by_contra! le
    have k:=dvTmpF_strictAnti.antitoneOn x z le
    linarith [dvTmpF_pos _ v]
  by_contra! le
  have k:=dvTmpF_strictAnti.antitoneOn v z le
  linarith [dvTmpF_pos _ x]

private theorem weak (H : SeriesParallelTree) {y s : ℝ} (hy : y∈Ioo 0 1) (hs : 1<s) :
    s*loss H y≤loss H (y^s):=by
  have q : y^s∈Ioo (0:ℝ) 1:=⟨Real.rpow_pos_of_pos hy.1 s,
    Real.rpow_lt_one hy.1.le hy.2 (zero_lt_one.trans hs)⟩
  unfold loss
  rw [←dvTmp_rpow_log_loss _ _ (eval_unit H y hy).1]
  exact neg_le_neg (Real.log_le_log (eval_unit H _ q).1 (power_both H y s hy hs).1)

private theorem boost (A B : SeriesParallelTree) {y s d : ℝ} (hy : y∈Ioo 0 1)
    (hu : ev (.parallel A B) y<1) (hs : 1<s) (hd : 0<d)
    (u : ∀ t∈Icc 1 s,slope d (loss A y) (loss (.parallel A B) y) t < 0)
    (v : ∀ t∈Icc 1 s,slope d (loss B y) (loss (.parallel A B) y) t < 0) :
    shift d (loss (.parallel A B) y) s ≤ loss (.parallel A B) (y^s):=by
  let H:=SeriesParallelTree.parallel A B
  have p:=zero_lt_one.trans hs
  have q : y^s∈Ioo (0:ℝ) 1:=⟨Real.rpow_pos_of_pos hy.1 s,Real.rpow_lt_one hy.1.le hy.2 p⟩
  have hq : ev H (y^s)<1:=lt_of_le_of_lt ((power_both H y s hy hs).1)
    (Real.rpow_lt_one (eval_unit H y hy).1.le hu p)
  obtain ⟨a,b,e⟩:=unsat A B hy hu
  obtain ⟨a',b',e'⟩:=unsat A B q hq
  have x:=below A hy a
  have w:=below B hy b
  have z:=below H hy hu
  have k : 0<shift d (loss H y) s:=by unfold shift;have:=sub_pos.mpr hs;positivity
  have sa:=scaled z x hd hs u
  have sb:=scaled z w hd hs v
  have fa:=dvTmpF_strictAnti.antitoneOn (mul_pos p x) (below A q a') (weak A hy hs)
  have fb:=dvTmpF_strictAnti.antitoneOn (mul_pos p w) (below B q b') (weak B hy hs)
  have key : dvTmpF (loss H (y^s)) ≤ dvTmpF (shift d (loss H y) s):=by
    refine e'.le.trans ((add_le_add (fa.trans sa) (fb.trans sb)).trans ?_)
    rw [←mul_add,←add_div,←e,div_self (dvTmpF_pos _ z).ne',mul_one]
  by_contra! lt
  exact key.not_gt (dvTmpF_strictAnti (below H q hq) k lt)

end
end DvShear

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval

private theorem series_loss (A B : SeriesParallelTree) {y : ℝ} (hy : y∈Ioo 0 1) :
    loss (.series A B) y=loss A y+loss B y:=by
  simp only [loss,dv_sp_concurrence_eval,Real.log_mul (eval_unit A _ hy).1.ne' (eval_unit B _ hy).1.ne']
  ring

private theorem amplify {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ Ioo 0 1)
    (S : ℝ) (H : SeriesParallelTree) (hb : sp_tree_terminal_bridge_count H=0) {u : ℝ} (hu : u<1) :
    ∃ d : ℝ, 0<d ∧ ∀ y∈K,ev H y≤u → ∀ s : ℝ,1<s → s≤S →
      s*loss H y+d*(s-1)≤loss H (y^s):=by
  induction H generalizing u with
  | leaf => simp [sp_tree_terminal_bridge_count] at hb
  | series A B ia ib =>
    have m : (u+1)/2<1:=by linarith
    simp only [sp_tree_terminal_bridge_count,Nat.add_eq_zero_iff] at hb
    obtain ⟨a,ap,ga⟩:=ia hb.1 m
    obtain ⟨b,bp,gb⟩:=ib hb.2 m
    refine ⟨min a b,lt_min ap bp,?_⟩
    intro y hy e s hs st
    have h:=hi hy
    have q : y^s∈Ioo (0:ℝ) 1:=⟨Real.rpow_pos_of_pos h.1 s,
      Real.rpow_lt_one h.1.le h.2 (zero_lt_one.trans hs)⟩
    rw [series_loss A B h,series_loss A B q]
    by_cases ha : ev A y ≤ (u+1)/2
    · have t:=mul_le_mul_of_nonneg_right (min_le_left a b) (sub_nonneg.mpr hs.le)
      linarith only [t,ga y hy ha s hs st,weak B h hs]
    have t:=mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hs.le)
    have hb' : ev B y ≤ (u+1)/2:=by
      by_contra! no
      change ev A y*ev B y≤u at e
      have p:=(eval_unit A y h).1
      have v:=(eval_unit B y h).1
      nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge ha)) (sub_pos.mpr no),
        mul_nonneg (show 0≤(u+1)/2 by nlinarith) (sub_nonneg.mpr (lt_of_not_ge ha).le),
        mul_nonneg (show 0≤(u+1)/2 by nlinarith) (sub_nonneg.mpr no.le),sq_nonneg (u-1)]
    linarith only [t,gb y hy hb' s hs st,weak A h hs]
  | parallel A B _ _ =>
    let P:=SeriesParallelTree.parallel A B
    let L:=K∩{y | ev P y≤u}
    have hl : IsCompact L:=hk.inter_right (isClosed_le (eval_continuous P) continuous_const)
    have c (T : SeriesParallelTree) : ∀ y∈L, ContinuousAt (loss T) y:=fun y h=>lc T (hi h.1)
    have sa:=slack hl (loss A) (loss P) S (c A) (c P) (by
      intro y h
      have e:=lt_of_le_of_lt (show ev P y≤u from h.2) hu
      exact ⟨below P (hi h.1) e,(distinct A B (hi h.1) e).1⟩)
    have sb:=slack hl (loss B) (loss P) S (c B) (c P) (by
      intro y h
      have e:=lt_of_le_of_lt (show ev P y≤u from h.2) hu
      exact ⟨below P (hi h.1) e,(distinct A B (hi h.1) e).2⟩)
    obtain ⟨d,dp,x,z⟩:=((show ∀ᶠ d in 𝓝[>] (0:ℝ),0<d from self_mem_nhdsWithin).and
      ((sa.and sb).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨d,dp,?_⟩
    intro y hy e s hs st
    apply boost A B (hi hy) (e.trans_lt hu) hs dp
    · exact fun t ht=>x (y,t) ⟨⟨hy,e⟩,ht.1,ht.2.trans st⟩
    exact fun t ht=>z (y,t) ⟨⟨hy,e⟩,ht.1,ht.2.trans st⟩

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

structure Band (H : ι → SeriesParallelTree) (l h : ℝ) : Prop where
  lp : 0<l
  ho : h<1
  lh : l≤h
  dn : ∀ i, ∀ x∈Ioo 0 l, ev (H i) x<x
  up : ∀ i, ∀ x∈Ioo h 1, x<ev (H i) x
  left : ∀ i, ev (H i) l≤l
  right : ∀ i, h≤ev (H i) h

theorem band (H : ι → SeriesParallelTree) (hb : ∀ i,sp_tree_terminal_bridge_count (H i)=0)
    (r : ι → ℝ) (hr : ∀ i, r i∈Ioo (0:ℝ) 1 ∧ ev (H i) (r i)=r i) :
    Band H (⨅ i,r i) (⨆ i,r i):=by
  have a (i) : (⨅ j,r j) ≤ r i:=ciInf_le (finite_range r).bddBelow i
  have b (i) : r i ≤ (⨆ j,r j):=le_ciSup (finite_range r).bddAbove i
  obtain ⟨i,hi⟩:=Finite.exists_min r
  obtain ⟨j,hj⟩:=Finite.exists_max r
  have lp:=lt_of_lt_of_le (hr i).1.1 (le_ciInf hi)
  have ho:=lt_of_le_of_lt (ciSup_le hj) (hr j).1.2
  have d (k):=dv_sp_bridge_zero_fixed_point_unique _ (hb k) _ (hr k).1 (hr k).2
  refine ⟨lp,ho,(a i).trans (b i),?_,?_,?_,?_⟩
  · exact fun k x hx=>(d k).1 _ ⟨hx.1,hx.2.trans_le (a k)⟩
  · exact fun k x hx=>(d k).2 _ ⟨(b k).trans_lt hx.1,hx.2⟩
  · intro k
    rcases (a k).lt_or_eq with lt|eq
    · exact ((d k).1 _ ⟨lp,lt⟩).le
    rw [eq,(hr k).2]
  intro k
  rcases (b k).lt_or_eq with lt|eq
  · exact ((d k).2 _ ⟨lt,ho⟩).le
  rw [←eq,(hr k).2]

theorem Band.interior (f : Band H l h) : Icc l h ⊆ Ioo (0:ℝ) 1:=
  fun _ a=>⟨f.lp.trans_le a.1,a.2.trans_lt f.ho⟩

theorem Band.back (f : Band H l h) (i : ι) {x : ℝ} (hx : x∈Icc 0 1)
    (he : ev (H i) x ∈ Icc l h) : x∈Icc l h:=by
  constructor
  · by_contra! bad
    rcases hx.1.lt_or_eq with p|p
    · exact bad.not_ge (he.1.trans (f.dn i x ⟨p,bad⟩).le)
    have:=he.1
    rw [←p,eval_zero] at this;exact f.lp.not_ge this
  by_contra! bad
  rcases hx.2.lt_or_eq with p|p
  · exact bad.not_ge ((f.up i x ⟨bad,p⟩).le.trans he.2)
  have:=he.2
  rw [p,eval_one] at this;exact f.ho.not_ge this

abbrev run (H : ι → SeriesParallelTree) (w : ℕ → ι) (x : ℝ) := dv_sp_scheduled_orbit (H ∘ w) x
theorem step (H : ι → SeriesParallelTree) (w : ℕ → ι) (x : ℝ) (n : ℕ) :
    run H w x (n+1)=ev (H (w n)) (run H w x n):=rfl

theorem closed (H : ι → SeriesParallelTree) (w : ℕ → ι) {x : ℝ} (hx : x∈Icc 0 1)
    (n : ℕ) : run H w x n∈Icc 0 1:=by
  induction n with
  | zero => exact hx
  | succ n ih => exact eval_closed _ _ ih

theorem ordered (H : ι → SeriesParallelTree) (w : ℕ → ι) {x y : ℝ}
    (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) (le : x≤y) (n : ℕ) :
    run H w x n≤run H w y n:=by
  induction n with
  | zero => exact le
  | succ n ih => exact eval_mono (H (w n)) (closed H w hx n) (closed H w hy n) ih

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

private def t (x : ℝ) := -Real.log x
private def gap (x y : ℝ) := t x/t y-1
private theorem bounds (f : Band H l h) {x : ℝ} (hx : x∈Icc l h) :
    t h≤t x ∧ t x≤t l:=by
  exact ⟨neg_le_neg (Real.log_le_log (f.interior hx).1 hx.2),
    neg_le_neg (Real.log_le_log f.lp hx.1)⟩

private theorem estimate (f : Band H l h) {x y : ℝ} (hx : x∈Icc l h) (hy : y∈Icc l h)
    (le : x≤y) : |x-y|≤t l*gap x y ∧ t x/t y ≤ t l/t h:=by
  have hp : 0<t h:=neg_pos.mpr (Real.log_neg (f.lp.trans_le f.lh) f.ho)
  have a:=bounds f hx
  have b:=bounds f hy
  have yp:=hp.trans_le b.1
  refine ⟨?_,(div_le_div_of_nonneg_right a.2 yp.le).trans (div_le_div_of_nonneg_left (hp.trans_le (a.1.trans a.2)).le hp b.1)⟩
  obtain ⟨px,_⟩:=f.interior hx
  obtain ⟨py,yo⟩:=f.interior hy
  have logxy:=Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at logxy
  have div : x/y-1≤x-y:=by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ py).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr yo.le)]
  have k : y-x≤t x-t y:=by unfold t;linarith only [logxy,div]
  rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
  have gp : 0≤gap x y:=sub_nonneg.mpr ((one_le_div yp).mpr (by unfold t;linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_right b.2 gp)
  rw [gap,mul_sub,mul_div_cancel₀ _ yp.ne',mul_one]
  exact k

private theorem expand (f : Band H l h) (hb : ∀ i,sp_tree_terminal_bridge_count (H i)=0) :
    ∃ q : ℝ,q∈Ioo 0 1 ∧ ∀ i,∀ x∈Icc l h,∀ y∈Icc l h,x≤y →
      ev (H i) y∈Icc l h → gap x y≤q*gap (ev (H i) x) (ev (H i) y):=by
  have hp : 0<t h:=neg_pos.mpr (Real.log_neg (f.lp.trans_le f.lh) f.ho)
  have lp:=hp.trans_le (bounds f (show l∈Icc l h from ⟨le_rfl,f.lh⟩)).1
  choose d dp big using fun i=>amplify isCompact_Icc f.interior (t l/t h) (H i) (hb i) f.ho
  obtain ⟨j,m⟩:=Finite.exists_min d
  have p:=dp j
  have den : 0<t l+d j:=by positivity
  refine ⟨t l/(t l+d j),⟨div_pos lp den,(div_lt_one den).mpr (by linarith)⟩,?_⟩
  intro i x hx y hy le out
  have vp:=hp.trans_le (bounds f out).1
  have yp:=hp.trans_le (bounds f hy).1
  rcases le.lt_or_eq with lt|eq
  · obtain ⟨s,hs,ys⟩:=DvSingleCrossingWork.rpow_connects _ _ (f.interior hx) (f.interior hy) lt
    have rel : t x/t y=s:=by
      rw [←ys,div_eq_iff yp.ne']
      exact dvTmp_rpow_log_loss _ _ (f.interior hy).1
    have hi:=big i y hy out.2 s hs (rel ▸ (estimate f hx hy le).2)
    rw [ys] at hi
    change s*t (ev (H i) y)+d i*(s-1) ≤ t (ev (H i) x) at hi
    let u:=ev (H i) y
    let v:=ev (H i) x
    have mid : d j*(s-1)≤gap v u*t u - (s-1)*t u:=by
      unfold gap
      rw [sub_mul,div_mul_cancel₀ _ vp.ne']
      dsimp [v,u];linarith only [hi,mul_le_mul_of_nonneg_right (m i) (sub_nonneg.mpr hs.le)]
    have comp : 0≤gap v u-(s-1):=by
      have h:=le_trans (mul_nonneg p.le (sub_nonneg.mpr hs.le)) mid
      rw [←sub_mul] at h
      exact nonneg_of_mul_nonneg_left h vp
    rw [show gap x y=s-1 by unfold gap;rw [rel],div_mul_eq_mul_div,le_div_iff₀ den]
    have inc:=mul_le_mul_of_nonneg_left (bounds f out).2 comp
    change (s-1)*(t l+d j)≤t l*gap v u
    change (gap v u-(s-1))*t u≤_ at inc
    linarith only [mid,inc]
  subst y
  simp only [gap,div_self yp.ne',div_self vp.ne',sub_self,mul_zero,le_refl]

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

private theorem decay (f : Band H l h) (hb : ∀ i,sp_tree_terminal_bridge_count (H i)=0) :
    ∃ C q : ℝ, 0<C ∧ q∈Ioo 0 1 ∧ ∀ n (w : ℕ → ι) (x y : ℝ),
      x∈Icc l h → y∈Icc l h → run H w x n∈Icc l h → run H w y n∈Icc l h → |x-y|≤C*q^n:=by
  obtain ⟨q,hq,grow⟩:=expand f hb
  have hp : 0<t h:=neg_pos.mpr (Real.log_neg (f.lp.trans_le f.lh) f.ho)
  have lp:=hp.trans_le (bounds f (show l∈Icc l h from ⟨le_rfl,f.lh⟩)).1
  have chain (n : ℕ) (w : ℕ → ι) (x y : ℝ) (hx : x∈Icc l h) (hy : y∈Icc l h) (le : x≤y)
      (xn : run H w x n∈Icc l h) (yn : run H w y n∈Icc l h) :
      gap x y≤q^n*gap (run H w x n) (run H w y n):=by
    have x0:=Ioo_subset_Icc_self (f.interior hx)
    have y0:=Ioo_subset_Icc_self (f.interior hy)
    induction n with
    | zero => rw [pow_zero,one_mul];exact le_rfl
    | succ n ih =>
      have a:=f.back (w n) (closed H w x0 n) xn
      have b:=f.back (w n) (closed H w y0 n) yn
      refine (ih a b).trans ?_
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (grow _ _ a _ b (ordered H w x0 y0 le n) yn) (pow_nonneg hq.1.le _)
  refine ⟨t l*(t l/t h),q,by positivity,hq,?_⟩
  intro n w x y hx hy xn yn
  have aux (x y : ℝ) (hx : x∈Icc l h) (hy : y∈Icc l h) (xn : run H w x n∈Icc l h)
      (yn : run H w y n∈Icc l h) (le : x≤y) : |x-y|≤t l*(t l/t h)*q^n:=by
    have endLe:=ordered H w (Ioo_subset_Icc_self (f.interior hx)) (Ioo_subset_Icc_self (f.interior hy)) le n
    have high : gap (run H w x n) (run H w y n)≤t l/t h:=
      (sub_le_self _ zero_le_one).trans (estimate f xn yn endLe).2
    have out:=(chain n w x y hx hy le xn yn).trans (mul_le_mul_of_nonneg_left high (pow_nonneg hq.1.le _))
    exact (estimate f hx hy le).1.trans ((mul_le_mul_of_nonneg_left out lp.le).trans_eq (by ring))
  rcases le_total x y with le|le
  · exact aux x y hx hy xn yn le
  rw [abs_sub_comm];exact aux y x hy hx yn xn le

end
end DvShear

/-- Uniform inverse contraction: points of J whose length-n schedule images both land in J are exponentially close. -/
theorem dv_sp_uniform_inverse_contraction {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i) :
    ∃ C q : ℝ, 0 < C ∧ q ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ (n : ℕ) (w : ℕ → Fin (m+1)) (a b x y : ℝ),
        a ∈ Set.Icc (⨅ i, r i) (⨆ i, r i) → b ∈ Set.Icc (⨅ i, r i) (⨆ i, r i) →
        x ∈ Set.Icc (⨅ i, r i) (⨆ i, r i) → y ∈ Set.Icc (⨅ i, r i) (⨆ i, r i) →
        dv_sp_scheduled_orbit (H ∘ w) x n = a → dv_sp_scheduled_orbit (H ∘ w) y n = b →
        |x - y| ≤ C * q ^ n := by
  obtain ⟨C,q,hc,hq,work⟩:=DvShear.decay (DvShear.band H (fun i=>(hH i).1) r hr) (fun i=>(hH i).1)
  refine ⟨C,q,hc,hq,?_⟩
  rintro n w a b x y ha hb hx hy rfl rfl
  exact work n w x y hx hy ha hb
