import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotPrefixCheck
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.Tcs.PinwheelLargeSecondPeriodFirstFold
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.C

/-!
# pinwheel_six_team_unknown_pivot_prefix_excludes_failure

Topic: algorithms   Node: 0f323dce999b

Provenance: helper lemma. Prospective-pivot proof for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49266, 49271 and 49291.

Under the six-team density, proper-subfamily and failed-fold hypotheses, the prospective-pivot prefix check rejects the actual first period. Therefore a passing finite check excludes all such instances at that period.
-/

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace PinwheelFuture2742
open SixTree2742

theorem eligible_interval (ts : List Team) (r m a b : ℕ) (d : ℚ)
    (lo : ratio a grid ≤ d) (hi : d ≤ ratio b grid)
    (mass : goal ≤ fraction (sum rate ts)+r*d)
    (sp : 0 < cap-fraction (sum (fracAfter (grid,a)) ts))
    (ineq : goal < fraction (sum rate ts)+d+(1-d+ratio 1 m)*(cap-fraction (sum (fracAfter (grid,a)) ts))) :
    interval ts r m a b=true := by
  unfold interval
  apply decide_eq_true
  have hmass : goal ≤ fraction (sum rate ts)+(r:ℚ)*ratio b grid := by
    exact mass.trans (add_le_add_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg r)) _)
  refine ⟨hmass,sp,?_⟩
  let spare:=cap-fraction (sum (fracAfter (grid,a)) ts)
  change goal < fraction (sum rate ts)+d+(1-d+ratio 1 m)*spare at ineq
  by_cases slope : spare ≤ 1
  · apply lt_of_lt_of_le ineq
    apply le_trans _ (le_max_right _ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr slope)]
  · apply lt_of_lt_of_le ineq
    apply le_trans _ (le_max_left _ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (le_of_not_ge slope))]

theorem possible_of (ts : List Team) (r m : ℕ) (d : ℚ)
    (valid : ∀a b,ratio a grid ≤ d → d ≤ ratio b grid → interval ts r m a b=true)
    (h a b : ℕ) (lo : ratio a grid ≤ d) (hi : d ≤ ratio b grid) :
    possible ts r m h a b=true := by
  induction h generalizing a b with
  | zero => exact valid a b lo hi
  | succ h ih =>
    simp only [possible,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨valid a b lo hi,?_⟩
    by_cases e : d ≤ ratio ((a+b)/2) grid
    · exact Or.inl (ih _ _ lo e)
    · exact Or.inr (ih _ _ (le_of_not_ge e) hi)

theorem q_iff (a x p y z : ℕ) (ha : 0 < a) : q (a,x) (p,y) ≤ z ↔ p*(a-x) ≤ z*a := by
  change (p*(a-x)+a-1)/a ≤ z ↔ _
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul]
  omega

theorem q_compare (a x b y p t : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : x < a) (hy : y < b)
    (le : ratio y b ≤ ratio x a) : q (a,x) (p,t) ≤ q (b,y) (p,t) := by
  apply (q_iff _ _ _ _ _ ha).mpr
  have know := (q_iff b y p t (q (b,y) (p,t)) hb).mp le_rfl
  have cross := (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast ha)).mp le
  have xy : y*a ≤ x*b := by exact_mod_cast cross
  apply Nat.le_of_mul_le_mul_right (c:=b) _ hb
  calc
    p*(a-x)*b ≤ p*(b-y)*a := by
      have factor : (a-x)*b ≤ (b-y)*a := by
        rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a]
        omega
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left p factor
    _ ≤ q (b,y) (p,t)*a*b := by
      have z:=Nat.mul_le_mul_right a know
      simpa only [Nat.mul_assoc,Nat.mul_comm b a] using z

theorem cast_fraction (f : Fr) : ((fraction f : ℚ):ℝ)=val f := by
  simp [fraction,val]

theorem sum_compare (u v : Team) (ts : List Team) (gu : Good u) (pv : 0 < v.1) (hv : v.2 < v.1)
    (comp : ratio v.2 v.1 ≤ ratio u.2 u.1) (good : ∀t∈ts,Good t) :
    fraction (sum (fracAfter v) ts) ≤ fraction (sum (fracAfter u) ts) := by
  have vpos (t : Team) (tpos : Good t) : 0 < q v t :=
    PinwheelFirstFold.qpos pv hv (good_period tpos)
  have upos (t : Team) (tpos : Good t) : 0 < q u t := q_pos gu tpos
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tg:=good t (.head _)
    have all : ∀z∈ts,Good z := fun z h=>good z (.tail _ h)
    have cmp:=q_compare u.1 u.2 v.1 v.2 t.1 t.2 (good_period gu) pv gu.2 hv comp
    have rel : val (fracAfter v t) ≤ val (fracAfter u t) := by
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast upos t tg) (by exact_mod_cast cmp)
    have tail : val (sum (fracAfter v) ts) ≤ val (sum (fracAfter u) ts) := by
      simpa only [←cast_fraction] using (show ((fraction (sum (fracAfter v) ts):ℚ):ℝ) ≤ ((fraction (sum (fracAfter u) ts):ℚ):ℝ) by exact_mod_cast ih all)
    have left:=plus_val (a:=fracAfter v t) (b:=sum (fracAfter v) ts) (vpos t tg)
      (sum_pos _ _ (fun z h=>vpos z (all z h)))
    have right:=plus_val (a:=fracAfter u t) (b:=sum (fracAfter u) ts) (upos t tg)
      (sum_pos _ _ (fun z h=>upos z (all z h)))
    have e : val (sum (fracAfter v) (t::ts)) ≤ val (sum (fracAfter u) (t::ts)) := by
      rw [sum,sum,left,right];exact add_le_add rel tail
    rw [←cast_fraction,←cast_fraction] at e
    exact_mod_cast e
end PinwheelFuture2742
end

section
set_option autoImplicit false
set_option Elab.async false
namespace PinwheelFuture2742
open SixTree2742

theorem cast_ratio (a b : ℕ) : ((ratio a b:ℚ):ℝ)=(a:ℝ)/b := by simp [ratio]

theorem gain_upper {a : Team} (ga : Good a) {m : ℕ} (hm : 0 < m) :
    val (gain a m) ≤ 1-val (rate a)+(1:ℝ)/m := by
  have den : (0:ℝ) < a.1 := by exact_mod_cast good_period ga
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have ap : 1 ≤ a.1 := good_period ga
  unfold gain val SixTree2742.rate
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ga.2.le,Nat.cast_sub ap]
  push_cast
  field_simp
  nlinarith only [den]

theorem future_necessary {p x : I→ℕ} (F : Hyp p x) (l : List I) (nd : l.Nodup)
    (incomplete : l.length < 6) (m : ℕ) (hm : 0 < m) (lower : ∀j : I,j∉l → m ≤ p j) :
    future (l.map (teams p x)) (6-l.length) m=true := by
  classical
  let t:=teams p x
  let ts:=l.map t
  let s:=l.toFinset
  let u:=Finset.univ \ s
  let n:=6-l.length
  let d (j : I) : ℝ := (x j:ℝ)/p j
  have sc : s.card=l.length := List.toFinset_card_of_nodup nd
  have uc : u.card=n := by
    have h:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    change (Finset.univ \ s).card=6-l.length
    simp only [Finset.card_univ,Fintype.card_fin,sc] at h; omega
  have ne : u.Nonempty := Finset.card_pos.mp (by rw [uc];dsimp [n];omega)
  obtain ⟨i,hi,high⟩:=Finset.exists_max_image u d ne
  have il : i∉l := by simpa [u,s] using hi
  have ig : Good (t i) := good F i
  have ir : ratio (x i) (p i) < 1 := by
    apply (div_lt_one (by exact_mod_cast good_period ig)).mpr
    exact_mod_cast ig.2
  have ir0 : 0 ≤ ratio (x i) (p i) := by unfold ratio;positivity
  have dp : d i=val (rate (t i)) := rfl
  let raw:=sum rate ts
  have rv : val raw=∑j∈s,d j := sum_indices _ _ nd (fun j _=>rate_pos (good F j))
  have rcast : ((ratio (x i) (p i):ℚ):ℝ)=d i := cast_ratio _ _
  have masses : val target ≤ val raw+(n:ℝ)*d i := by
    have whole : s∪u=Finset.univ := by ext j;simp [u]
    have dis : Disjoint s u := by rw [Finset.disjoint_left];intro j h k;exact (Finset.mem_sdiff.mp k).2 h
    have le : ∑j∈u,d j ≤ ∑_j∈u,d i := Finset.sum_le_sum (fun j hj=>high j hj)
    simp only [Finset.sum_const,nsmul_eq_mul,uc] at le
    rw [rv]
    have h:=F.total
    change val target ≤ ∑j:Fin 6,d j at h
    rw [←whole,Finset.sum_union dis] at h
    linarith only [h,le]
  have dmass : goal ≤ fraction raw+n*ratio (x i) (p i) := by
    have h : ((goal:ℚ):ℝ) ≤ ((fraction raw:ℚ):ℝ)+(n:ℝ)*((ratio (x i) (p i):ℚ):ℝ) := by
      rw [cast_fraction,rcast];convert masses using 1 <;> norm_num [goal,val,target,lim]
    exact_mod_cast h
  let k:=i::l
  have ndk : k.Nodup := List.nodup_cons.mpr ⟨il,nd⟩
  have il' : i∈k := .head _
  let rem:=6-k.length
  let pivot:=t i
  let rr:=row rem pivot (k.map t)
  have rowOk := prefix_pass F ndk il' hm (fun j hj=>lower j (fun h=>hj (.tail i h)))
  change pass (sum rate (k.map t)) m rr=true at rowOk
  have erasedSet : k.toFinset.erase i=s := by simp [k,s,il]
  have fs : others pivot (k.map t)=ts := by
    change others (teams p x i) (k.map (teams p x))=_
    rw [others_eq _ _ F.mon]
    simp [k,ts,t,List.filter_eq_self.mpr (show ∀j∈l,(j!=i)=true by
      intro j h;apply bne_iff_ne.mpr;intro e;exact il (e ▸ h))]
    congr 1
    apply List.filter_eq_self.mpr
    intro j h; apply bne_iff_ne.mpr; intro eq; exact il (eq ▸ h)
  have fEq : rr.fixed=sum (fracAfter pivot) ts := by change sum _ (others _ _)=_;rw [fs]
  obtain ⟨fp,_,cc⟩:=row_facts F ndk i rem
  change Pos rr.fixed at fp
  change rr.cap=lim (rem+((k.toFinset.erase i).image _).card) at cc
  rw [erasedSet] at cc
  have bound : rem+(s.image (fun j=>q (t i) (t j))).card ≤ 5 := by
    have v : (s.image (fun j=>q (t i) (t j))).card ≤ s.card := Finset.card_image_le
    change 6-(l.length+1)+_ ≤ 5;omega
  have capLe : val rr.cap ≤ (869:ℝ)/720 := by
    rw [cc];exact (lim_mono bound (by decide)).trans_eq (by norm_num [val,lim])
  have cp : Pos rr.cap := cc ▸ lim_pos _
  have gp := gain_pos ig hm
  have rp := raw_pos F k
  have fBelow : val rr.fixed < val rr.cap :=
    (less_iff fp cp).mp (Bool.and_eq_true_iff.mp rowOk).1
  have ineq := (less_iff (plus_pos (lim_pos 6) (times_pos gp fp)) (plus_pos rp (times_pos gp cp))).mp
      (Bool.and_eq_true_iff.mp rowOk).2
  simp only [plus_val (lim_pos 6) (times_pos gp fp),plus_val rp (times_pos gp cp),times_val] at ineq
  have rEq : val (sum rate (k.map t))=d i+val raw :=
    plus_val (rate_pos ig) (raw_pos F l)
  rw [rEq] at ineq
  have fixedle : 0 < (869:ℝ)/720-val rr.fixed := sub_pos.mpr (fBelow.trans_le capLe)
  have gx:=gain_upper ig hm
  change val (gain pivot m) ≤ 1-d i+(1:ℝ)/m at gx
  have gpos:=gain_strict ig hm
  change val target+val (gain pivot m)*val rr.fixed < d i+val raw+val (gain pivot m)*val rr.cap at ineq
  change 0 < val (gain pivot m) at gpos
  have main : val target < val raw+d i+(1-d i+(1:ℝ)/m)*((869:ℝ)/720-val rr.fixed) := by
    have one:=mul_le_mul_of_nonneg_left capLe (le_of_lt gpos)
    have two:=mul_le_mul_of_nonneg_right gx fixedle.le
    nlinarith only [ineq,one,two]
  apply possible_of ts n m (ratio (x i) (p i)) _ 6 0 grid (by simpa [ratio] using ir0) (by simpa [ratio,grid] using ir.le)
  intro a b ha hb
  have small : a < grid := by
    have hh:=ha.trans_lt ir
    unfold ratio at hh
    exact_mod_cast (div_lt_one (by norm_num [grid] : 0 < (grid:ℚ))).mp hh
  have compare := sum_compare pivot (grid,a) ts ig (show 0 < grid by decide) small ha
    (by intro z h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;exact good F j)
  have compare' : val (sum (fracAfter (grid,a)) ts) ≤ val rr.fixed := by
    rw [fEq,←cast_fraction,←cast_fraction];exact_mod_cast compare
  have capcast : ((cap:ℚ):ℝ)=(869:ℝ)/720 := by norm_num [cap]
  apply eligible_interval ts n m a b _ ha hb dmass
  · have h : (0:ℝ) < (869:ℝ)/720-val (sum (fracAfter (grid,a)) ts) := by linarith only [compare',fixedle]
    apply (Rat.cast_lt (K:=ℝ)).mp
    simpa only [Rat.cast_zero,Rat.cast_sub,capcast,cast_fraction] using h
  · have G : 0 ≤ 1-d i+(1:ℝ)/m := gx.trans' gpos.le
    have h : val target <val raw+d i+(1-d i+(1:ℝ)/m)*((869:ℝ)/720-val (sum (fracAfter (grid,a)) ts)) := by
      exact main.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left compare' _) G) _)
    have gt : ((goal:ℚ):ℝ)=val target := by norm_num [goal,val,target,lim]
    have mcast : ((ratio 1 m:ℚ):ℝ)=1/(m:ℝ) := by simp [ratio]
    apply (Rat.cast_lt (K:=ℝ)).mp
    simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_one,gt,capcast,mcast,rcast,cast_fraction] using h
end PinwheelFuture2742
end

section
set_option autoImplicit false
set_option Elab.async false
namespace PinwheelFuture2742
open SixTree2742

theorem scan_false (admit : ℕ→Bool) (child : ℕ→ℕ→Bool) (n low p x : ℕ) (bound : low ≤ p)
    (valid : ∀m,low ≤ m → m ≤ p → admit m=true) (hx : 0 < x ∧ x < p) (bad : child p x=true → False) :
    scan admit child n low=true → False := by
  induction n generalizing low with
  | zero => simp [scan,valid _ le_rfl bound]
  | succ n ih =>
    simp only [scan,valid _ le_rfl bound,Bool.not_true,Bool.false_or,Bool.and_eq_true]
    rintro ⟨counts,rest⟩
    by_cases eq : low=p
    · subst low
      have h:=List.all_eq_true.mp counts (x-1) (List.mem_range.mpr (by omega : x-1 < p-1))
      apply bad
      rwa [show x-1+1=x by omega] at h
    · exact ih (low+1) (by omega) (fun m hm hp=>valid m (by omega) hp) rest

theorem inspect_false {p x : I→ℕ} (F : Hyp p x) (r n : ℕ) (size : n+r=6) (pos : 0 < n) :
    inspect r (pref p x n)=true → False := by
  classical
  induction r generalizing n with
  | zero =>
    have en : n=6 := by omega
    subst n
    let l:=inds 6
    let t:=teams p x
    let ts:=l.map t
    have nd : l.Nodup := (inds_exact 6 (by decide)).1
    have full : l.toFinset=Finset.univ := by decide
    have tooLow : less (sum rate ts) target=false := by
      apply Bool.eq_false_iff.mpr;intro h
      have v := (less_iff (raw_pos F l) (b:=target) (lim_pos 6)).mp h
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j)),full] at v
      exact (not_lt_of_ge F.total) v
    have noFold : ts.any (fun a=>let rr:=row 0 a ts; !less rr.fixed rr.cap)=false := by
      apply Bool.eq_false_iff.mpr;intro h
      obtain ⟨a,hm,v⟩:=List.any_eq_true.mp h
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hm
      have yes:=prefix_pass F nd hi (m:=1) (by decide) (fun j _=>by have h:=F.two j;omega)
      change pass _ 1 (row 0 (t i) ts)=true at yes
      have ss:= (Bool.and_eq_true_iff.mp yes).1
      change (!less (row 0 (t i) ts).fixed (row 0 (t i) ts).cap)=true at v
      simp [ss] at v
    change (less (sum rate ts) target || ts.any (fun a=>let rr:=row 0 a ts; !less rr.fixed rr.cap))=true → False
    simp [tooLow,noFold]
  | succ r ih =>
    let l:=inds n
    let t:=teams p x
    let ts:=l.map t
    let low:=top ts+1
    let i:=ix n
    have nn : n < 6 := by omega
    have nd : l.Nodup := (inds_exact n nn.le).1
    have llen : l.length=n := inds_len n
    have card : l.toFinset.card=n := (List.toFinset_card_of_nodup nd).trans llen
    have ne : l.toFinset≠Finset.univ := by intro eq;rw [eq] at card;simp at card;omega
    have rawlt : less (sum rate ts) (lim ts.length)=true := by
      apply (less_iff (raw_pos F l) (lim_pos _)).mpr
      have h:=F.proper l.toFinset (Finset.card_pos.mp (card ▸ pos)) ne
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j))]
      have tl : ts.length=n := by simp [ts,llen]
      rw [tl,lim_val _ nn.le,←card];exact h
    have ll : low ≤ p i := top_lt p x F.mon pos nn
    have valid (m : ℕ) (lo : low ≤ m) (hi : m ≤ p i) : admissible (r+1) ts m=true := by
      have mp : 0 < m := (Nat.zero_lt_succ _).trans_le lo
      have lower (j : I) (hj : j∉l) : m ≤ p j := by
        have kk:=(inds_exact n nn.le).2 j
        have le : i ≤ j := by change (ix n).val ≤ j.val;rw [ix_value nn];by_contra! h;exact hj (kk.mpr h)
        exact hi.trans (F.mon.monotone le)
      have eq : 6-l.length=r+1 := by omega
      rw [←eq]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply List.all_eq_true.mpr
        intro a hit
        obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hit
        exact prefix_pass F nd hj mp lower
      · exact future_necessary F l nd (by omega) m mp lower
    intro yes
    change (!less (sum rate ts) (lim ts.length) || scan (admissible (r+1) ts)
      (fun a b=>inspect r ((a,b)::ts)) (45-low) low)=true at yes
    simp only [rawlt,Bool.not_true,Bool.false_or] at yes
    exact scan_false _ _ _ low (p i) (x i) ll valid (F.pos i) (ih (n+1) (by omega) (by omega)) yes

theorem excluded {p x : I→ℕ} (F : Hyp p x) (yes : start (p 0)=true) : False := by
  have hx:=F.pos 0
  have jlt : x 0-1 < p 0-1 := by omega
  have hc:=List.all_eq_true.mp yes _ (List.mem_range.mpr jlt)
  rw [show x 0-1+1=x 0 by omega] at hc
  exact inspect_false F 5 1 (by decide) (by decide) hc
end PinwheelFuture2742
end

theorem pinwheel_six_team_unknown_pivot_prefix_excludes_failure {p x : Fin 6 → ℕ} (F : SixTree2742.Hyp p x) (yes : pinwheel_six_team_unknown_pivot_prefix_check (p 0)=true) : False := by
  exact PinwheelFuture2742.excluded F yes
