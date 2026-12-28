import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.GameTheoryEconomics.CondorcetClockOrderedAtoms

/-!
# op_3013_late_marker_reduction

Topic: automata   Node: 523f85ff9af1

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Late markers in the inexact branch of op_3013_missing_marker_cover. See alternating.md in the campaign.

Write M=n−d−1, m=floor(log₂ M), x=d−r and j=m−floor(log₂ x). For Ready words with 0<D, terminal label in [r,d], 4x<M and outside Share.covered, at most 893000 n admissible factors force a terminal label strictly above r and 2³²≤j≤8 floor(log₂ m). There is a scale v≥128 with 8v<j and excess in [4C,16C) for C=2^(m−2v). The radius Y=2^(m−8v) exceeds x. No label in [d−Y,d] occurs on upper positions 0 through e+2^(m−v) or on the last letter.
-/

namespace GateWidth.Tower
open GateWidth.Packed
open scoped Classical
variable {α : Type}
set_option maxHeartbeats 2200000

/-- Use the dense rank schedules with constant return d. Since we are testing
the last letter, there is no final walk below d. -/
lemma exitLast (f : ℕ → α → ℕ) (t : α → ℕ) (n d M : ℕ) (mask : ℕ → α → Prop)
    (s : ℕ) (mn : d+1+M=n) (w : List α) (e r D : ℕ)
    (ready : Ready f t w n d e r D) (hw : n+e < w.length)
    (pass : ¬mask (M+s) w[n+e]) (timed : run mask w d s (M+e) = M) :
    w ∉ slideLang f (fun _ => d) n d mask s := by
  let g := slideStep f (fun _ => d) n d mask s
  have hd := ready.hd
  have len := ready.len
  have hr := ready.hr
  have eqn := ready.eqn
  have pre : (w.take (d+1)).foldl g 0 = d+1 := by
    apply segment w g (fun i => i) 0 (d+1) rfl (by omega) (by omega)
    intro i _ hi hi'
    unfold g slideStep
    by_cases lo : i < d
    · rw [if_pos lo,ready.pre i hi' lo]
      omega
    · split_ifs <;> omega
  have upper (i : ℕ) (hi : i ≤ M+e) :
      (w.take (d+1+i)).foldl g 0 = d+1+run mask w d s i := by
    induction i with
    | zero => simpa [run] using pre
    | succ i ih =>
      have hh : d+1+i < w.length := by omega
      have bnd := (run_mono mask w d s hi).trans timed.le
      rw [Nat.add_succ (d+1) i,List.take_succ_eq_append_getElem hh,List.foldl_append,ih (by omega)]
      simp only [List.foldl_cons,List.foldl_nil,g,slideStep]
      rw [run_step mask w d s i hh] at bnd ⊢
      rw [if_neg (by omega : ¬d+1+run mask w d s i < d), Nat.add_sub_cancel_left]
      by_cases hit : mask (run mask w d s i+s) w[d+1+i]
      · rw [if_pos ⟨by omega,hit⟩,if_pos hit]
      · rw [if_neg hit] at bnd
        rw [if_neg (fun h : d < d+1+run mask w d s i ∧ mask (run mask w d s i+s) w[d+1+i] => hit h.2),if_pos (by omega),if_neg hit]
        omega
  have atN : (w.take (n+e)).foldl g 0 = n := by
    have u := upper (M+e) le_rfl
    rw [timed,mn,show d+1+(M+e)=n+e by omega] at u
    exact u
  have reset : (w.take (n+e+1)).foldl g 0 = d := by
    rw [List.take_succ_eq_append_getElem hw,List.foldl_append,atN]
    simp only [List.foldl_cons,List.foldl_nil,g,slideStep]
    rw [if_neg (by omega : ¬n<d),show n-(d+1)=M by omega,
      if_neg (fun h : d < n ∧ mask (M+s) w[n+e] => pass h.2),if_neg (lt_irrefl n),min_self]
  rw [←len,List.take_length] at reset
  exact fun h => h reset

lemma lastSlides (f : ℕ → α → ℕ) (t : α → ℕ) (n d M L : ℕ) (mask : ℕ → α → Prop)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n) :
    Forces f n d (L+1) (fun w => ∀ e r D, Ready f t w n d e r D →
      ∀ hw : n+e < w.length, ∀ a b, a ≤ b → b ≤ L →
        (∀ s, a ≤ s → s ≤ b → ¬mask (M+s) w[n+e]) →
        M < run mask w d a (M+e) → run mask w d b (M+e) ≤ M → False) := by
  let K := slideLang f (fun _ => d) n d mask
  refine ⟨(Finset.range (L+1)).image K,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro k hk
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
    exact slide_safe f (fun _ => d) n d mask s hd hf
  intro w accept e r D ready hw a b ab bl pass first last
  have go (s : ℕ) (lo : a ≤ s) (hi : s ≤ b) : M < run mask w d s (M+e) := by
    induction s,lo using Nat.le_induction with
    | base => exact first
    | succ s lo ih =>
      have prev := ih (by omega)
      have step := run_adjacent mask w d s (M+e) (by omega)
      by_contra! small
      apply exitLast f t n d M mask (s+1) mn w e r D ready hw
        (pass _ (by omega) hi) (by omega)
      exact accept _ (Finset.mem_image_of_mem K (Finset.mem_range.mpr (by omega)))
  exact (go b ab le_rfl).not_ge last

def lastPlanted (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m v h : ℕ) (w : List α) :=
  ∀ (e r D k : ℕ), Ready f t w n d e r D → ∀ hw : n+e < w.length, mark t d (Y m k) w[n+e] →
    group v h k → k ≤ m → W m k < B m k → B m k ≤ M →
    256*(M+e)*W m k < e*e → (k+1)*e ≤ B m k → d-r ≤ Y m k →
    noLate f t n d d (d-Y m k) (B m k) w → Share.early t w d e (Y m k)

lemma lastPlant (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m v h : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n) (lo : 2^m ≤ M) :
    Forces f n d (2*M+1) (lastPlanted f t n d M m v h) := by
  have pay := lastSlides f t n d M (2*M) (Packed.block t d M m v h) hd hf mn
  refine pay.mono le_rfl ?_
  intro w tests e r D k ready hw term g km bw bm big bk xk nl
  by_contra no
  have rd := ready.hr
  have eqn := ready.eqn
  have len := ready.len
  let rank (i : ℕ) := if hi : d+1+i < w.length then index t d m v h w[d+1+i] else m+1
  have eval (i : ℕ) (hi : d+1+i < w.length) :
      rank i = index t d m v h w[d+1+i] := dif_pos hi
  have many (i : ℕ) (hi : i < B m k) : rank i ≤ k := by
    have h : d+1+i < w.length := by omega
    rw [eval i h]
    apply front g
    rintro ⟨left,right⟩
    obtain ⟨p,hp,dp,pt,le,late,_⟩ := nl e r D (d+1+i) ready rd h (by omega)
      left (by omega) (by omega) (by omega)
    exact no ⟨p,hp,dp,late,pt,by omega⟩
  have dd := bk
  obtain ⟨b,mb,bb,slowb⟩ := slow w (by omega) km lo dd bm rank eval many
  let a (i : ℕ) := if rank i ≤ k then 1 else 0
  have enough : e ≤ ∑ i ∈ Finset.range (M+e), a i := by
    have db : e ≤ B m k := by rw [Nat.succ_mul] at dd; omega
    calc
      _ = ∑ _i ∈ Finset.range e, 1 := by simp
      _ = ∑ i ∈ Finset.range e, a i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (if_pos (many i ((Finset.mem_range.mp hi).trans_le db))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  obtain ⟨s,ws,sm,fasts⟩ := fast (t:=t) (d:=d) w g (by omega) bw bm big a
    (by intro i; unfold a; split <;> omega) (by intro i hi; simp [a,eval i hi]) enough
  refine tests e r D ready hw s b (by omega) bb ?_ fasts slowb
  intro u su _ test
  have idx : k < index t d m v h w[n+e] := rear km term
  have := (hit_range g test).2.2 idx
  omega

/-- Push early hits of the current radius one step to the right in the list
of exponents. Unlike Packed.layer this also works on the inexact branch. -/
def refineStep (f : ℕ → α → ℕ) (t : α → ℕ) (n d m k : ℕ) (w : List α) :=
  64 ≤ k → noLate f t n d d (d-Y m k) (B m k) w ∧
    transfer f t n d (Y m k) (Y m (k+1)) (C m k) w

lemma refinements (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (lo : 2^m ≤ M) (up : M < 2^(m+1)) :
    Forces f n d (48000*M) (fun w => ∀ k, k < m+1 → refineStep f t n d m k w) := by
  have step (k : ℕ) (hk : k < m+1) : Forces f n d (750*Packed.fee m k) (refineStep f t n d m k) := by
    by_cases large : 64 ≤ k
    swap
    · exact Forces.pure fun _ h => False.elim (large h)
    have late := noLate_force f t n d d (d-Y m k) (B m k) hd le_rfl hf
    have room : 9*Y m k ≤ M := by
      refine (Nat.mul_le_mul_right _ (by decide : 9 ≤ (2:ℕ)^4)).trans (le_trans ?_ lo)
      unfold Y
      rw [←pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have shift := bridge (t:=t) hd hf M (Y m k) (Y m (k+1)) (C m k)
      mn (Nat.two_pow_pos _) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      (by unfold Y C; rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) room
    refine (late.joint shift).mono ?_ (fun _ ok _ => ok)
    obtain ⟨c,b,y,q⟩ := cheap up (show k ≤ m by omega)
    have pos : 0 < Packed.fee m k := Nat.two_pow_pos _
    rw [Nat.succ_mul (M / C m k)]
    omega
  refine (Forces.budget (m+1) (fun k => 750*Packed.fee m k) (refineStep f t n d m) step).mono
    ?_ (fun _ h => h)
  rw [←Finset.mul_sum]
  have := Packed.sum_fee m
  omega

def lastPool (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ) (w : List α) :=
  (∀ k, k < m+1 → refineStep f t n d m k w) ∧
    (∀ v, v < 32 → ∀ h, h < 3 → lastPlanted f t n d M m v h w)

lemma lastTests (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (lo : 2^m ≤ M) (up : M < 2^(m+1)) :
    Forces f n d (49000*n) (lastPool f t n d M m) := by
  have steps := refinements f t n d M m hd hf mn lo up
  have c (v : ℕ) (_ : v < 32) := Forces.ranged 3 (2*M+1)
    (lastPlanted f t n d M m v) (fun h _ => lastPlant f t n d M m v h hd hf mn lo)
  exact (steps.joint (Forces.ranged _ _ _ c)).mono (by omega) (fun _ h => h)

end GateWidth.Tower

namespace GateWidth.Tower
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2200000

def adjacent (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (w : List α) :=
  16 ≤ v → 8*v < m →
    transfer f t n d (base m v) (base m (v+1)) (cap m v) w ∧
    noLate f t n d d (d-base m v) (2^(m-v)) w

lemma chain (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (M m : ℕ)
    (mn : d+1+M=n) (lo : 2^m ≤ M) (up : M < 2^(m+1)) :
    Forces f n d (32000*M) (fun w => ∀ v < m+1, adjacent f t n d m v w) := by
  have each (v : ℕ) (_ : v < m+1) :
      Forces f n d (500*Packed.fee m v) (adjacent f t n d m v) := by
    by_cases ok : 16 ≤ v ∧ 8*v < m
    swap
    · exact Forces.pure fun _ a b => False.elim (ok ⟨a,b⟩)
    obtain ⟨cy,room,_,fee⟩ := prices lo up ok.1 ok.2
    have zy : base m (v+1) ≤ base m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have step := bridge (t:=t) hd hf M (base m v) (base m (v+1)) (cap m v)
      mn (Nat.two_pow_pos _) zy cy room
    have wait := noLate_force f t n d d (d-base m v) (2^(m-v)) hd le_rfl hf
    refine (step.joint wait).mono ?_ (fun _ pair _ _ => pair)
    have a : cap m v ≤ Packed.fee m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have b : 2^(m-v) ≤ Packed.fee m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have := Nat.two_pow_pos (m-v)
    rw [Nat.succ_mul (M / cap m v)]
    omega
  refine (Forces.budget (m+1) (fun v => 500*Packed.fee m v)
    (adjacent f t n d m) each).mono ?_ (fun _ h => h)
  rw [← Finset.mul_sum]
  have := Packed.sum_fee m
  omega

open GateWidth.Packed
open scoped Classical

lemma endMiss {M m e r D v : ℕ} {w : List α}
    (mn : d+1+M=n) (lo : 2^m ≤ M) (up : M < 2^(m+1))
    (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (rd : r < d) (tests : lastPool f t n d M m w) (large : 128 ≤ v) (vm : 8*v < m)
    (xv : d-r < base m v) (ve : 4*cap m v ≤ e) (ev : e < 16*cap m v)
    (no : ¬Share.early t w d e (base m v)) :
    ∀ hu : n+e < w.length, ¬mark t d (base m v) w[n+e] := by
  intro hu hit
  let a := m-Nat.log 2 e
  have ae : a=m-Nat.log 2 e := rfl
  have ep : 0 < e := by have : 0 < cap m v := Nat.two_pow_pos _; omega
  have lower : m-2*v ≤ Nat.log 2 e :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two ep.ne').mpr (show cap m v ≤ e by omega)
  have upper : Nat.log 2 e < m-2*v+4 := by
    by_contra! bad
    have := (Nat.pow_le_pow_right Nat.zero_lt_two bad).trans (Nat.pow_log_le_self 2 ep.ne')
    rw [pow_add] at this
    unfold cap at ev
    norm_num at this
    omega
  have big : 128 ≤ a := by omega
  obtain ⟨u,hu',h,hh,k,g,ek,ke⟩ := choose_group a big
  have km : k ≤ m := by omega
  have y : base m v ≤ Y m k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have endHit : mark t d (Y m k) w[n+e] := ⟨by have := hit.1; omega,hit.2⟩
  obtain ⟨bk,bm,bw,fee⟩ := costs lo up ae ep big ek ke (Nat.zero_le _) (by omega : e=e+0) km
  have first := tests.2 u hu' h hh e r D k ready hu endHit g km bw bm fee bk
    (by omega) (tests.1 k (by omega) (by omega)).1
  have kc : 4*C m k ≤ e := by
    refine le_trans ?_ (Nat.pow_log_le_self 2 ep.ne')
    unfold C
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have go (i : ℕ) (ki : k ≤ i) (iv : i ≤ 8*v) : Share.early t w d e (Y m i) := by
    induction i,ki using Nat.le_induction with
    | base => exact first
    | succ i ki ih =>
      have ys : base m v ≤ Y m (i+1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have ci : C m i ≤ C m k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      exact (tests.1 i (by omega) (by omega)).2 e r D ready rd (by omega)
        (by omega) hw rt td (ih (by omega))
  exact no (go (8*v) (by omega) le_rfl)

def late (t : α → ℕ) (w : List α) (n d e r : ℕ) :=
  let m := Nat.log 2 (n-(d+1))
  let j := m-Nat.log 2 (d-r)
  2^32 ≤ j ∧ j ≤ 8*Nat.log 2 m ∧
    ∃ v, 128 ≤ v ∧ 8*v < j ∧ d-r < base m v ∧ 4*cap m v ≤ e ∧ e < 16*cap m v ∧
      (∀ hu : n+e < w.length, ¬mark t d (base m v) w[n+e]) ∧
      ∀ Q, ∀ hQ : Q < w.length, d < Q → Q ≤ d+1+e+2^(m-v) → ¬mark t d (base m v) w[Q]

end GateWidth.Tower

set_option maxHeartbeats 2200000

open GateWidth GateWidth.Tower in
theorem op_3013_late_marker_reduction {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d (893000*n) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 0 < D →
      ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
      4*(d-r) < n-(d+1) → ¬Share.covered t n d w e r →
      r < t w[n+D] ∧ late t w n d e r) := by
  classical
  let M := n-(d+1)
  let m := Nat.log 2 M
  let k := Nat.log 2 m
  have mn : d+1+M=n := by unfold M; omega
  by_cases empty : M=0
  · exact Forces.pure fun _ _ _ _ _ _ _ _ _ small => False.elim (by change 4*_ < M at small; omega)
  have lo : 2^m ≤ M := Nat.pow_log_le_self _ empty
  have up : M < 2^(m+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have pool := Tower.chain (t:=t) hd hf M m mn lo up
  have full (v : ℕ) := noLate_force f t n d d (d-base m v) M hd le_rfl hf
  have reduce := op_3013_tower_marker_reduction f t n d hd hf
  have low := Forces.ranged 128 (M+1) (fun i => noLate f t n d d (d-base m i) M) (fun i _ => full i)
  have ends := lastTests f t n d M m hd hf mn lo up
  refine (((reduce.joint pool).joint (low.joint (full k))).joint ends).mono (by omega) ?_
  rintro w ⟨⟨⟨test,steps⟩,first,last⟩,fin⟩ e r D ready pos hw rt td small uncovered
  obtain ⟨lt,gap,hard⟩ := test e r D ready pos hw rt td small uncovered
  let j := m-Nat.log 2 (d-r)
  let u := Nat.log 2 j
  change 2^32 ≤ j at gap
  have jm : j ≤ m := Nat.sub_le _ _
  have uk : u ≤ k := Nat.log_mono_right jm
  have lu : 32 ≤ u := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr gap
  have grow (i : ℕ) (hi : 32 ≤ i) : 8*i < 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have uj : 8*u < j := (grow u lu).trans_le (Nat.pow_log_le_self 2 (show j ≠ 0 by omega))
  have ju : j ≤ 8*2^u := by
    have h : j < 2^(u+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    rw [pow_succ] at h
    omega
  have size (v : ℕ) (vj : 8*v < j) : d-r < base m v :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self Nat.one_lt_two (d-r))
      (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold j at vj; omega))
  have eq := ready.eqn
  have rd := ready.hr
  have len := ready.len
  have hit (v : ℕ) (vj : 8*v < j) (wait : noLate f t n d d (d-base m v) M w) :
      Share.early t w d e (base m v) := by
    have := size v vj
    obtain ⟨p,hp,dp,pt,pl,pe,_⟩ := wait e r D (n+D) ready rd hw
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨p,hp,dp,pe,pt,by omega⟩
  refine ⟨lt,gap,?_,?_⟩
  · change j ≤ 8*k
    by_contra! bad
    have : 2^u ≤ 2^k := Nat.pow_le_pow_right Nat.zero_lt_two uk
    exact (hard k (by omega) bad (by change j ≤ 8*2^k; omega)).2 (hit k bad last)
  obtain ⟨big,miss⟩ := hard u (by omega) uj ju
  have ex : ∃ v, 16 ≤ v ∧ 4*cap m v ≤ e := ⟨u,by omega,big⟩
  let v := Nat.find ex
  have vu : v ≤ u := Nat.find_min' ex ⟨by omega,big⟩
  obtain ⟨lv,ve⟩ : 16 ≤ v ∧ 4*cap m v ≤ e := Nat.find_spec ex
  have no : ¬Share.early t w d e (base m v) := by
    intro early
    have go (i : ℕ) (vi : v ≤ i) (iu : i ≤ u) : Share.early t w d e (base m i) := by
      induction i,vi using Nat.le_induction with
      | base => exact early
      | succ i vi ih =>
        have ci : cap m i ≤ cap m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        exact (steps i (by omega) (by omega) (by omega)).1 e r D ready (by omega)
          (size (i+1) (by omega)).le (by omega) hw rt td (ih (by omega))
    exact miss (go u vu le_rfl)
  have high : 128 ≤ v := by
    by_contra! bad
    exact no (hit v (by omega) (first v (by omega)))
  have upper : e < 16*cap m v := by
    have prev : cap m (v-1) = 4*cap m v := by
      unfold cap
      rw [show m-2*(v-1)=2+(m-2*v) by omega,pow_add]
      rfl
    by_contra! bad
    exact Nat.find_min ex (show v-1 < v by omega) ⟨by omega,by omega⟩
  have lastMiss := endMiss mn lo up ready hw rt td (by omega) fin high (show 8*v < m by omega) (size v (by omega)) ve upper no
  refine ⟨v,high,by change 8*v < j; omega,size v (by omega),ve,upper,lastMiss,?_⟩
  intro Q hQ dq qe h
  change Q ≤ d+1+e+2^(m-v) at qe
  obtain ⟨qt,tq⟩ := h
  obtain ⟨p,hp,dp,pt,pl,pe,_⟩ := (steps v (by omega) lv (by omega)).2 e r D Q ready rd hQ
    dq qt (by omega) (by omega) (by omega)
  exact no ⟨p,hp,dp,pe,pt,by omega⟩
