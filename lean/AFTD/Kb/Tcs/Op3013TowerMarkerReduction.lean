import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013AncestorScales
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_tower_marker_reduction

Topic: automata   Node: bcc28ecafff7

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Reduction of the inexact case of op_3013_missing_marker_cover. Uses the exact-terminal cover, the consecutive comparison rule, and the anchored comparison from experiment 85013. Experiment 85108 checks the window tiling and a variant of the exponential grouping.

For M=n−d−1 and m=floor(log₂ M), at most 810000 n admissible factors force the following on Ready words with D>0, terminal label in [r,d], 4(d−r)<M and outside Share.covered. The terminal label exceeds r. For j=m−floor(log₂(d−r)) we have j≥2^32. For every v≥16 with 8v<j≤8·2^v we have e≥4·2^(m−2v) and there is no early marker at radius 2^(m−8v).
-/

namespace GateWidth.Tower
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2000000

def mark (t : α → ℕ) (d Y : ℕ) (z : α) := d-Y ≤ t z ∧ t z ≤ d

def raised (t : α → ℕ) (d Z : ℕ) (z : α) :=
  if d-Z ≤ t z ∧ t z ≤ d then d else t z

lemma raise_ready {w : List α} {Z e r D : ℕ} (ready : Ready f t w n d e r D)
    (small : Z < e) (miss : ¬Share.early t w d e Z) :
    Ready f (raised t d Z) w n d e d e := by
  have hd := ready.hd
  refine ⟨hd,ready.hf,?_,ready.len,le_rfl,by omega,ready.pre,?_,?_⟩
  · intro a i lo hi
    apply ready.ht a i _ hi
    unfold raised at lo
    split at lo <;> omega
  · intro i hi
    obtain ⟨top,le⟩ := ready.letters i hi
    unfold raised
    split
    next h =>
      refine ⟨by omega,?_⟩
      by_cases late : d < i
      · right
        by_contra! bad
        exact miss ⟨i,hi,late,by omega,h⟩
      omega
    exact ⟨top,le⟩
  intro i hi stop
  have := ready.len
  omega

def transfer (f : ℕ → α → ℕ) (t : α → ℕ) (n d Y Z C : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → r < d → d-r ≤ Z → 4*C ≤ e →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    Share.early t w d e Y → Share.early t w d e Z

lemma bridge (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M Y Z C : ℕ) (mn : d+1+M=n) (yp : 0 < Y)
    (zy : Z ≤ Y) (cy : 2*Y ≤ C) (room : 9*Y ≤ M) :
    Forces f n d (64*Y+100*(C+(M/C+1)*Y)) (transfer f t n d Y Z C) := by
  have fix := op_3013_anchored_tail_agreement f t (mark t d Y) (mark t d Z)
    n d Y yp (by omega)
  have move := Packed.descend f (raised t d Z) n d M Y Z C hd hf mn yp zy cy
  refine (fix.joint move).mono le_rfl ?_
  rintro w ⟨same,down⟩ e r D ready rd xz big hw rt td early
  have len := ready.len
  have eq := ready.eqn
  have hu : n+e < w.length := by omega
  have atU : mark t d Z w[n+e] := by
    obtain ⟨q,hq,dq,qe,qt,tq⟩ := early
    obtain ⟨p,hp,dp,pq,pt,pl,prior⟩ := first_low w t n d e (d-Y) q ready.letters
      hq dq ⟨qt,by omega⟩
    have hit : Anchor.First w (mark t d Y) (d+1) p :=
      ⟨by omega,hp,⟨pt,by omega⟩,fun i hi di ip h => prior i hi di ip ⟨h.1,by have := h.2; omega⟩⟩
    exact (same e r D p ready rd (by omega) hit (by omega) (by omega) hu
      (n+D) hw (by omega)).mp ⟨by omega,td⟩
  by_contra miss
  have art := raise_ready ready (by omega : Z < e) miss
  have top : raised t d Z w[n+e]=d := if_pos atU
  have left : Share.early (raised t d Z) w d e Y := by
    obtain ⟨q,hq,dq,qe,qt,tq⟩ := early
    refine ⟨q,hq,dq,qe,?_⟩
    unfold raised
    split <;> omega
  obtain ⟨q,hq,dq,qe,qt,tq⟩ := down e d e art hu top (by omega) big left
  apply miss
  refine ⟨q,hq,dq,qe,?_⟩
  unfold raised at qt tq
  split at qt <;> rename_i h <;> simp only [h,if_false] at tq <;> omega

/-- Nine overlapping windows suffice for one suffix band at fixed excess. -/
def fixed (f : ℕ → α → ℕ) (t : α → ℕ) (n d X e : ℕ) (w : List α) :=
  ∀ r D, Ready f t w n d e r D → 0 < D → X ≤ d-r → d-r < 2*X →
    4*(d-r) < n-(d+1) → 2*e ≤ n-(d+1) → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → t w[n+D] = r

lemma windows (rule : Color.ColorRule f t n d) (X e : ℕ) (large : 128 ≤ X) :
    Forces f n d 162 (fixed f t n d X e) := by
  let H := X/8+1
  let S := 2*H+1
  let L (j : ℕ) := n-2*X+j*(H-1)
  let Q (j : ℕ) (w : List α) :=
    d+1 ≤ L j → L j+H ≤ n-S+1 → H+1 ≤ e →
      d+1+e ≤ L j+H → S+1 ≤ d → Color.Equal f t n d (L j) H S e w
  have hh : H=X/8+1 := rfl
  have ss : S=2*H+1 := rfl
  have test (j : ℕ) (_ : j < 9) : Forces f n d 18 (Q j) := by
    by_cases legal : d+1 ≤ L j ∧ L j+H ≤ n-S+1 ∧ H+1 ≤ e ∧ d+1+e ≤ L j+H ∧ S+1 ≤ d
    · obtain ⟨dl,ls,he,de,sd⟩ := legal
      exact (rule (L j) H S e (fun _ => false) (by omega) le_rfl dl ls he de sd).mono
        le_rfl fun _ h _ _ _ _ _ => h.2
    exact Forces.pure fun _ a b c k m => False.elim (legal ⟨a,b,c,k,m⟩)
  refine (Forces.ranged _ _ _ test).mono (by decide) ?_
  intro w check r D ready pos lo up small tiny hw rt td
  have size := ready.eqn
  let z := 2*X-(d-r)
  let j := z/(H-1)
  have low : j*(H-1) ≤ z := Nat.div_mul_le_self _ _
  have high : z < (j+1)*(H-1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ z (by omega)
  have je : j < 9 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (H-1) bad
    unfold z at low
    omega
  have lj : L j=n-2*X+j*(H-1) := rfl
  rw [Nat.succ_mul] at high
  have zz : z=2*X-(d-r) := rfl
  exact check j je (by omega) (by omega) (by omega) (by omega) (by omega)
    r D ready (by omega) (by omega) (by omega) hw rt td

end GateWidth.Tower

namespace GateWidth.Tower
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2200000

def cap (m v : ℕ) := 2^(m-2*v)
def base (m v : ℕ) := 2^(m-8*v)

lemma prices {M m v : ℕ} (lo : 2^m ≤ M) (up : M < 2^(m+1))
    (lv : 16 ≤ v) (sm : 8*v < m) :
    2*base m v ≤ cap m v ∧ 9*base m v ≤ M ∧ 8*cap m v ≤ M ∧
      (M/cap m v)*base m v ≤ cap m v := by
  unfold cap base
  refine ⟨?_,?_,?_,?_⟩
  · rw [←pow_succ']
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  · refine le_trans (Nat.mul_le_mul_right _ (by decide : 9 ≤ 2^4)) (le_trans ?_ lo)
    rw [← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  · refine le_trans ?_ lo
    rw [show (8:ℕ)=2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have b : M/2^(m-2*v) < 2^(2*v+1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rwa [← pow_add,show 2*v+1+(m-2*v)=m+1 by omega]
  refine le_trans (Nat.mul_le_mul_right _ b.le) ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

def band (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v j : ℕ) (w : List α) :=
  8*v < j → j ≤ m → 7 ≤ m-j →
    (∀ e < 4*cap m v, fixed f t n d (2^(m-j)) e w) ∧
    transfer f t n d (base m v) (2^(m-j+1)) (cap m v) w

lemma slice (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (M m v j : ℕ)
    (mn : d+1+M=n) (lo : 2^m ≤ M) (up : M < 2^(m+1)) (lv : 16 ≤ v) :
    Forces f n d (1200*cap m v) (band f t n d m v j) := by
  by_cases good : 8*v < j ∧ j ≤ m ∧ 7 ≤ m-j
  swap
  · exact Forces.pure fun _ a b c => False.elim (good ⟨a,b,c⟩)
  obtain ⟨vj,jm,lc⟩ := good
  have big : 128 ≤ 2^(m-j) := by
    change 2^7 ≤ _
    exact Nat.pow_le_pow_right Nat.zero_lt_two lc
  have small := Forces.ranged (4*cap m v) 162 (fixed f t n d (2^(m-j)))
    (fun e _ => windows (op_3013_consecutive_window_rule f t n d hd hf) _ e big)
  obtain ⟨cy,room,_,fee⟩ := prices lo up lv (by omega)
  have zy : 2^(m-j+1) ≤ base m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have lift := bridge (t:=t) hd hf M (base m v) (2^(m-j+1)) (cap m v)
    mn (Nat.two_pow_pos _) zy cy room
  refine (small.joint lift).mono ?_ (fun _ h _ _ _ => h)
  rw [Nat.succ_mul (M / cap m v)]
  omega

def block (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (w : List α) :=
  16 ≤ v → ∀ j < 8*2^v+1, band f t n d m v j w

lemma blocks (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (M m : ℕ)
    (mn : d+1+M=n) (lo : 2^m ≤ M) (up : M < 2^(m+1)) :
    Forces f n d (768000*M) (fun w => ∀ v < m+1, block f t n d m v w) := by
  have step (v : ℕ) (_ : v < m+1) :
      Forces f n d (12000*Packed.fee m v) (block f t n d m v) := by
    by_cases good : 16 ≤ v ∧ 8*v < m
    swap
    · exact Forces.pure fun _ hv _ _ h l _ => False.elim (good ⟨hv,by omega⟩)
    obtain ⟨lv,sm⟩ := good
    have each := Forces.ranged (8*2^v+1) (1200*cap m v) (band f t n d m v)
      (fun j _ => slice hd hf M m v j mn lo up lv)
    refine each.mono ?_ (fun _ tests _ => tests)
    have pos := Nat.two_pow_pos v
    have pay : 2^v*cap m v ≤ Packed.fee m v := by
      unfold cap Packed.fee
      rw [←pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    calc
      _ ≤ 10*2^v*(1200*cap m v) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 12000*(2^v*cap m v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ pay
  refine (Forces.budget (m+1) (fun v => 12000*Packed.fee m v)
    (block f t n d m) step).mono ?_ (fun _ h => h)
  rw [← Finset.mul_sum]
  have := Packed.sum_fee m
  omega

/-- The exceptional words have no hit for any eligible coarse radius.
All the arithmetic and comparisons for all choices of v are paid together. -/
def hard (t : α → ℕ) (w : List α) (n d e r : ℕ) :=
  let m := Nat.log 2 (n-(d+1))
  let j := m-Nat.log 2 (d-r)
  2^32 ≤ j ∧ ∀ v, 16 ≤ v → 8*v < j → j ≤ 8*2^v →
    4*cap m v ≤ e ∧ ¬Share.early t w d e (base m v)

end GateWidth.Tower

open GateWidth GateWidth.Tower in
theorem op_3013_tower_marker_reduction {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (810000*n) (fun w =>
      ∀ e r D, GateWidth.Ready f t w n d e r D → 0 < D →
      ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
      4*(d-r) < n-(d+1) → ¬GateWidth.Share.covered t n d w e r →
      r < t w[n+D] ∧ GateWidth.Tower.hard t w n d e r) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  have mn : d+1+M=n := by unfold M; omega
  by_cases empty : M=0
  · exact Forces.pure fun _ _ _ _ _ _ _ _ _ small => False.elim (by change 4*_ < M at small; omega)
  have lo : 2^m ≤ M := Nat.pow_log_le_self _ empty
  have up : M < 2^(m+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have exactness := op_3013_exact_missing_marker_cover f t n d hd hf
  have all := blocks (t:=t) hd hf M m mn lo up
  refine (exactness.joint all).mono (by omega) ?_
  rintro w ⟨exactly,tests⟩ e r D ready pos hw rt td small uncovered
  have ne : t w[n+D] ≠ r :=
    fun eq => uncovered (exactly e r D ready pos hw eq small)
  let b := Nat.log 2 (d-r)
  let j := m-b
  change 4*(d-r) < M at small
  have lb : 2^32 ≤ b := by
    by_contra! h
    exact uncovered ⟨small,Or.inr (Or.inl h)⟩
  have gap : 2^32 ≤ j := by
    by_contra! h
    exact uncovered ⟨small,Or.inr (Or.inr (Or.inl h))⟩
  refine ⟨by omega,gap,?_⟩
  intro v lv vj jv
  change 8*v < j at vj
  change j ≤ 8*2^v at jv
  have bj : b=m-j := by unfold j; omega
  obtain ⟨window,transfer⟩ := tests v (by unfold j at vj; omega) lv j (by omega) vj
    (by unfold j; omega) (by omega)
  rw [←bj] at window transfer
  have xl : 2^b ≤ d-r := Nat.pow_log_le_self _ (by omega)
  have xu : d-r < 2^(b+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have large : 4*cap m v ≤ e := by
    by_contra! sm
    have bound := (prices lo up lv (by unfold j at vj; omega)).2.2.1
    apply ne
    rw [pow_succ'] at xu
    exact window e sm r D ready pos xl xu small (by change 2*e ≤ M; omega) hw rt td
  refine ⟨large,?_⟩
  intro early
  obtain ⟨p,hp,dp,pe,pt,tp⟩ := transfer e r D ready (by omega) xu.le large hw rt td early
  have cut := (Share.geometry j (by omega)).2.2
  have radius : 2^(b+1) ≤ Share.radius m b := by
    unfold Share.radius
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    unfold j at cut gap
    omega
  exact uncovered ⟨small,Or.inr (Or.inr (Or.inr (Or.inr ⟨p,hp,dp,pe,by
    change d-Share.radius m b ≤ t w[p]
    omega,tp⟩)))⟩
