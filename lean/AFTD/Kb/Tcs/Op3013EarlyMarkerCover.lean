import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LinearCubicStart
import AFTD.Kb.Tcs.Op3013SharedSmallTailCover
import AFTD.Kb.Tcs.Op3013DepthSum
import AFTD.Kb.Tcs.Op3013ClassDigits
import AFTD.Kb.Tcs.Op3013TranslatedBandStart
import AFTD.Kb.Tcs.Op3013AncestorScales
import AFTD.Kb.Tcs.Op3013BandDescent
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_early_marker_cover

Topic: automata   Node: 22f0f417d2cc

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Sharing the initial tests for dyadic suffix bands in the double-logarithmic upper bound, as in sharing.md.

For M=n−d−1, x=d−r, b=floor(log₂ x), m=floor(log₂ M) the short prepared words with 4x<M have a linear cover of size at most 10³² n whenever r=0, b or m−b is below 2³², the two cubic inequalities hold, or a label in [d−Y,d] occurs strictly between d and d+1+e. Here Y=2^(m−floor(7s/8)), where s is the gap m−b truncated to its top five binary digits.
-/

namespace GateWidth.Share
open GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2200000

def radius (m b : ℕ) := 2^(m-cut (gap (m-b)) (rank (m-b)))

def early (t : α → ℕ) (w : List α) (d e Y : ℕ) : Prop :=
  ∃ Q, ∃ hQ : Q < w.length, d < Q ∧ Q < e+1+d ∧ d-Y ≤ t w[Q] ∧ t w[Q] ≤ d

lemma early_late {w : List α} {e r D Y M : ℕ} (ready : Ready f t w n d e r D)
    (mark : early t w d e Y) : noLate f t n d d (d-Y) M w := by
  obtain ⟨Q,hQ,dq,qe,qt,td⟩ := mark
  obtain ⟨p,hp,dp,pq,pt,pl,prior⟩ := first_low w t n d e (d-Y) Q ready.letters hQ dq ⟨qt,by omega⟩
  intro e' r' D' Q' ready' _ _ _ _ _ _ _
  have len := ready.len
  have len' := ready'.len
  refine ⟨p,hp,dp,pt,by omega,by omega,?_⟩
  intro i hi di ip info
  exact prior i hi di ip ⟨info.1, by omega⟩

def covered (t : α → ℕ) (n d : ℕ) (w : List α) (e r : ℕ) :=
  let M := n-(d+1)
  let m := Nat.log 2 M
  let x := d-r
  4*x < M ∧ (r=0 ∨ Nat.log 2 x < 2^32 ∨ m-Nat.log 2 x < 2^32 ∨ (2*e ≤ M ∧ e^3 ≤ M*x^2) ∨ early t w d e (radius m (Nat.log 2 x)))

lemma growth (u : ℕ) (hu : 2^32 ≤ u) : 16384*(Nat.log 2 (u+1)+1) ≤ u := by
  have huge (i : ℕ) (hi : 32 ≤ i) : 16384*(i+1) < 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have large : 32 ≤ Nat.log 2 (u+1) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
  have le : 2^Nat.log 2 (u+1) ≤ u+1 := Nat.pow_log_le_self 2 (by omega)
  have := huge _ large
  omega

def Grid (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → 0 < D →
    2*e ≤ M → e^3 ≤ M*(d-r)^2 → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → 1 ≤ r → 1 ≤ d-r → 4*(d-r)<M →
        ∀ b, b=Nat.log 2 (d-r) → 48 ≤ b → Band.BeginAt t w d e r b (Radix.depth m b)

def interior (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m b : ℕ) (w : List α) :=
  2^32 ≤ b → 2^32 ≤ m-b → 2*2^b ≤ M → Grid f t n d M m w →
    ∀ e r D, Ready f t w n d e r D → 0 < D → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → 1 ≤ r → 1 ≤ d-r → 4*(d-r)<M →
      b = Nat.log 2 (d-r) → 2^b ≤ d-r → d-r < 2*2^b →
      (2*e ≤ M ∧ e^3 ≤ M*(d-r)^2) ∨ early t w d e (radius m b) → False

lemma central (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M m b : ℕ) (mn : d+1+M=n) (lm : m=Nat.log 2 M) :
    Forces f n d (4000000000000000000000*(2^b+M/2^Radix.depth m b))
      (interior f t n d M m b) := by
  by_cases valid : 2^32 ≤ b ∧ 2^32 ≤ m-b ∧ 2*2^b ≤ M
  swap
  · exact Forces.pure fun _ a h k => False.elim (valid ⟨a,h,k⟩)
  obtain ⟨lb,ub,room⟩ := valid
  let p := Radix.depth m b
  have depthBound : 8192*p ≤ min b (m-b) := by
    have := growth (min b (m-b)) (by omega)
    unfold p Radix.depth
    omega
  have pp : 1 ≤ p := by unfold p Radix.depth; omega
  have lg : 51+24*p ≤ b := by omega
  obtain ⟨u,hu,v,hv,C,rfl,rfl,big,cap,fits,cost,force⟩ :=
    op_3013_ancestor_scales M m b p lm pp (by omega)
  have plant := op_3013_translated_band_start f t n d M (2^b) b p C (radius m b)
    hd hf mn rfl lg cap fits big
  have endgame := op_3013_band_descent f t n d M (2^b) b p hd hf mn rfl room (by omega)
  have reduced : 2^(100+60*p) * (2+M/C+(Nat.log 2 M-Nat.log 2 (2^b))) * radius m b
      ≤ M/2^p := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))) cost
  refine (plant.joint endgame).mono (by change _ ≤ 4000000000000000000000*(2^b+M/2^p); omega) ?_
  rintro w ⟨start,finish⟩ _ _ _ seed e r D ready pos hw rt td rp xp tiny logx lo up good
  apply finish e r D ready hw rt td lo up
  by_cases cube : 2*e ≤ M ∧ e^3 ≤ M*(d-r)^2
  · exact seed e r D ready pos cube.1 cube.2 hw rt td rp xp tiny b logx (by omega)
  exact start (early_late ready (good.resolve_left cube)) e r D ready
    (force e (d-r) lo (fun i j => cube ⟨i,j⟩)) rp hw rt td lo up

lemma price_all (M m : ℕ) (lm : m=Nat.log 2 M) (pos : 0<M) :
    (∑ b ∈ Finset.range (m+1), 4000000000000000000000*(2^b+M/2^Radix.depth m b)) ≤
      48000000000000000000000*M := by
  have geom (i : ℕ) : (∑ b ∈ Finset.range i, 2^b) + 1 = 2^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ,pow_succ]; omega
  have pw : 2^m ≤ M := by rw [lm]; exact Nat.pow_log_le_self 2 pos.ne'
  have fee : (∑ b ∈ Finset.range (m+1), M/2^Radix.depth m b) ≤ 10*M :=
    op_3013_depth_sum M m lm
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have h := geom (m+1)
  rw [pow_succ] at h
  omega

end GateWidth.Share

open GateWidth GateWidth.Share in
theorem op_3013_early_marker_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d (100000000000000000000000000000000*n)
      (fun w => Cycle.Test f t n d (fun e r _ => covered t n d w e r) w) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  have mn : d+1+M=n := by unfold M; omega
  by_cases emp : M=0
  · apply Forces.pure
    intro w e r D _ _ _ _ _ _ h
    have := h.1
    change 4*(d-r)<M at this
    omega
  have few (a : ℕ) (_ : a < 2^48) :=
    noLate_force f t n d (d-a) (d-a) M hd (by omega) hf
  have start := (Forces.ranged _ _ _ few).joint (noLate_force f t n d 0 0 M hd (Nat.zero_le _) hf)
  have seeds := op_3013_linear_cubic_start f t n d M m hd hf mn rfl (by omega)
  have low (b : ℕ) (_ : b < 2^32) := ends (t:=t) hd hf M b mn
  have high (j : ℕ) (_ : j < 2^32) := ends (t:=t) hd hf M (m-j) mn
  have edges := (Forces.ranged _ _ _ low).joint (Forces.ranged _ _ _ high)
  have bulk := Forces.budget (m+1) (fun b => 4000000000000000000000*(2^b+M/2^GateWidth.Thin.Radix.depth m b))
    (interior f t n d M m) (fun b _ => central hd hf M m b mn rfl)
  refine (((start.joint seeds).joint edges).joint bulk).mono
    (by have := price_all M m rfl (by omega); omega) ?_
  rintro w ⟨⟨⟨⟨small,zero⟩,cubic⟩,left,right⟩,inside'⟩ e r D ready _ pos hw rt td good
  change 4*(d-r)<M ∧ _ at good
  have tiny := good.1
  have hr := ready.hr
  have stop (nl : noLate f t n d r r M w) : False := by
    have eq := ready.eqn
    obtain ⟨_,_,_,_,_,_,_⟩ := nl e r D (n+D) ready le_rfl hw (by omega)
      rt (by omega) (by omega) (by omega)
    omega
  by_cases z : r=0
  · subst r; exact stop zero
  by_cases s : d-r < 2^48
  · apply stop
    simpa only [Nat.sub_sub_self hr] using small (d-r) s
  let b := Nat.log 2 (d-r)
  have bp : 48 ≤ b := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
  have lo : 2^b ≤ d-r := Nat.pow_log_le_self _ (by omega)
  have up : d-r < 2*2^b := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have bm : b ≤ m := Nat.log_mono_right (by omega : d-r ≤ M)
  have room : 2*2^b ≤ M := by omega
  by_cases a : b < 2^32
  · exact left b a bp room e r D ready hw rt td lo up
  by_cases c : m-b < 2^32
  · have end' := right (m-b) c
    rw [Nat.sub_sub_self bm] at end'
    exact end' bp room e r D ready hw rt td lo up
  exact inside' b (by omega) (by omega) (by omega) room cubic e r D
    ready pos hw rt td (by omega) (by omega) tiny rfl lo up (((good.2.resolve_left z).resolve_left a).resolve_left c)
