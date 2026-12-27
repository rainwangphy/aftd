import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BandDescent
import AFTD.Kb.Tcs.Op3013TranslatedBandStart
import AFTD.Kb.Tcs.Op3013AncestorScales
import AFTD.Kb.Tcs.Op3013CubicBandStart
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013TwoPassGate

/-!
# op_3013_shared_small_tail_cover

Topic: automata   Node: dcf27974c1b9

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Sharing the initial tests for dyadic suffix bands in the double-logarithmic upper bound, as in sharing.md.

For every advancing counter with rejecting state d<n and arbitrary labels, all prepared words in the short range 4(d−r)<M, M=n−d−1, satisfy the exclusion test with 10²⁶ n times one plus the floor of log₂(1+floor(log₂ M)) admissible factors.
-/

namespace GateWidth.Share
open GateWidth.Thin.Band
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 1600000

def atBand (f : ℕ → α → ℕ) (t : α → ℕ) (n d b : ℕ) (w : List α) : Prop :=
  ∀ e r D, Ready f t w n d e r D → ∀ hw : n+D < w.length,
    r ≤ t w[n+D] → t w[n+D] ≤ d → 2^b ≤ d-r → d-r < 2*2^b → False

lemma ends (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M b : ℕ) (mn : d+1+M=n) :
    Forces f n d (6000000000000000000000*M)
      (fun w => 48 ≤ b → 2*2^b ≤ M → atBand f t n d b w) := by
  by_cases h : 48 ≤ b ∧ 2*2^b ≤ M
  swap
  · exact Forces.pure fun _ a c => False.elim (h ⟨a,c⟩)
  have band := op_3013_band_descent f t n d M (2^b) b 0 hd hf mn rfl h.2 h.1
  refine band.mono (by rw [pow_zero,Nat.div_one]; omega) ?_
  intro w ok _ _ e r D ready hw rt td lo up
  exact ok e r D ready hw rt td lo up (Or.inl rfl)

def funded (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m p : ℕ) (w : List α) : Prop :=
  ∀ u < p, ∀ v < 32, noLate f t n d d (d-2^(m-cut u v)) M w

lemma ancestors (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M m p : ℕ) :
    Forces f n d (p*(32*(M+1))) (funded f t n d M m p) := by
  have one (u v : ℕ) (_ : v < 32) :=
    noLate_force f t n d d (d-2^(m-cut u v)) M hd le_rfl hf
  have group (u : ℕ) (_ : u < p) := Forces.ranged _ _ _ (one u)
  exact Forces.ranged _ _ _ group

def seeded (f : ℕ → α → ℕ) (t : α → ℕ) (n d M p : ℕ) (w : List α) : Prop :=
  ∀ e r D, Ready f t w n d e r D → 0 < D → 2*e ≤ M → e^3 ≤ M*(d-r)^2 →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
      1 ≤ r → 1 ≤ d-r → 4*(d-r)<M → 51+24*p ≤ Nat.log 2 (d-r) ∧
        BeginAt t w d e r (Nat.log 2 (d-r)) p

def inside (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m p b : ℕ) (w : List α) : Prop :=
  51+24*p ≤ b → 8192*p ≤ m-b → 2*2^b ≤ M →
    funded f t n d M m p w → seeded f t n d M p w →
    ∀ e r D, Ready f t w n d e r D → 0 < D → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → 1 ≤ r → 1 ≤ d-r → 4*(d-r)<M →
      b = Nat.log 2 (d-r) → 2^b ≤ d-r → d-r < 2*2^b → False

lemma middle (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M m p b : ℕ) (mn : d+1+M=n) (lm : m=Nat.log 2 M) (ep : p=Nat.log 2 (m+1)+1) :
    Forces f n d (4000000000000000000000*(2^b+M/2^p)) (inside f t n d M m p b) := by
  by_cases valid : 51+24*p ≤ b ∧ 8192*p ≤ m-b ∧ 2*2^b ≤ M
  swap
  · exact Forces.pure fun _ a h k => False.elim (valid ⟨a,h,k⟩)
  obtain ⟨lg,far,room⟩ := valid
  obtain ⟨u,hu,v,hv,C,_,_,big,cap,fits,cost,force⟩ :=
    op_3013_ancestor_scales M m b p lm (by omega) far
  have plant := op_3013_translated_band_start f t n d M (2^b) b p C (2^(m-cut u v))
    hd hf mn rfl lg cap fits big
  have endgame := op_3013_band_descent f t n d M (2^b) b p hd hf mn rfl room (by omega)
  have reduced : 2^(100+60*p) * (2+M/C+(Nat.log 2 M-Nat.log 2 (2^b))) * 2^(m-cut u v)
      ≤ M/2^p := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))) cost
  refine (plant.joint endgame).mono (by omega) ?_
  rintro w ⟨start,finish⟩ _ _ _ funds seed e r D ready pos hw rt td rp xp tiny logx lo up
  apply finish e r D ready hw rt td lo up
  by_cases cube : 2*e ≤ M ∧ e^3 ≤ M*(d-r)^2
  · rw [logx]
    exact (seed e r D ready pos cube.1 cube.2 hw rt td rp xp tiny).2
  exact start (funds u (by omega) v hv) e r D ready (force e (d-r) lo (fun i j => cube ⟨i,j⟩))
    rp hw rt td lo up

lemma count (M m p : ℕ) (lm : m=Nat.log 2 M) (ep : p=Nat.log 2 (m+1)+1) (pos : 0<M) :
    (∑ b ∈ Finset.range (m+1), 4000000000000000000000*(2^b+M/2^p)) ≤
      12000000000000000000000*M := by
  have geom (i : ℕ) : (∑ b ∈ Finset.range i, 2^b) + 1 = 2^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ,pow_succ]; omega
  have pw : 2^m ≤ M := by rw [lm]; exact Nat.pow_log_le_self 2 pos.ne'
  have sq : m+1 ≤ 2^p := by rw [ep]; exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  have fee : (m+1)*(M/2^p) ≤ M :=
    le_trans (Nat.mul_le_mul_right _ sq) (Nat.mul_div_le _ _)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have h := geom (m+1)
  rw [pow_succ] at h
  omega

lemma total (n M m p : ℕ) (mn : M+1 ≤ n) (pos : 0 < M) (lm : m=Nat.log 2 M)
    (ep : p=Nat.log 2 (m+1)+1) :
    (2^48*(M+1)+(M+1)) +
      (p*(32*(M+1)) + 2000000*(p+Nat.log 2 (m+1)+1)*n) +
      ((8192*p)*(6000000000000000000000*M) + (8192*p)*(6000000000000000000000*M)) +
      (∑ b ∈ Finset.range (m+1), 4000000000000000000000*(2^b+M/2^p)) ≤
      100000000000000000000000000 * p * n := by
  have h := count M m p lm ep pos
  have one : n ≤ p*n := by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ p by omega)
  have two := Nat.mul_le_mul_left p mn
  have eq : p+Nat.log 2 (m+1)+1 = 2*p := by omega
  rw [eq]
  ring_nf at two h ⊢
  omega
end GateWidth.Share

open GateWidth GateWidth.Share in
theorem op_3013_shared_small_tail_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d (100000000000000000000000000 *
      (Nat.log 2 (Nat.log 2 (n-(d+1))+1)+1) * n)
      (Cycle.Test f t n d (fun _ r _ => 4*(d-r)<n-(d+1))) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  let p := Nat.log 2 (m+1)+1
  have mn : d+1+M=n := by unfold M; omega
  by_cases emp : M=0
  · apply Forces.pure
    intro w e r D _ _ _ _ _ _ h
    change 4*(d-r)<M at h
    omega
  have few (a : ℕ) (_ : a < 2^48) :=
    noLate_force f t n d (d-a) (d-a) M hd (by omega) hf
  have start := (Forces.ranged _ _ _ few).joint (noLate_force f t n d 0 0 M hd (Nat.zero_le _) hf)
  have seeds := (ancestors (t:=t) hd hf M m p).joint (op_3013_cubic_band_start f t n d M m p hd hf mn rfl)
  have low (b : ℕ) (_ : b < 8192*p) := ends (t:=t) hd hf M b mn
  have high (j : ℕ) (_ : j < 8192*p) := ends (t:=t) hd hf M (m-j) mn
  have edges := (Forces.ranged _ _ _ low).joint (Forces.ranged _ _ _ high)
  have bulk := Forces.budget (m+1) (fun b => 4000000000000000000000*(2^b+M/2^p))
    (inside f t n d M m p) (fun b _ => middle hd hf M m p b mn rfl rfl)
  refine (((start.joint seeds).joint edges).joint bulk).mono
    (GateWidth.Share.total n M m p (by omega) (by omega) rfl rfl) ?_
  rintro w ⟨⟨⟨⟨small,zero⟩,funds,cubic⟩,left,right⟩,inside'⟩ e r D ready _ pos hw rt td tiny
  change 4*(d-r)<M at tiny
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
  by_cases a : b < 8192*p
  · exact left b a bp room e r D ready hw rt td lo up
  by_cases c : m-b < 8192*p
  · have end' := right (m-b) c
    rw [Nat.sub_sub_self bm] at end'
    exact end' bp room e r D ready hw rt td lo up
  have one : 1 ≤ p := Nat.succ_pos _
  exact inside' b (by omega) (by omega) (by omega) room funds cubic e r D
    ready pos hw rt td (by omega) (by omega) tiny rfl lo up
