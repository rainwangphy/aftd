import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013BandDescent
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual

/-!
# op_3013_cubic_band_start

Topic: automata   Node: da3c137bc82c

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Dyadic label coding from the consecutive-shift comparisons of op_3013_cubic_suffix_agreement and the starting lattice of op_3013_band_descent.

For an advancing counter with natural letter labels and d+1+M=n, let m=floor(log₂ M) and fix p. At most 2,000,000(p+floor(log₂(m+1))+1)n admissible factors force the depth-p starting lattice and floor(log₂ x)≥51+24p on each Ready word with positive D, 2e≤M, e³≤Mx², 1≤r≤terminal label≤d, x=d−r≥1 and 4x<M.
-/

namespace GateWidth.Thin.Cubic
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α}
variable {n d M m p e r D : ℕ}

set_option maxHeartbeats 2500000

def Channel (f : ℕ → α → ℕ) (t g : α → ℕ) (n d k : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → 0 < D →
    2*e ≤ n-(d+1) → e^3 ≤ (n-(d+1))*(d-r)^2 →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    t w[n+D] = r ∧ (g w[n+D] < 2^k →
      ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D → g w[i] = g w[n+D])

lemma channel_force (t g : α → ℕ) (k : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d ((k+1)*(1600*n)) (Channel f t g n d k) := by
  let u (a : α) := min (g a) (2^k)
  let Q (j : ℕ) (w : List α) :=
    ∀ e r D, Ready f t w n d e r D → 0 < D →
      2*e ≤ n-(d+1) → e^3 ≤ (n-(d+1))*(d-r)^2 →
      ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        t w[n+D] = r ∧ ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D →
          (u w[i]).testBit j = (u w[n+D]).testBit j
  have each (j : ℕ) (_ : j < k+1) : Forces f n d (1600*n) (Q j) :=
    op_3013_cubic_suffix_agreement f t n d (fun a => (u a).testBit j) hd hf
  refine (Forces.ranged _ _ _ each).mono le_rfl ?_
  intro w all e r D ready pos md cube hw rt td
  have get (j : ℕ) (hj : j < k+1) := all j hj e r D ready pos md cube hw rt td
  refine ⟨(get 0 (by omega)).1,?_⟩
  intro low i hi di it
  have eq : u w[i] = u w[n+D] := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases early : j < k+1
    · exact (get j early).2 i hi di it
    have lt : 2^k < (2:ℕ)^j := by
      calc
        2^k < (2:ℕ)^(k+1) := by
          have := Nat.two_pow_pos k
          rw [pow_succ]
          omega
        _ ≤ 2^j := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have bound (a : α) : u a < 2^j := lt_of_le_of_lt (min_le_right _ _) lt
    exact (Nat.testBit_eq_false_of_lt (bound w[i])).trans
      (Nat.testBit_eq_false_of_lt (bound w[n+D])).symm
  unfold u at eq
  omega

def tag (d t : ℕ) : ℕ := if 1 ≤ t ∧ t < d then Nat.log 2 (d-t)+1 else 0

def width (p b : ℕ) : ℕ := if 51+24*p ≤ b then 2^(b-48-24*p) else 1

def relative (d p t : ℕ) : ℕ :=
  let H := width p (Nat.log 2 (d-t))
  d/H-(t-1)/H

lemma width_pos (p b : ℕ) : 1 ≤ width p b := by
  unfold width
  split
  · exact Nat.two_pow_pos _
  · exact le_rfl

lemma relative_limit (d p r : ℕ) (rp : 1 ≤ r) (rd : r < d) :
    relative d p r < 2^(53+24*p) := by
  let b := Nat.log 2 (d-r)
  let H := width p b
  let P := 2^(52+24*p)
  have hh : 1 ≤ H := width_pos _ _
  have gap : d-r < 2^(b+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have cap : 2^(b+1) ≤ P*H := by
    unfold P H width
    split
    · rw [← pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    · rw [mul_one]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have lo : r-1 < ((r-1)/H+1)*H := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ (r-1) hh
  have lim : d/H < (r-1)/H+1+P := by
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    rw [Nat.add_mul ((r-1)/H+1) P]
    omega
  have pp : 1 ≤ P := Nat.two_pow_pos _
  have eq : 2^(53+24*p) = P*2 := by
    unfold P
    rw [show 53+24*p=52+24*p+1 by omega,pow_succ]
  change d/H-(r-1)/H < 2^(53+24*p)
  omega

lemma decode (d p r v : ℕ) (rp : 1 ≤ r) (rd : r < d)
    (same : tag d v = tag d r) (rel : relative d p v = relative d p r) :
    let H := width p (Nat.log 2 (d-r))
    1 ≤ v ∧ v < d ∧ (v-1)/H=(r-1)/H := by
  unfold tag at same
  rw [if_pos (show 1 ≤ r ∧ r < d from ⟨rp,rd⟩)] at same
  have valid : 1 ≤ v ∧ v < d := by
    by_contra bad
    rw [if_neg bad] at same
    omega
  rw [if_pos valid] at same
  have band : Nat.log 2 (d-v) = Nat.log 2 (d-r) := Nat.succ.inj same
  simp only [relative,band] at rel
  let H := width p (Nat.log 2 (d-r))
  have ub : (v-1)/H ≤ d/H := Nat.div_le_div_right (by omega)
  have rb : (r-1)/H ≤ d/H := Nat.div_le_div_right (by omega)
  change d/H-(v-1)/H=d/H-(r-1)/H at rel
  refine ⟨valid.1,valid.2,?_⟩
  change (v-1)/H=(r-1)/H
  omega

lemma initial_grid (mn : d+1+M=n) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rp : 1 ≤ r) (rd : r < d) (short : 4*(d-r)<M)
    (same : ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D →
      tag d (t w[i]) = tag d r ∧ relative d p (t w[i]) = relative d p r) :
    51+24*p ≤ Nat.log 2 (d-r) ∧ Band.BeginAt t w d e r (Nat.log 2 (d-r)) p := by
  let b := Nat.log 2 (d-r)
  have eq := ready.eqn
  have large : 51+24*p ≤ b := by
    by_contra small
    have h : d+D < w.length := by omega
    obtain ⟨v,u⟩ := same (d+D) h le_rfl (by omega)
    obtain ⟨vp,vd,vr⟩ := decode d p r (t w[d+D]) rp rd v u
    change (t w[d+D]-1)/width p b=(r-1)/width p b at vr
    rw [width,if_neg small,Nat.div_one,Nat.div_one] at vr
    have letter := (ready.letters (d+D) h).2
    omega
  refine ⟨large,?_⟩
  let c := b-48-24*p
  let H := 2^c
  let k := 2^dep b c
  let i := (r-1)/H+1
  have lo : 2^b ≤ d-r := Nat.pow_log_le_self _ (by omega)
  have lev := op_3013_narrow_levels (d-r) b c lo (by unfold c; omega)
  have hh : 1 ≤ H := lev.hh
  have hp : 1 ≤ hair b c := lev.hp
  have hl : hair b c ≤ H := lev.hl
  have kp : 1 ≤ k := lev.kp
  have span : 256*(k^8+68)*H ≤ (d-r)/512 := lev.span
  have k8 : k ≤ k^8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8)
  have ce := (half_ceil r H rp hh).1
  change r ≤ i*H ∧ i*H < r+H at ce
  have decodeAll (z : ℕ) (hz : z < w.length) (low : d+D ≤ z) (high : z ≤ n+D) :
      i*H < t w[z]+H ∧ t w[z] ≤ i*H ∧ t w[z] ≤ d := by
    obtain ⟨v,u⟩ := same z hz low high
    obtain ⟨vp,vd,vr⟩ := decode d p r (t w[z]) rp rd v u
    change (t w[z]-1)/width p b=(r-1)/width p b at vr
    rw [width,if_pos large] at vr
    change (t w[z]-1)/H=(r-1)/H at vr
    have c' := (half_ceil (t w[z]) H vp hh).1
    change t w[z] ≤ ((t w[z]-1)/H+1)*H ∧ ((t w[z]-1)/H+1)*H < t w[z]+H at c'
    rw [vr] at c'
    change t w[z] ≤ i*H ∧ i*H < t w[z]+H at c'
    omega
  simp only [Band.BeginAt,if_neg (show r≠0 by omega)]
  right
  change Lattice t w d e (i*H) H (hair b c) k 0
  intro j jk
  have step := Nat.mul_le_mul_right H (show j ≤ k^8+68 by omega)
  have big := Nat.mul_le_mul_right H (show 1 ≤ k^8+68 by omega)
  rw [Nat.mul_assoc 256] at span
  rw [one_mul] at big
  let z := e+1+i*H+0+8*H+j*(32*H)
  have zz : z=e+1+i*H+8*H+32*(j*H) := by unfold z; ring
  have low : d+D+hair b c ≤ z := by omega
  have high : z ≤ n+D := by omega
  have hz : z < w.length := by omega
  have base := decodeAll z hz (by omega) high
  change Tile t w d (i*H) H z (hair b c)
  refine ⟨⟨z,hz,le_rfl,by omega,base.1,base.2.2⟩,?_⟩
  intro a ha az za _
  change a ≤ z at az
  change z < a + hair b c at za
  have := decodeAll a ha (by omega) (by omega)
  omega

end GateWidth.Thin.Cubic

open GateWidth GateWidth.Thin.Band in
theorem op_3013_cubic_band_start {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d M m p : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (mn : d+1+M=n) (lm : m=Nat.log 2 M) :
    Forces f n d (2000000*(p+Nat.log 2 (m+1)+1)*n) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 0 < D → 2*e ≤ M → e^3 ≤ M*(d-r)^2 →
      ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
      1 ≤ r → 1 ≤ d-r → 4*(d-r)<M → 51+24*p ≤ Nat.log 2 (d-r) ∧
        BeginAt t w d e r (Nat.log 2 (d-r)) p) := by
  let g (a : α) := GateWidth.Thin.Cubic.tag d (t a)
  let v (a : α) := GateWidth.Thin.Cubic.relative d p (t a)
  let k := Nat.log 2 (m+1)+1
  let l := 53+24*p
  have first := GateWidth.Thin.Cubic.channel_force t g k hd hf
  have second := GateWidth.Thin.Cubic.channel_force t v l hd hf
  refine (first.joint second).mono ?_ ?_
  · rw [← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (by unfold k l; omega)
  rintro w ⟨a,b⟩ e r D ready pos mid cube hw rt td rp xp short
  have sz : n-(d+1)=M := by omega
  rw [← sz] at mid cube
  obtain ⟨term,gs⟩ := a e r D ready pos mid cube hw rt td
  have vs := (b e r D ready pos mid cube hw rt td).2
  have bound : g w[n+D] < 2^k := by
    unfold g GateWidth.Thin.Cubic.tag
    rw [term,if_pos (show 1 ≤ r ∧ r < d by omega)]
    have bm : Nat.log 2 (d-r) ≤ m := by rw [lm]; exact Nat.log_mono_right (by omega)
    exact lt_of_le_of_lt (Nat.succ_le_succ bm) (Nat.lt_pow_succ_log_self Nat.one_lt_two (m+1))
  have vlim : v w[n+D] < 2^l := by
    unfold v
    rw [term]
    exact GateWidth.Thin.Cubic.relative_limit d p r rp (by omega)
  apply GateWidth.Thin.Cubic.initial_grid mn ready hw rp (by omega) short
  intro i hi di it
  have hg := gs bound i hi di it
  have hv := vs vlim i hi di it
  unfold g at hg
  unfold v at hv
  rw [term] at hg hv
  exact ⟨hg,hv⟩
