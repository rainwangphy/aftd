import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013WeightedQuota
import AFTD.Kb.Tcs.Op3013ClassDigits
import AFTD.Kb.Tcs.Op3013AdaptiveDigitAgreement
import AFTD.Kb.Tcs.Op3013ExtendedCubicWindow
import AFTD.Kb.Tcs.Op3013CubicBandStart
import AFTD.Kb.Tcs.Op3013BandDescent
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_linear_cubic_start

Topic: automata   Node: df6f02b2ec78

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Sharing the initial tests for dyadic suffix bands in the double-logarithmic upper bound, as in sharing.md.

For positive upper span M, at most 1200000000 n admissible factors suffice to supply the starting narrow lattice in every suffix band b≥48 with 4x<M, 2e≤M and e³≤Mx², for positive r and D, a terminal label between r and d, and depth 2(1+floor(log₂(1+min(b,m−b)))) where m=floor(log₂ M).
-/

namespace GateWidth.Thin.Radix
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2500000

/-- The number of possible digit values depends on the excess. -/
lemma gap_bound (M e x m b : ℕ) (hm : m=Nat.log 2 M) (hb : b=Nat.log 2 x)
    (ep : 0<e) (xp : 0<x) (em : e ≤ M) (cube : e^3 ≤ M*x^2) :
    m-b+2 < 8*(m-Nat.log 2 e+1) := by
  let a := Nat.log 2 e
  have am : a ≤ m := by rw [hm]; exact Nat.log_mono_right em
  have up : M < 2^(m+1) := by rw [hm]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have uq : x < 2^(b+1) := by rw [hb]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have pe : 2^a ≤ e := Nat.pow_log_le_self 2 ep.ne'
  have lim : 2^(a*3) ≤ (2:ℕ)^(m+1+(b+1)*2) := by
    rw [pow_mul, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left pe 3).trans
      (cube.trans (Nat.mul_le_mul up.le (Nat.pow_le_pow_left uq.le 2)))
  have h : a*3 ≤ m+1+(b+1)*2 := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp lim
  change m-b+2 < 8*(m-a+1)
  omega

lemma backup (n e x b l : ℕ) (large : 48 ≤ b) (lo : 2^b ≤ x) (xe : x ≤ e)
    (xn : x ≤ n) (small : l ≤ b/2) :
    2^l ≤ Nat.sqrt n ∧ 1+2*2^l ≤ x ∧ 1024*(1+2*2^l) ≤ e/128 := by
  have a : (2^l)^2 ≤ (2:ℕ)^b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have bnd : 2^19*2^l ≤ x := by
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) lo
  have up := Nat.two_pow_pos l
  exact ⟨Nat.le_sqrt'.mpr (a.trans (lo.trans xn)),by omega,by omega⟩

def upper (m i : ℕ) := 8*(m-Nat.log 2 (i+1)+1)
def digitAt (m a j : ℕ) := if a=0 then m/2-j else j

def agrees (f : ℕ → α → ℕ) (t z : α → ℕ) (n d M m a : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → 0 < D → 2*e ≤ M → e^3 ≤ M*(d-r)^2 →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    ∀ b : ℕ, b=Nat.log 2 (d-r) → 48 ≤ b → 1 ≤ d-r → d-r ≤ M →
    t w[n+D] = r ∧
    (∀ l, z w[n+D]=l → l ≤ b/2 →
      ((a=0 ∧ l=b/2) ∨ (a≠0 ∧ l ≤ m-b+2)) →
      ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D → z w[i] = z w[n+D])

lemma digit_force (z : α → ℕ) (a M m : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (lm : m=Nat.log 2 M) (mp : 0<M) :
    Forces f n d (4000000*n) (agrees f t z n d M m a) := by
  let bitAt (j : ℕ) (c : α) := decide (z c = digitAt m a j)
  have sz : n-(d+1)=M := by omega
  have each (i j : ℕ) (_ : j < upper m i) :=
    op_3013_extended_cubic_window f t n d (bitAt j) i hd hf
  let Q (i : ℕ) (w : List α) := ∀ j < upper m i, Color.EarlierLocal f t n d (i+1) (bitAt j) w
  have row (i : ℕ) (_ : i < M) : Forces f n d (upper m i*(400*Color.quota M i)) (Q i) := by
    rw [← sz]
    exact Forces.ranged _ _ _ (each i)
  have whole := Forces.budget M (fun i => upper m i*(400*Color.quota M i)) Q row
  have adaptive := op_3013_adaptive_digit_agreement f t z n d (Nat.sqrt n) hd hf
  refine (whole.joint adaptive).mono ?_ ?_
  · have w := op_3013_weighted_quota M m mp lm
    have total : (∑ i ∈ Finset.range M, upper m i*(400*Color.quota M i)) ≤
        3200000*M := by
      calc
        _ = 3200*∑ i ∈ Finset.range M, ((m-Nat.log 2 (i+1)+1)*Color.quota M i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by unfold upper; ring)
        _ ≤ _ := by omega
    have sq := Nat.sqrt_le' n
    have small := Nat.sqrt_le_self n
    rw [show (Nat.sqrt n+1)*(2*Nat.sqrt n+1) = 2*(Nat.sqrt n)^2+3*Nat.sqrt n+1 by ring]
    omega
  rintro w ⟨check,last⟩ e r D ready pos he cube hw rt td b hb large xp xm
  have eq := ready.eqn
  have hr := ready.hr
  have ep : 0 < e := by omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have lo : 2^b ≤ d-r := by rw [hb]; exact Nat.pow_log_le_self _ (by omega)
  have wide : 128 ≤ d-r := le_trans (Nat.pow_le_pow_right Nat.zero_lt_two
    (show 7 ≤ b by omega)) lo
  have applyAt (j : ℕ) (hj : j < upper m i) :=
    check i (by omega) j hj r D ready pos wide (by omega) (by rw [sz]; exact cube) hw rt td
  have good := gap_bound M (i+1) (d-r) m b lm hb ep xp (by omega) cube
  have term := (applyAt 0 (by unfold upper; omega)).1
  refine ⟨term,?_⟩
  intro l value small kind
  have range : ∃ j < upper m i, digitAt m a j=l := by
    have bm : b ≤ m := by rw [hb,lm]; exact Nat.log_mono_right xm
    rcases kind with ⟨rfl,rfl⟩ | ⟨nonzero,h⟩
    · exact ⟨m/2-b/2,by unfold upper; omega,by simp only [digitAt,if_true]; omega⟩
    exact ⟨l,by unfold upper; omega,by simp [digitAt,nonzero]⟩
  obtain ⟨j,hj,v⟩ := range
  obtain ⟨sqrt,lag,bound⟩ := backup n (i+1) (d-r) b l large lo (by omega) (by omega) small
  apply last (i+1) r D ready pos hw term (by rw [value]; exact sqrt) (by rw [value]; exact lag)
  intro k hk up near
  rw [value] at near
  have test := (applyAt j hj).2 k hk (by omega) up
  simp only [bitAt,v,value,decide_true,decide_eq_true_eq] at test
  exact test.trans value.symm

end GateWidth.Thin.Radix

open GateWidth GateWidth.Thin in
theorem op_3013_linear_cubic_start {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d M m : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (mn : d+1+M=n) (lm : m=Nat.log 2 M) (mp : 0<M) :
    Forces f n d (1200000000*n) (fun w =>
      ∀ (e r D : ℕ), Ready f t w n d e r D → 0 < D →
      2*e ≤ M → e^3 ≤ M*(d-r)^2 → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → 1 ≤ r → 1 ≤ d-r → 4*(d-r)<M →
        ∀ b, b=Nat.log 2 (d-r) → 48 ≤ b →
        Band.BeginAt t w d e r b (GateWidth.Thin.Radix.depth m b)) := by
  obtain ⟨g, spec⟩ := op_3013_class_digits d m
  have each (a : ℕ) (_ : a < 300) :=
    GateWidth.Thin.Radix.digit_force (t:=t) (fun c => g a (t c)) a M m hd hf mn lm mp
  refine (Forces.ranged _ _ _ each).mono (by omega) ?_
  intro w tests e r D ready pos he cube hw rt td rp xp short b hb large
  have bm : b ≤ m := by rw [hb,lm]; exact Nat.log_mono_right (by omega)
  obtain ⟨bounds,decode⟩ := spec b bm r rp (by omega) hb large
  let p := GateWidth.Thin.Radix.depth m b
  have same (i : ℕ) (hi : i < w.length) (di : d+D ≤ i) (it : i ≤ n+D) :
      Cubic.tag d (t w[i]) = Cubic.tag d r ∧ Cubic.relative d p (t w[i]) = Cubic.relative d p r := by
    apply decode
    intro a ha
    obtain ⟨term,extend⟩ := tests a ha e r D ready pos he cube hw rt td b hb large xp (by omega)
    obtain ⟨small,kind⟩ := bounds a ha
    exact (extend (g a r) (congrArg (g a) term) small kind i hi di it).trans (congrArg (g a) term)
  have init := (Cubic.initial_grid mn ready hw rp (by omega) short same).2
  rw [← hb] at init
  exact init
