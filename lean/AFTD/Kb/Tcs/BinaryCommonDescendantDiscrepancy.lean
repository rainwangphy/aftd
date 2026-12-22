import AFTD.Prelude

/-!
# binary_common_descendant_discrepancy

Topic: combinatorics   Node: af7b1555f948

Provenance: helper lemma. Helper for stern_shifted_hankel_pair_base_distribution, OP-3911. The shift-one determinants are from arXiv:2612.26228, Section 5.1. The predicted dynamics are from experiments 73230, 73231, 73236, and 73239.

Consider a sequence of states with fixed transitions at indices 2n and 2n+1. Suppose there is a nonempty finite list of stationary representatives whose multiset of children is twice the original list. Suppose also that from each state some word of length r>0 leads to a common state. Then every real observable with oscillation at most one and mean zero on the representatives has prefix sums O(N^(1−δ)) with uniform constants and 0<δ≤1.
-/

namespace BinaryBlocks
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {S : Type} (L R : S → S)

def reaches : ℕ → S → S → Prop
  | 0,a,b => a=b
  | d+1,a,b => reaches d (L a) b ∨ reaches d (R a) b

def block (f : S → ℝ) : ℕ → S → ℝ
  | 0,a => f a
  | d+1,a => block f d (L a) + block f d (R a)

def spans (g : S → ℝ) (w : ℝ) := ∃ l : ℝ, ∀ a, l ≤ g a ∧ g a ≤ l+w

lemma span_mono {g : S → ℝ} {w v : ℝ} (hg : spans g w) (h : w≤v) : spans g v := by
  obtain ⟨l,hg⟩ := hg
  exact ⟨l,fun a => ⟨(hg a).1, (hg a).2.trans (by linarith)⟩⟩

lemma compose (g : S → ℝ) (k d : ℕ) :
    block L R (block L R g k) d = block L R g (k+d) := by
  induction d with
  | zero => rfl
  | succ d ih => funext a; simp only [block,ih]; rfl

lemma bounds {g : S → ℝ} {l h : ℝ} (hg : ∀ a, l≤g a ∧ g a≤h) (d : ℕ) (a : S) :
    2^d*l ≤ block L R g d a ∧ block L R g d a ≤ 2^d*h := by
  induction d generalizing a with
  | zero => simpa [block] using hg a
  | succ d ih =>
    rw [block,pow_succ]
    constructor <;> linarith [ih (L a),ih (R a)]

lemma shared {g : S → ℝ} {l h : ℝ} (hg : ∀ a, l≤g a ∧ g a≤h) (d : ℕ) (a b : S)
    (w : reaches L R d a b) :
    (2^d-1)*l + g b ≤ block L R g d a ∧ block L R g d a ≤ (2^d-1)*h + g b := by
  induction d generalizing a with
  | zero =>
    change a=b at w
    simp [block,w]
  | succ d ih =>
    rw [block,pow_succ]
    rcases w with u|u
    · constructor <;> linarith [ih (L a) u,bounds L R hg d (R a)]
    · constructor <;> linarith [ih (R a) u,bounds L R hg d (L a)]

lemma contract {r : ℕ} {b : S} (path : ∀ a, reaches L R r a b)
    {g : S → ℝ} {w : ℝ} (hg : spans g w) : spans (block L R g r) ((2^r-1)*w) := by
  obtain ⟨l,h⟩ := hg
  refine ⟨(2^r-1)*l+g b,fun a => ?_⟩
  have t := shared L R h r a b (path a)
  exact ⟨t.1, t.2.trans (by linarith)⟩

lemma estimate {r : ℕ} (hr : 0<r) {b : S} (path : ∀ a, reaches L R r a b)
    {z : ℝ} (hz : 1 < z) (hf : 2^r-1 ≤ z^r)
    {f : S → ℝ} (h : spans f 1) (d : ℕ) : spans (block L R f d) (2^r * z^d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases lt : d<r
    · obtain ⟨l,t⟩ := h
      refine ⟨2^d*l,fun a => ?_⟩
      have q := bounds L R t d a
      have v : (2:ℝ)^d ≤ 2^r * z^d :=
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) lt.le).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz.le))
      exact ⟨q.1, q.2.trans (by linarith)⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [Nat.add_comm] at e
    have q := contract L R path (ih k (by omega))
    rw [compose,← e] at q
    apply span_mono q
    rw [e,pow_add]
    have a : 0 < z := by linarith
    calc
      _ ≤ z^r * (2^r*z^k) := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by ring

variable {ι : Type} [Fintype ι]
def invariant (rep : ι → S) :=
  ∀ g : S → ℝ, (∑ i, (g (L (rep i)) + g (R (rep i)))) = 2 * ∑ i, g (rep i)
lemma centered {rep : ι → S} (pi : invariant L R rep) {f : S → ℝ}
    (hf : ∑ i, f (rep i) = 0) (d : ℕ) : ∑ i, block L R f d (rep i) = 0 := by
  induction d with
  | zero => exact hf
  | succ d ih => simp only [block,pi _,ih,mul_zero]

lemma absolute [Nonempty ι] {rep : ι → S} {g : S → ℝ} {w : ℝ}
    (zero : ∑ i, g (rep i)=0) (h : spans g w) (a : S) : |g a| ≤ w := by
  obtain ⟨l,b⟩ := h
  have u : l≤0 := by
    by_contra! pos
    have : 0 < ∑ i, g (rep i) := sum_pos (fun i _ => pos.trans_le (b _).1) univ_nonempty
    linarith
  have v : 0≤l+w := by
    by_contra! neg
    have : (∑ i, g (rep i)) < 0 := sum_neg (fun i _ => (b _).2.trans_lt neg) univ_nonempty
    linarith
  exact abs_le.mpr ⟨by linarith [b a],by linarith [b a]⟩

def follows (v : ℕ → S) := (∀ n, v (2*n) = L (v n)) ∧ (∀ n, v (2*n+1) = R (v n))
def seg (v : ℕ → S) (f : S → ℝ) (p N : ℕ) := ∑ i ∈ range N, f (v (p+i))

lemma seg_add (v : ℕ → S) (f : S → ℝ) (p N M : ℕ) :
    seg v f p (N+M) = seg v f p N + seg v f (p+N) M := by
  simp only [seg,sum_range_add,Nat.add_assoc]

lemma exact_seg {v : ℕ → S} (hv : follows L R v) (f : S → ℝ) (d n : ℕ) :
    seg v f (n*2^d) (2^d) = block L R f d (v n) := by
  induction d generalizing n with
  | zero => simp [seg,block]
  | succ d ih =>
    rw [show 2^(d+1) = 2^d+2^d by ring,seg_add,
        show n*(2^d+2^d)=2*n*2^d by ring,show 2*n*2^d+2^d=(2*n+1)*2^d by ring,
        ih,ih,hv.1,hv.2,block]

lemma short_seg {v : ℕ → S} (hv : follows L R v) {f : S → ℝ}
    {A z B : ℝ} (hz : 0<z) (hb : 0<B) (h : A+B≤B*z)
    (hg : ∀ d a, |block L R f d a| ≤ A*z^d) (base : A ≤ B)
    (d n N : ℕ) (hn : N ≤ 2^d) : |seg v f (n*2^d) N| ≤ B*z^d := by
  induction d generalizing n N with
  | zero =>
    by_cases e : N=0
    · simp [e,seg,hb.le]
    have u : N=2^0 := by omega
    rw [u,exact_seg L R hv]
    exact (hg _ _).trans (by simpa using base)
  | succ d ih =>
    have q : 2^(d+1)=2^d+2^d := by ring
    rw [q,show n*(2^d+2^d)=2*n*2^d by ring,pow_succ]
    by_cases small : N≤2^d
    · apply (ih (2*n) N small).trans
      have a : 0 ≤ A := by simpa using (abs_nonneg _).trans (hg 0 (v n))
      nlinarith [mul_le_mul_of_nonneg_right (show B≤B*z by linarith) (show 0≤z^d by positivity)]
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le ((lt_of_not_ge small).le)
    rw [e,seg_add,exact_seg L R hv,show 2*n*2^d+2^d=(2*n+1)*2^d by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hg _ _) (ih (2*n+1) k (by omega))).trans ?_)
    linarith [mul_le_mul_of_nonneg_right h (show 0≤z^d by positivity)]

lemma exponent {r : ℕ} (hr : 0<r) :
    ∃ p : ℝ, 0<p ∧ p<1 ∧ (2:ℝ)^r-1 ≤ ((2:ℝ)^p)^r := by
  let f := fun p : ℝ => ((2:ℝ)^p)^r
  have h : Continuous f := by unfold f; fun_prop (disch := norm_num)
  have t : (2:ℝ) ≤ 2^r := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show 1 ≤ r by omega)
  have l : f 0 < (2:ℝ)^r-1/2 := by simp [f]; linarith
  have u : (2:ℝ)^r-1/2 < f 1 := by simp [f]
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    h.continuousOn (show (2:ℝ)^r-1/2 ∈ Set.Icc (f 0) (f 1) from ⟨l.le,u.le⟩)
  refine ⟨p,lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_,?_⟩
  · intro w; rw [w,e] at l; exact lt_irrefl _ l
  · intro w; have t := congrArg f w; linarith
  · change (2:ℝ)^r-1 ≤ f p
    rw [e]; linarith

end
end BinaryBlocks

open BinaryBlocks Finset in
theorem binary_common_descendant_discrepancy {S ι : Type} [Fintype ι] [Nonempty ι]
    (L R : S → S) (v : ℕ → S) (hv : follows L R v)
    (rep : ι → S) (stationary : invariant L R rep)
    (r : ℕ) (hr : 0<r) (b : S) (path : ∀ a, reaches L R r a b) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ δ≤1 ∧
      ∀ f : S → ℝ, spans f 1 → (∑ i, f (rep i)) = 0 →
      ∀ N : ℕ, 1≤N → |∑ k ∈ Icc 1 N, f (v k)| ≤ C * (N:ℝ)^(1-δ) := by
  obtain ⟨p,hp,lt,contracting⟩ := exponent hr
  let z := (2:ℝ)^p
  have hz : 1<z := Real.one_lt_rpow (by norm_num) hp
  have hz0 : 0<z := by linarith
  let A := (2:ℝ)^r
  let B := A + A/(z-1)
  have ha : 0<A := by unfold A; positivity
  have hd : 0<z-1 := by linarith
  have hb : 0<B := by unfold B; positivity
  have base : A≤B := le_add_of_nonneg_right (by positivity)
  have step : A+B ≤ B*z := by
    have x : A/(z-1)*(z-1)=A := div_mul_cancel₀ _ hd.ne'
    unfold B
    linarith [mul_pos ha hd]
  refine ⟨B*z+1,1-p,by positivity,by linarith,by linarith,?_⟩
  intro f h zero N hn
  have q (d : ℕ) (s : S) : |block L R f d s|≤A*z^d :=
    absolute (centered L R stationary zero d) (estimate L R hr path hz contracting h d) s
  let d := Nat.log 2 N
  have small : N+1≤2^(d+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have segBound := short_seg L R hv hz0 hb step q base (d+1) 0 (N+1) small
  simp only [seg,Nat.zero_mul,Nat.zero_add,pow_succ z] at segBound
  have dp : z^d ≤ (N:ℝ)^p := by
    have l : (2:ℝ)^d ≤ (N:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (show N≠0 by omega)
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm p,Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) l hp.le
  have np : (1:ℝ) ≤ (N:ℝ)^p := Real.one_le_rpow (by exact_mod_cast hn) hp.le
  have e : Icc 1 N = Ico 1 (N+1) := by ext k; simp
  rw [e,sum_Ico_eq_sub _ (by omega),sum_range_one,show 1-(1-p)=p by ring]
  refine (abs_sub _ _).trans ?_
  have z0 := absolute zero h (v 0)
  linarith [mul_le_mul_of_nonneg_left dp (mul_pos hb hz0).le]
