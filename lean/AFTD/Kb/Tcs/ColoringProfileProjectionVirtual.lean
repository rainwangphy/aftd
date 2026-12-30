import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileProjectionSharpScale
import AFTD.Kb.Tcs.ColoringProfileProjectionCredit
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionTriple
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_virtual

Topic: information   Node: 0ca6e29a7b84

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Scale the Safe bound directly by induction on the ordinary set. Replace the last singleton mass in the seven-class cuts by its virtual length. In the high sum case it is at least a grid step. Interpolate the shared masses and use the two real coordinates for the third-order cap. In the low sum case use 1+V≥P+Q even if V is negative.

Take finite rows on Fin n with Safe F z E for z>0. Append R,S of scaled sizes 2z≤s≤t≤u<1 for real u. Assume (1−t)(1−u)≤s and ColoringHigh.tests z E s t u. Suppose the positive recurrence at ρz, 0<ρ<1, after the two insertions has charge on a query set T with ordinary complement exceeding 1−ρu. Let p,q be the scaled sizes of the R-only and S-only parts among R,S,T. Put g=u−z|T∩(R∪S)| and assume g<z implies p+q+g+E<1. There exist P≥p,Q≥q,V≥g with P+Q+V<1, 1+V≥P+Q, P zero if p is zero and Q zero if q is zero, such that the projected cyclic deficit ∑(1+P−Q−V)(1−s)−(3−P−Q−V)E−1+P²+Q²+V²−2PQV plus 2z∑(1−P)(P−p) is strictly negative. The sums cycle through (P,p,s),(Q,q,t),(V,g,u).
-/

/-!
# Sorted interpolation with arbitrary singleton lengths

OP-4256, IN-3388. Adapt the ordered cuts and interpolation argument of
coloring_profile_projection_deficit. Only the lengths outside the singleton
classes need be on the grid. In the original order the first two rows
pay the third-order adjustment in the heavy case. After excluding it, the
remaining tests use zero adjustment and are invariant under permutations.
-/

namespace ColoringFreeHigh
noncomputable section
open ColoringHigh (grid tests chain)
variable {z E M s t u P Q R x y v a b c : ℝ}

def Paid (z E M s t u P Q R x y v a b c : ℝ) : Prop :=
  ∀ i j k w V A B C : ℝ,
  0 ≤ i → i ≤ P → 0 ≤ j → j ≤ Q → 0 ≤ k → k ≤ R →
  0 ≤ w → w ≤ z → i+j+k = 1-w+V →
  0 ≤ A → 0 ≤ B → 0 ≤ C → A+B+C = V →
  0 ≤ i-V+A → 0 ≤ j-V+B → 0 ≤ k-V+C →
  (Q=0 ∨ R=0 ∨ (1-z)*(1-P) ≤ 1-w-i+V-2*A) →
  (P=0 ∨ R=0 ∨ (1-z)*(1-Q) ≤ 1-w-j+V-2*B) →
  (P=0 ∨ Q=0 ∨ (1-z)*(1-R) ≤ 1-w-k+V-2*C) →
  (1-z)^2 ≤ 1-w-V →
  (1-P)*(1-Q)*(1-R) - i*(s-P) - j*(t-Q) - k*(u-R) +
    (V-w)*M + w*(x+y+v) + (P-i)*a + (Q-j)*b + (R-k)*c < E

private def Weighted (z E M s t u P Q R x y v a b c D I J : ℝ) : Prop :=
  ∀ i j k w V A B C d : ℝ, d*D ≤ d*(P*I+Q*J) →
  0 ≤ i → i ≤ P → 0 ≤ j → j ≤ Q → 0 ≤ k → k ≤ R →
  0 ≤ w → w ≤ z → i+j+k = 1-w+V →
  0 ≤ A → 0 ≤ B → 0 ≤ C → A+B+C = V →
  0 ≤ i-V+A → 0 ≤ j-V+B → 0 ≤ k-V+C →
  (Q=0 ∨ R=0 ∨ (1-z)*(1-P+d*P) ≤ 1-w-i+V-2*A) →
  (P=0 ∨ R=0 ∨ (1-z)*(1-Q+d*Q) ≤ 1-w-j+V-2*B) →
  (P=0 ∨ Q=0 ∨ (1-z)*(1-R) ≤ 1-w-k+V-2*C) →
  (1-z)^2*(1-d) ≤ 1-w-V →
  (1-P)*(1-Q)*(1-R) - i*(s-P) - j*(t-Q) - k*(u-R) +
    (V-w)*M + w*(x+y+v) + (P-i)*a + (Q-j)*b + (R-k)*c < E

private lemma cover {A i w V I W : ℝ} (ni : 0 ≤ I)
    (cap : Q=0 ∨ R=0 → I=0)
    (cond : Q=0 ∨ R=0 ∨ (1-z)*W ≤ 1-w-i+V-2*A)
    (eps : 0 < 1-z) :
    W*I ≤ (1-w-i+V-2*A)*(I/(1-z)) := by
  rcases cond with q|r|t
  · simp only [cap (Or.inl q),zero_div,mul_zero,le_refl]
  · simp only [cap (Or.inr r),zero_div,mul_zero,le_refl]
  rw [← mul_div_assoc,le_div_iff₀ eps]
  linarith only [mul_le_mul_of_nonneg_right t ni]

set_option maxHeartbeats 1600000 in
private lemma weighted {I J L D U n o r e h : ℝ}
    (eps : 0 < 1-z) (un : 0 ≤ U) (dn : 0 ≤ D)
    (ni : 0 ≤ I) (nj : 0 ≤ J) (nl : 0 ≤ L)
    (nn : 0 ≤ n) (on' : 0 ≤ o) (rn : 0 ≤ r)
    (hm : M = h+a+b+c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (all : e+x+y+v+n+o+r ≤ E)
    (c1 : Q=0 ∨ R=0 → I=0) (c2 : P=0 ∨ R=0 → J=0) (c3 : P=0 ∨ Q=0 → L=0)
    (a1 : (1-z)*(J+L+U)+D ≤ (1-z)^2*(E-e-x-o-r))
    (a2 : (1-z)*(I+L+U)+D ≤ (1-z)^2*(E-e-y-n-r))
    (a3 : (1-z)*(I+J+U)+D ≤ (1-z)^2*(E-e-v-n-o))
    (b1 : J+L+U ≤ (1-z)*(E-e-n-y-v))
    (b2 : I+L+U ≤ (1-z)*(E-e-o-x-v))
    (b3 : I+J+U ≤ (1-z)*(E-e-r-x-y))
    (fail : (1-P)*(1-Q)*(1-R) <
      (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+r+L)+(h+e+U+D)) :
    Weighted z E M s t u P Q R x y v a b c D I J := by
  intro i j k w V A B C d total il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk vi vj vk vd
  have fwd {X Y W : ℝ} (bound : (1-z)*(X+Y+U)+D ≤ (1-z)^2*W) :
      U/(1-z)+X/(1-z)+Y/(1-z)+D/(1-z)^2 ≤ W := by
    rw [← add_div,← add_div]
    have a : (U+X+Y)/(1-z) = (1-z)*(U+X+Y)/(1-z)^2 := by field_simp
    rw [a,← add_div,div_le_iff₀ (pow_pos eps 2)]
    linarith only [bound]
  have rev {X Y W : ℝ} (bound : X+Y+U ≤ (1-z)*W) :
      U/(1-z)+X/(1-z)+Y/(1-z) ≤ W := by
    rw [← add_div,← add_div,div_le_iff₀ eps]
    linarith only [bound]
  have pay := ColoringHigh.aggregate wn sm an bn cn rs fi fj fk all (fwd a1) (fwd a2) (fwd a3)
    (rev b1) (rev b2) (rev b3)
  have ci := cover ni c1 vi eps
  have cj := cover nj c2 vj eps
  have cl := cover nl c3 vk eps
  have cu : U ≤ (1-w)*(U/(1-z)) := by
    simpa only [mul_div_cancel₀ _ eps.ne'] using
      mul_le_mul_of_nonneg_right (sub_le_sub_left wz 1) (div_nonneg un eps.le)
  have cd : (1-d)*D ≤ (1-w-V)*(D/(1-z)^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos eps 2)]
    linarith only [mul_le_mul_of_nonneg_right vd dn]
  have bs := congrArg (fun m => m*M) sm
  linarith only [pay,ci,cj,cl,cu,cd,total,
    mul_le_mul_of_nonneg_right iu nn,mul_le_mul_of_nonneg_right ju on',
    mul_le_mul_of_nonneg_right ku rn,fail,bs,hm,congrArg (fun u => i*u) h1,
    congrArg (fun u => j*u) h2,congrArg (fun u => k*u) h3]

private lemma plain {D I J : ℝ}
    (p : Weighted z E M s t u P Q R x y v a b c D I J) :
    Paid z E M s t u P Q R x y v a b c := by
  intro i j k w V A B C il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk vi vj vk vd
  exact p i j k w V A B C 0 (by simp)
    il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk
    (by simpa only [zero_mul,add_zero] using vi)
    (by simpa only [zero_mul,add_zero] using vj)
    vk (by simpa only [sub_zero,mul_one] using vd)

set_option maxHeartbeats 1600000 in
lemma priced {I J L D U n o r e h : ℝ}
    (eps : 0 < 1-z) (un : 0 ≤ U) (dn : 0 ≤ D)
    (ni : 0 ≤ I) (nj : 0 ≤ J) (nl : 0 ≤ L)
    (nn : 0 ≤ n) (on' : 0 ≤ o) (rn : 0 ≤ r)
    (hm : M = h+a+b+c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (all : e+x+y+v+n+o+r ≤ E)
    (c1 : Q=0 ∨ R=0 → I=0) (c2 : P=0 ∨ R=0 → J=0) (c3 : P=0 ∨ Q=0 → L=0)
    (a1 : (1-z)*(J+L+U)+D ≤ (1-z)^2*(E-e-x-o-r))
    (a2 : (1-z)*(I+L+U)+D ≤ (1-z)^2*(E-e-y-n-r))
    (a3 : (1-z)*(I+J+U)+D ≤ (1-z)^2*(E-e-v-n-o))
    (b1 : J+L+U ≤ (1-z)*(E-e-n-y-v))
    (b2 : I+L+U ≤ (1-z)*(E-e-o-x-v))
    (b3 : I+J+U ≤ (1-z)*(E-e-r-x-y))
    (fail : (1-P)*(1-Q)*(1-R) <
      (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+r+L)+(h+e+U+D)) :
    Paid z E M s t u P Q R x y v a b c :=
  plain (weighted eps un dn ni nj nl nn on' rn hm h1 h2 h3 all c1 c2 c3
    a1 a2 a3 b1 b2 b3 fail)

lemma Paid.swap (pay : Paid z E M s t u P Q R x y v a b c) :
    Paid z E M t s u Q P R y x v b a c := by
  intro i j k w V A B C il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk vi vj vk vd
  have h := pay j i k w V B A C jl ju il iu kl ku wn wz
    (by linarith only [sm]) bn an cn (by linarith only [rs]) fj fi fk vj vi
    (by tauto) vd
  linarith only [h]

lemma Paid.last (pay : Paid z E M s t u P Q R x y v a b c) :
    Paid z E M s u t P R Q x v y a c b := by
  intro i j k w V A B C il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk vi vj vk vd
  have h := pay i k j w V A C B il iu kl ku jl ju wn wz
    (by linarith only [sm]) an cn bn (by linarith only [rs]) fi fk fj
    (by tauto) vk vj vd
  linarith only [h]

def Dim (z _E M s P x a : ℝ) :=
  0 < s ∧ s < 1 ∧ 0 ≤ P ∧ P < 1 ∧ 0 ≤ x ∧ 0 ≤ a ∧ s-P = M-x-a ∧
  s-P+x ≤ s ∧ grid z (s-P+x) ∧ (P = 0 ∨ z ≤ P) ∧ (P = 0 → x = 0) ∧
  (1-z < P → M = a)

lemma make_dim {p : ℝ} (zp : 0 < z) (ex : x ≤ E) (sp : 0 < s) (su : s+E < 1)
    (xn : 0 ≤ x) (an : 0 ≤ a) (pn : 0 ≤ p)
    (eq : s=p+(M-a)) (ep : P=p+x)
    (gp : P=0 ∨ z ≤ P) (ga : grid z (M-a)) : Dim z E M s P x a := by
  have g : s-P+x = M-a := by linarith only [eq,ep]
  have mn := ga.nonneg zp
  refine ⟨sp,by linarith only [xn,ex,su],by linarith only [pn,ep,xn],
    by linarith only [mn,ep,eq,ex,su],xn,an,by linarith only [g],
    by linarith only [ep,pn],by rw [g]; exact ga,gp,?_,?_⟩
  · intro e
    linarith only [pn,ep,xn,e]
  intro e
  obtain ⟨k,ck⟩ := ga
  by_cases u : k=0
  · simp only [u,Nat.cast_zero,zero_mul] at ck
    linarith only [ck]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr u
  linarith only [mul_le_mul_of_nonneg_right hk zp.le,eq,ck,ep,e,ex,su]

-- Fill the three intervals, using the least possible last weight.
private lemma negPick {f g h : ℝ} (fp : f ≤ P) (gq : g ≤ Q) (hr : h ≤ R)
    (small : f+g+h ≤ 1) (big : 1 ≤ P+Q+R) :
    ∃ i j k : ℝ, f ≤ i ∧ i ≤ P ∧ g ≤ j ∧ j ≤ Q ∧ h ≤ k ∧ k ≤ R ∧
      i+j+k = 1 ∧ k = max h (1-P-Q) := by
  let k := max h (1-P-Q)
  have hk : h ≤ k := le_max_left _ _
  have kR : k ≤ R := max_le hr (by linarith only [big])
  have kub : k ≤ 1-f-g := max_le (by linarith only [small]) (by linarith only [fp,gq])
  have klb : 1-P-Q ≤ k := le_max_right _ _
  let i := max f (1-k-Q)
  have fi : f ≤ i := le_max_left _ _
  have iP : i ≤ P := max_le fp (by linarith only [klb])
  have iub : i ≤ 1-k-g := max_le (by linarith only [kub]) (by linarith only [gq])
  have ilb : 1-k-Q ≤ i := le_max_right _ _
  exact ⟨i,1-k-i,k,fi,iP,by linarith only [iub],by linarith only [ilb],hk,kR,by ring,rfl⟩

-- At total initial price at most one the ordinary allocation suffices.
private lemma negPlain {i j k : ℝ}
    (zp : 0 < z) (zl : 3*z ≤ 1) (pl : P < 1) (ql : Q < 1) (rl : R < 1)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (i0 : 0 ≤ i) (ip : i ≤ P) (j0 : 0 ≤ j) (jq : j ≤ Q) (k0 : 0 ≤ k) (kr : k ≤ R)
    (sum : i+j+k = 1) :
    (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) < E := by
  have bound {X w : ℝ} (p : X < 1) (q : w ≤ X) :
      (1-z)*(1-X) ≤ 1-0-w+0-2*0 := by
    linarith only [q,mul_nonneg zp.le (sub_nonneg.mpr p.le)]
  have sq : (1-z)^2 ≤ 1-0-0 := by
    linarith only [mul_nonneg zp.le (show 0 ≤ 2-z by linarith only [zl])]
  have h := paid i j k 0 0 0 0 0 i0 ip j0 jq k0 kr le_rfl zp.le (by simpa using sum)
    le_rfl le_rfl le_rfl (by norm_num)
    (by simpa using i0) (by simpa using j0) (by simpa using k0)
    (Or.inr (Or.inr (bound pl ip))) (Or.inr (Or.inr (bound ql jq)))
    (Or.inr (Or.inr (bound rl kr))) sq
  linarith only [h,mul_nonneg (sub_nonneg.mpr ip) an,
    mul_nonneg (sub_nonneg.mpr jq) bn,mul_nonneg (sub_nonneg.mpr kr) cn]

private lemma negMixed {i j k : ℝ} (ul : u < 1) (ps : s ≤ P) (qt : t ≤ Q) (ur : R ≤ u)
    (fi : (1-t)*(1-u) ≤ i) (gj : (1-s)*(1-u) ≤ j) (kl : k ≤ (1-P)*(1-Q)) :
    (1-s)*(1-t)*(1-u) ≤ (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) := by
  linarith only [mul_nonneg (sub_nonneg.mpr fi) (sub_nonneg.mpr ps),
    mul_nonneg (sub_nonneg.mpr gj) (sub_nonneg.mpr qt),
    mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr ur),
    mul_nonneg (sub_nonneg.mpr ul.le)
      (mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr qt))]

private lemma negTangent {i j k : ℝ}
    (sl : s < 1) (tl : t < 1) (rl : R < 1) (ps : s ≤ P) (qt : t ≤ Q) (ru : u ≤ R)
    (fi : (1-t)*(1-u) ≤ i) (gj : (1-s)*(1-u) ≤ j) (hk : (1-s)*(1-t) ≤ k) :
    (1-s)*(1-t)*(1-u) ≤ (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) := by
  linarith only [mul_nonneg (sub_nonneg.mpr fi) (sub_nonneg.mpr ps),
    mul_nonneg (sub_nonneg.mpr gj) (sub_nonneg.mpr qt),
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ru),
    mul_nonneg (sub_nonneg.mpr sl.le)
      (mul_nonneg (sub_nonneg.mpr qt) (sub_nonneg.mpr ru)),
    mul_nonneg (sub_nonneg.mpr tl.le)
      (mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr ru)),
    mul_nonneg (sub_nonneg.mpr rl.le)
      (mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr qt))]

private lemma negShort (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (high : 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)) :
    s+t+u ≤ 3/2 := by
  by_contra! lt
  have h := mul_nonneg (sub_nonneg.mpr lt.le)
    (show 0 ≤ 3/2+(3-s-t-u) by linarith only [sl,tl,ul])
  linarith only [high,h,sq_nonneg (s-t),sq_nonneg (t-u),sq_nonneg (u-s)]

-- For d = V, rows one and two each absorb a share of the third-order
-- contribution. The remaining weight on row three is at most V / 2.
private lemma adjusted {i V : ℝ} (zp : 0 < z)
    (pp : 0 ≤ P) (pl : P < 1) (ps : s ≤ P) (iw : i ≤ s)
    (v0 : 0 ≤ V) (vl : V ≤ 1) :
    (1-z)*(1-P+V*P) ≤ 1-0-i+V-2*(V*(1-s)/2) := by
  linarith only [iw,mul_nonneg (sub_nonneg.mpr vl) (sub_nonneg.mpr ps),
    mul_nonneg zp.le (add_nonneg (sub_nonneg.mpr pl.le) (mul_nonneg v0 pp))]

set_option maxHeartbeats 1000000 in
private lemma negHeavy {i j k D I J : ℝ}
    (zp : 0 < z) (eps : 0 < 1-z)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (pl : P < 1) (ql : Q < 1) (rl : R < 1)
    (mn : 0 ≤ M) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (p : Weighted z E M s t u P Q R x y v a b c D I J)
    (total : D ≤ P*I+Q*J)
    (iw : i ≤ s) (jt : j ≤ t) (ku : k ≤ u) (ps : s ≤ P) (qt : t ≤ Q) (ru : u ≤ R)
    (ij : i+j ≤ 1) (ik : i+k ≤ 1) (jk : j+k ≤ 1)
    (sn : 0 ≤ s+t) (sm : s+t ≤ 1) (high : 1 < i+j+k) :
    (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) < E := by
  let V := i+j+k-1
  have sum : i+j+k = 1+V := by unfold V; ring
  have v0 : 0 ≤ V := sub_nonneg.mpr high.le
  have vi : V ≤ i := by linarith only [sum,jk]
  have vj : V ≤ j := by linarith only [sum,ik]
  have vk : V ≤ k := by linarith only [sum,ij]
  have vl : V ≤ 1 := (vi.trans iw).trans (ps.trans pl.le)
  have ip := iw.trans ps
  have jq := jt.trans qt
  have kr := ku.trans ru
  have a0 : 0 ≤ V*(1-s)/2 :=
    div_nonneg (mul_nonneg v0 (sub_nonneg.mpr (ps.trans pl.le))) (by norm_num)
  have b0 : 0 ≤ V*(1-t)/2 :=
    div_nonneg (mul_nonneg v0 (sub_nonneg.mpr (qt.trans ql.le))) (by norm_num)
  have c0 : 0 ≤ V*(s+t)/2 := div_nonneg (mul_nonneg v0 sn) (by norm_num)
  have ca := adjusted zp pp pl ps iw v0 vl
  have cb := adjusted zp qp ql qt jt v0 vl
  have cc : (1-z)*(1-R) ≤ 1-0-k+V-2*(V*(s+t)/2) := by
    linarith only [kr,mul_nonneg v0 (sub_nonneg.mpr sm),
      mul_nonneg zp.le (sub_nonneg.mpr rl.le)]
  have sq : (1-z)^2*(1-V) ≤ 1-0-V := by
    have sq' : (1-z)^2 ≤ 1 := by
      linarith only [mul_nonneg zp.le (show 0 ≤ 2-z by linarith only [eps])]
    linarith only [mul_le_mul_of_nonneg_right sq' (sub_nonneg.mpr vl)]
  have h := p i j k 0 V (V*(1-s)/2) (V*(1-t)/2) (V*(s+t)/2) V
    (mul_le_mul_of_nonneg_left total v0)
    (v0.trans vi) ip (v0.trans vj) jq (v0.trans vk) kr le_rfl zp.le
    (by simpa only [sub_zero] using sum)
    a0 b0 c0 (by ring) (add_nonneg (sub_nonneg.mpr vi) a0)
    (add_nonneg (sub_nonneg.mpr vj) b0) (add_nonneg (sub_nonneg.mpr vk) c0)
    (Or.inr (Or.inr ca)) (Or.inr (Or.inr cb)) (Or.inr (Or.inr cc)) sq
  linarith only [h,mul_nonneg v0 mn,mul_nonneg (sub_nonneg.mpr ip) an,
    mul_nonneg (sub_nonneg.mpr jq) bn,mul_nonneg (sub_nonneg.mpr kr) cn]

set_option maxHeartbeats 1600000 in
lemma priced_general {I J L D U n o r e h : ℝ}
    (eps : 0 < 1-z) (un : 0 ≤ U) (dn : 0 ≤ D)
    (ni : 0 ≤ I) (nj : 0 ≤ J) (nl : 0 ≤ L)
    (nn : 0 ≤ n) (on' : 0 ≤ o) (rn : 0 ≤ r)
    (hm : M = h+a+b+c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (all : e+x+y+v+n+o+r ≤ E)
    (c1 : Q=0 ∨ R=0 → I=0) (c2 : P=0 ∨ R=0 → J=0) (c3 : P=0 ∨ Q=0 → L=0)
    (a1 : (1-z)*(J+L+U)+D ≤ (1-z)^2*(E-e-x-o-r))
    (a2 : (1-z)*(I+L+U)+D ≤ (1-z)^2*(E-e-y-n-r))
    (a3 : (1-z)*(I+J+U)+D ≤ (1-z)^2*(E-e-v-n-o))
    (b1 : J+L+U ≤ (1-z)*(E-e-n-y-v))
    (b2 : I+L+U ≤ (1-z)*(E-e-o-x-v))
    (b3 : I+J+U ≤ (1-z)*(E-e-r-x-y))
    (fail : (1-P)*(1-Q)*(1-R) <
      (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+r+L)+(h+e+U+D))
    (total : D ≤ P*I+Q*J) (zp : 0 < z)
    (ds : Dim z E M s P x a) (dt : Dim z E M t Q y b) (du : Dim z E M u R v c)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (mn : a+b+c ≤ M) (st : s ≤ t) (tu : t ≤ u) (test : tests z E s t u) :
    Paid z E M s t u P Q R x y v a b c ∧
    ¬ (s ≤ P ∧ t ≤ Q ∧ u ≤ R ∧ 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)) := by
  have p := weighted eps un dn ni nj nl nn on' rn hm h1 h2 h3 all c1 c2 c3
    a1 a2 a3 b1 b2 b3 fail
  refine ⟨plain p,?_⟩
  rintro ⟨ps,qt,ru,high⟩
  obtain ⟨sp,sl,pp,pl,_,an,_⟩ := ds
  obtain ⟨tp,tl,qp,ql,_,bn,_⟩ := dt
  obtain ⟨up,ul,_,rl,_,cn,_⟩ := du
  have ij : (1-t)*(1-u)+(1-s)*(1-u) ≤ 1 := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr sl.le) up.le]
  have ik : (1-t)*(1-u)+(1-s)*(1-t) ≤ 1 := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr sl.le) tp.le]
  have jk : (1-s)*(1-u)+(1-s)*(1-t) ≤ 1 := by
    linarith only [f2,mul_nonneg sp.le (sub_nonneg.mpr tl.le)]
  have sm : s+t ≤ 1 := by linarith only [negShort sl tl ul high,st,tu]
  have heavy := negHeavy zp eps pp qp pl ql rl (by linarith only [mn,an,bn,cn]) an bn cn
    p total f1 f2 f3 ps qt ru ij ik jk (add_nonneg sp.le tp.le) sm high
  have bad := lt_of_le_of_lt (negTangent sl tl rl ps qt ru le_rfl le_rfl le_rfl) heavy
  have zero : grid z 0 := ⟨0,by simp⟩
  have nice := test 0 0 zero zero le_rfl sp.le tp.le up.le
  unfold chain at nice
  linarith only [nice,bad]

set_option maxHeartbeats 800000 in
private lemma nonpositive
    (zp : 0 < z) (zl : 3*z ≤ 1)
    (up : 0 < u) (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (excl : ¬ (s ≤ P ∧ t ≤ Q ∧ u ≤ R ∧ 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)))
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R)
    (pl : P < 1) (ql : Q < 1) (rl : R < 1) (big : 1 ≤ P+Q+R)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (ord : s-P ≤ t-Q) (paid : Paid z E M s t u P Q R x y v a b c)
    (low : t-Q ≤ 0) : (1-s)*(1-t)*(1-u) < E := by
  have ps : s ≤ P := sub_nonpos.mp (ord.trans low)
  have qt : t ≤ Q := sub_nonpos.mp low
  have f0 := mul_nonneg (sub_nonneg.mpr tl.le) (sub_nonneg.mpr ul.le)
  have g0 := mul_nonneg (sub_nonneg.mpr sl.le) (sub_nonneg.mpr ul.le)
  have h0 := mul_nonneg (sub_nonneg.mpr sl.le) (sub_nonneg.mpr tl.le)
  have ij : (1-t)*(1-u)+(1-s)*(1-u) ≤ 1 := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr sl.le) up.le]
  rcases le_total R u with ur|ru
  · obtain ⟨i,j,k,fi,ip,gj,jq,k0,kr,sum,eq⟩ :=
      negPick (f1.trans ps) (f2.trans qt) rp (by linarith only [ij]) big
    have kl : k ≤ (1-P)*(1-Q) := by
      rw [eq]
      exact max_le (mul_nonneg (sub_nonneg.mpr pl.le) (sub_nonneg.mpr ql.le))
        (by linarith only [mul_nonneg pp qp])
    exact lt_of_le_of_lt (negMixed ul ps qt ur fi gj kl)
      (negPlain zp zl pl ql rl an bn cn paid
        (f0.trans fi) ip (g0.trans gj) jq k0 kr sum)
  have small : (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t) ≤ 1 :=
    le_of_not_gt fun high => excl ⟨ps,qt,ru,high⟩
  obtain ⟨i,j,k,fi,ip,gj,jq,hk,kr,sum,_⟩ :=
    negPick (f1.trans ps) (f2.trans qt) (f3.trans ru) small big
  exact lt_of_le_of_lt (negTangent sl tl rl ps qt ru fi gj hk)
    (negPlain zp zl pl ql rl an bn cn paid
      (f0.trans fi) ip (g0.trans gj) jq (h0.trans hk) kr sum)

private lemma interpCell {r : ℝ} (zp : 0 < z) (pr : 0 < r) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ z ∧ grid z (r+a) ∧ grid z (r+a-z) ∧
      ∀ h : ℝ, grid z h → r ≤ h → r+a ≤ h := by
  let m := ⌈r/z⌉₊
  have mp : 0 < m := Nat.ceil_pos.mpr (div_pos pr zp)
  have h₁ : r ≤ (m:ℝ)*z := (div_le_iff₀ zp).mp (Nat.le_ceil _)
  have hu : (m:ℝ) < r/z+1 := Nat.ceil_lt_add_one (div_pos pr zp).le
  have h₂ : ((m:ℝ)-1)*z < r :=
    (lt_div_iff₀ zp).mp (by linarith only [hu])
  have e : r + ((m:ℝ)*z-r) = (m:ℝ)*z := by ring
  refine ⟨(m:ℝ)*z-r, sub_nonneg.mpr h₁, by linarith only [h₂], ?_, ?_, ?_⟩
  · exact ⟨m,e⟩
  · refine ⟨m-1, ?_⟩
    rw [e, Nat.cast_sub (show 1 ≤ m from mp), Nat.cast_one]
    ring
  · intro h gh rh
    obtain ⟨n,hn⟩ := gh
    have mn : m ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ zp).mpr (rh.trans_eq hn))
    rw [e,hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mn) zp.le

private lemma interpGap {l k : ℝ} (zp : 0 < z) (gl : grid z l)
    (gk : grid z k) (lt : l < k) : l ≤ k-z := by
  obtain ⟨m,rfl⟩ := gl
  obtain ⟨n,rfl⟩ := gk
  have mn : (m:ℝ) < n := (mul_lt_mul_iff_left₀ zp).mp lt
  have h : m < n := by exact_mod_cast mn
  have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from h)
  linarith only [mul_le_mul_of_nonneg_right h' zp.le]

set_option maxHeartbeats 1500000 in
private lemma interpMean (s t u z l k a b w : ℝ) :
    (z-a-b+w)*chain s t u (l+a) (k+b) +
    (a-w)*chain s t u (l+a-z) (k+b) +
    (b-w)*chain s t u (l+a) (k+b-z) +
    w*chain s t u (l+a-z) (k+b-z) =
      z*(chain s t u l k + a*(z-a) + (1-s+l)*b*(z-b) +
        ((1-t+k)+(1-u+k)-1+2*b-z)*(z*w-a*b)) := by
  unfold chain
  ring

private lemma interpAverage {l k : ℝ} (zp : 0 < z)
    (an : 0 ≤ a) (az : a ≤ z) (bn : 0 ≤ b) (bz : b ≤ z)
    (xl : grid z (l+a)) (xl' : grid z (l+a-z))
    (yk : grid z (k+b)) (yk' : grid z (k+b-z))
    (lk : l ≤ k) (xy : l+a ≤ k+b)
    (xs : l+a ≤ s) (yt : k+b ≤ t) (yu : k+b ≤ u)
    (test : tests z E s t u) :
    E ≤ chain s t u l k + a*(z-a) + (1-s+l)*b*(z-b) +
      ((1-t+k)+(1-u+k)-1+2*b-z)*(z*min a b-a*b) := by
  have w₀ : 0 ≤ z-a-b+min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      linarith only [bz]
    · rw [min_eq_right h]
      linarith only [az]
  have xz : l+a-z ≤ l+a := sub_le_self _ zp.le
  have yz : k+b-z ≤ k+b := sub_le_self _ zp.le
  have h₀ := mul_le_mul_of_nonneg_left (test _ _ xl yk xy xs yt yu) w₀
  have h₁ := mul_le_mul_of_nonneg_left
    (test _ _ xl' yk (xz.trans xy) (xz.trans xs) yt yu)
    (sub_nonneg.mpr (min_le_left a b))
  have h₂ : (b-min a b)*E ≤ (b-min a b)*chain s t u (l+a) (k+b-z) := by
    rcases lt_or_eq_of_le xy with lt|eq
    · exact mul_le_mul_of_nonneg_left
        (test _ _ xl yk' (interpGap zp xl yk lt) xs (yz.trans yt) (yz.trans yu))
        (sub_nonneg.mpr (min_le_right a b))
    · simp [min_eq_right (show b ≤ a by linarith only [eq,lk])]
  have h₃ := mul_le_mul_of_nonneg_left
    (test _ _ xl' yk' (sub_le_sub_right xy z) (xz.trans xs) (yz.trans yt) (yz.trans yu))
    (le_min an bn)
  apply le_of_mul_le_mul_left _ zp
  rw [← interpMean]
  calc
    z*E = (z-a-b+min a b)*E + (a-min a b)*E + (b-min a b)*E + min a b*E := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

private lemma interpCov (an : 0 ≤ a) (az : a ≤ z) (bn : 0 ≤ b) (bz : b ≤ z) :
    0 ≤ z*min a b-a*b ∧ z*min a b-a*b ≤ b*(z-b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    constructor
    · linarith only [mul_nonneg an (sub_nonneg.mpr bz)]
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr bz)]
  · rw [min_eq_right h]
    constructor
    · linarith only [mul_nonneg bn (sub_nonneg.mpr az)]
    · linarith only [mul_le_mul_of_nonneg_right h bn]

private lemma interpOrdinary {L v : ℝ} (pp : 0 ≤ P) (zl : z ≤ 1)
    (bn : 0 ≤ b) (vn : 0 ≤ v) (vb : v ≤ b*(z-b)) (hb : L ≤ P+b) :
    (1-P)*b*(z-b) + L*v ≤ z*b := by
  have hh := (mul_le_mul_of_nonneg_right hb vn).trans
    (mul_le_mul_of_nonneg_left vb (add_nonneg pp bn))
  linarith only [hh, mul_nonneg (sq_nonneg b) (show 0 ≤ 1-z+b by linarith only [zl,bn])]

private lemma interpSpecial {L v : ℝ} (pmax : P ≤ 1-z) (qmax : Q ≤ 1-z)
    (bn : 0 ≤ b) (vn : 0 ≤ v) (vb : v ≤ b*(z-b)) (hb : L ≤ 1-Q+b-z) :
    (1-P)*b*(z-b) + L*v ≤ (1-P)*(1-Q)*b := by
  have hq : 0 ≤ 1-Q+b-z := by linarith only [qmax,bn]
  have hp : 0 ≤ 1-P+b-z := by linarith only [pmax,bn]
  have hh := (mul_le_mul_of_nonneg_right hb vn).trans (mul_le_mul_of_nonneg_left vb hq)
  linarith only [hh, mul_nonneg bn (mul_nonneg hp hq)]

set_option maxHeartbeats 500000 in
private lemma interpNonpositive {k : ℝ} (zp : 0 < z) (sl : s < 1)
    (sp : 0 < s) (tp : 0 < t) (up : 0 < u)
    (f1 : (1-t)*(1-u) ≤ s) (pl : P < 1) (low : s-P ≤ 0)
    (bn : 0 ≤ b) (bz : b ≤ z) (yk : grid z (k+b)) (yk' : grid z (k+b-z))
    (yt : k+b ≤ t) (yu : k+b ≤ u) (test : tests z E s t u) :
    E ≤ chain s t u (s-P) k + (1-P)*z*b := by
  have g₀ : grid z 0 := ⟨0,by simp⟩
  have h₀ : E ≤ (1-s)*s := by
    have h : E ≤ (1-s)*((1-t)*(1-u)) := by
      simpa [chain] using test _ _ g₀ g₀ le_rfl sp.le tp.le up.le
    exact h.trans (mul_le_mul_of_nonneg_left f1 (sub_nonneg.mpr sl.le))
  have kn : 0 ≤ k+b-z := by
    obtain ⟨n,hn⟩ := yk'
    rw [hn]
    positivity
  have yz : k+b-z ≤ k+b := sub_le_self _ zp.le
  have h₁ := test _ _ g₀ yk (kn.trans yz) sp.le yt yu
  have h₂ := test _ _ g₀ yk' kn sp.le (yz.trans yt) (yz.trans yu)
  have h₃ : E ≤ (1-s)*((1-t+k)*(1-u+k)-k+b*(z-b)) := by
    apply le_of_mul_le_mul_left _ zp
    calc
      z*E = (z-b)*E+b*E := by ring
      _ ≤ (z-b)*chain s t u 0 (k+b) + b*chain s t u 0 (k+b-z) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr bz))
          (mul_le_mul_of_nonneg_left h₂ bn)
      _ = _ := by unfold chain; ring
  have h₄ : E ≤ (1-P)*((1-t+k)*(1-u+k)-k+b*(z-b)) + (P-s)*s := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr sl)
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr pl.le),
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ P-s by linarith only [low])]
  unfold chain
  linarith only [h₄, sq_nonneg (s-P), mul_nonneg (sub_nonneg.mpr pl.le) (sq_nonneg b)]

private lemma interpPositive (zp : 0 < z) (pp : 0 ≤ P) (qp : 0 ≤ Q)
    (big : 1 ≤ P+Q+R) (xn : 0 ≤ x) (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R)
    (sx : s-P+x ≤ s) (gx : grid z (s-P+x)) (pos : 0 < s-P)
    (pmax : P ≤ 1-z) (qmax : Q ≤ 1-z) (bn : 0 ≤ b) (bz : b ≤ z)
    (yk : grid z (t-Q+b)) (yk' : grid z (t-Q+b-z))
    (yt : t-Q+b ≤ t) (yu : t-Q+b ≤ u) (test : tests z E s t u) :
    E ≤ chain s t u (s-P) (t-Q) +
      (if R = 0 then z*x + (1-P)*(1-Q)*b else z*(x+b)) := by
  obtain ⟨a,an,az,xl,xl',least⟩ := interpCell zp pos
  have xs := (least _ gx (le_add_of_nonneg_right xn)).trans sx
  have xy := least _ yk (ord.trans (le_add_of_nonneg_right bn))
  have ax : a ≤ x := by linarith only [least _ gx (le_add_of_nonneg_right xn)]
  have ha : a*(z-a) ≤ z*x := by
    linarith only [sq_nonneg a, mul_le_mul_of_nonneg_left ax zp.le]
  have h := interpAverage zp an az bn bz xl xl' yk yk' ord xy xs yt yu test
  rw [show 1-s+(s-P) = 1-P by ring] at h
  obtain ⟨vn,vb⟩ := interpCov an az bn bz
  by_cases r : R = 0
  · rw [if_pos r]
    have hl : (1-t+(t-Q))+(1-u+(t-Q))-1+2*b-z ≤ 1-Q+b-z := by
      linarith only [yu]
    linarith only [h, ha, interpSpecial pmax qmax bn vn vb hl]
  · rw [if_neg r]
    have hl : (1-t+(t-Q))+(1-u+(t-Q))-1+2*b-z ≤ P+b := by
      linarith only [top,big,bz]
    have zl : z ≤ 1 := by linarith only [qmax,qp]
    linarith only [h, ha, interpOrdinary pp zl bn vn vb hl]

-- A ceiling is bounded by the shared load, even when the row length
-- itself is not a grid point. Use the top shared load for the second
-- ceiling as well as its own row's shared load.
lemma interpolate
    (zp : 0 < z) (sl : s < 1)
    (sp : 0 < s) (tp : 0 < t) (up : 0 < u)
    (f1 : (1-t)*(1-u) ≤ s)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (pl : P < 1) (big : 1 ≤ P+Q+R)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R) (pos : 0 < t-Q)
    (sx : s-P+x ≤ s) (ty : t-Q+y ≤ t) (uv : u-R+v ≤ u)
    (gx : grid z (s-P+x)) (gy : grid z (t-Q+y)) (gv : grid z (u-R+v))
    (qmax : Q ≤ 1-z) (pmax : 1-z < P → s-P ≤ 0)
    (test : tests z E s t u) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ y ∧ (R = 0 → d ≤ (u-R)-(t-Q)) ∧
    E ≤ chain s t u (s-P) (t-Q) +
      (if 1-z < P then (1-P)*z*d
       else if R = 0 then z*x + (1-P)*(1-Q)*d else z*(x+d)) := by
  obtain ⟨d,dn,dz,yk,yk',least⟩ := interpCell zp pos
  have yt := (least _ gy (le_add_of_nonneg_right yn)).trans ty
  have yu := (least _ gv (top.trans (le_add_of_nonneg_right vn))).trans uv
  have dy : d ≤ y := by linarith only [least _ gy (le_add_of_nonneg_right yn)]
  refine ⟨d,dn,dy,?_,?_⟩
  · intro r
    linarith only [yu,r]
  by_cases low : s-P ≤ 0
  · have h := interpNonpositive zp sl sp tp up f1 pl low dn dz yk yk' yt yu test
    by_cases p : 1-z < P
    · rw [if_pos p]
      exact h
    rw [if_neg p]
    by_cases r : R = 0
    · rw [if_pos r]
      have cmp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show z ≤ 1-Q by linarith only [qmax])
          (sub_nonneg.mpr pl.le)) dn
      linarith only [h,cmp,mul_nonneg zp.le xn]
    · rw [if_neg r]
      linarith only [h,mul_nonneg zp.le xn,mul_nonneg (mul_nonneg pp zp.le) dn]
  have p : ¬1-z < P := fun hp => low (pmax hp)
  rw [if_neg p]
  exact interpPositive zp pp qp big xn ord top sx gx (lt_of_not_ge low) (le_of_not_gt p)
    qmax dn dz yk yk' yt yu test

private lemma positive_cov {i V A : ℝ}
    (h : Q = 0 ∨ R = 0 ∨ i+2*A ≤ V+(1-z)*P) :
    Q = 0 ∨ R = 0 ∨ (1-z)*(1-P) ≤ 1-z-i+V-2*A := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by linarith only [h]))

-- Subtract the chain at the ordered real loads from the weighted cut.
set_option maxHeartbeats 800000 in
private lemma positive_pay (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (h3 : u-R = M-v-c)
    (i j k V A B C : ℝ)
    (ip : 0 ≤ i) (il : i ≤ P) (jp : 0 ≤ j) (jl : j ≤ Q) (kp : 0 ≤ k) (kl : k ≤ R)
    (total : i+j+k = 1-z+V)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (cp : 0 ≤ C) (rev : A+B+C = V)
    (fa : 0 ≤ i-V+A) (fb : 0 ≤ j-V+B) (fc : 0 ≤ k-V+C)
    (ca : Q = 0 ∨ R = 0 ∨ i+2*A ≤ V+(1-z)*P)
    (cb : P = 0 ∨ R = 0 ∨ j+2*B ≤ V+(1-z)*Q)
    (cc : P = 0 ∨ Q = 0 ∨ k+2*C ≤ V+(1-z)*R)
    (vl : V ≤ (1-z)*z) :
    chain s t u (s-P) (t-Q) + z*(x+y+v) + (V-z)*(v+c) +
      (P-i)*a + (Q-j)*b + (R-k)*c +
      (i-P)*((u-R)-(s-P)) + (j-(1-P)*Q)*((u-R)-(t-Q)) < E := by
  have val := paid i j k z V A B C ip il jp jl kp kl zp.le le_rfl total
    ap bp cp rev fa fb fc (positive_cov ca) (positive_cov cb) (positive_cov cc)
    (by linarith only [vl])
  have ek : k = 1-z+V-i-j := by linarith only [total]
  have em : M = (u-R)+(v+c) := by linarith only [h3]
  rw [em, ek] at val
  rw [ek]
  unfold chain
  linarith only [val]

set_option maxHeartbeats 600000 in
private lemma positive_forward (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (ep : 0 ≤ 1-z) (h3 : u-R = M-v-c)
    (i j k : ℝ)
    (ip : 0 ≤ i) (il : i ≤ P) (jp : 0 ≤ j) (jl : j ≤ Q) (kp : 0 ≤ k) (kl : k ≤ R)
    (total : i+j+k = 1-z)
    (ca : Q = 0 ∨ R = 0 ∨ i ≤ (1-z)*P)
    (cb : P = 0 ∨ R = 0 ∨ j ≤ (1-z)*Q)
    (cc : P = 0 ∨ Q = 0 ∨ k ≤ (1-z)*R) :
    chain s t u (s-P) (t-Q) + z*(x+y-c) + (P-i)*a + (Q-j)*b + (R-k)*c +
      (i-P)*((u-R)-(s-P)) + (j-(1-P)*Q)*((u-R)-(t-Q)) < E := by
  have val := positive_pay paid zp h3 i j k 0 0 0 0 ip il jp jl kp kl
    (by simpa only [add_zero] using total) le_rfl le_rfl le_rfl (by simp)
    (by simpa only [sub_zero, add_zero] using ip)
    (by simpa only [sub_zero, add_zero] using jp)
    (by simpa only [sub_zero, add_zero] using kp)
    (by simpa only [mul_zero, add_zero, zero_add] using ca)
    (by simpa only [mul_zero, add_zero, zero_add] using cb)
    (by simpa only [mul_zero, add_zero, zero_add] using cc)
    (mul_nonneg ep zp.le)
  linarith only [val]

-- Allocate the reverse weights, filling the third coordinate first.
private lemma positive_split {V k : ℝ}
    (vp : 0 ≤ V) (kp : 0 ≤ k) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (total : V ≤ a+b+c) (last : V-k ≤ c) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C = V ∧
      A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ V-k ≤ C := by
  let C := min V c
  have cp : 0 ≤ C := le_min vp cn
  have cv : C ≤ V := min_le_left V c
  have cl : V-k ≤ C := le_min (by linarith only [kp]) last
  have room : V-(a+b) ≤ C :=
    le_min (by linarith only [an, bn]) (by linarith only [total])
  let A := min (V-C) a
  have ap : 0 ≤ A := le_min (sub_nonneg.mpr cv) an
  have av : A ≤ V-C := min_le_left (V-C) a
  have al : V-C-b ≤ A :=
    le_min (by linarith only [bn]) (by linarith only [room])
  exact ⟨A, V-C-A, C, ap, sub_nonneg.mpr av, cp, by ring,
    min_le_right (V-C) a, by linarith only [al], min_le_right V c, cl⟩

set_option maxHeartbeats 600000 in
private lemma positive_prices (zp : 0 < z) (big : 1 ≤ P+Q+R)
    (gp : z ≤ P) (gq : z ≤ Q) (gr : z ≤ R) (pm : P ≤ 1-z) (qm : Q ≤ 1-z) :
    ∃ j k : ℝ, (1-z)*z ≤ j ∧ j ≤ Q ∧ 0 ≤ k ∧ k+z^2 ≤ R ∧
      P+j+k = 1-z+(1-z)*z ∧ (1-P)*Q ≤ j := by
  let j := min Q (1-z+(1-z)*z-P)
  have dp : z ≤ 1-P := by linarith only [pm]
  have dq : z ≤ 1-Q := by linarith only [qm]
  have prod : z*z ≤ (1-P)*(1-Q) := mul_le_mul dp dq zp.le (zp.le.trans dp)
  have jv : (1-z)*z ≤ j :=
    le_min (by linarith only [gq, sq_nonneg z]) (by linarith only [pm])
  have jq : j ≤ Q := min_le_left Q (1-z+(1-z)*z-P)
  have ju : j ≤ 1-z+(1-z)*z-P := min_le_right Q (1-z+(1-z)*z-P)
  have ep : 0 ≤ 1-z := le_trans (zp.le.trans gq) qm
  have plow : 1-z+(1-z)*z-P+z^2-R ≤ j :=
    le_min (by linarith only [big]) (by linarith only [gr, mul_nonneg ep zp.le])
  have pp : 0 ≤ P := zp.le.trans gp
  have bound : (1-P)*Q ≤ j :=
    le_min (by linarith only [mul_nonneg pp (zp.le.trans gq)]) (by linarith only [prod])
  exact ⟨j, 1-z+(1-z)*z-P-j, jv, jq, sub_nonneg.mpr ju,
    by linarith only [plow], by ring, bound⟩

set_option maxHeartbeats 800000 in
private lemma positive_reverse {j k : ℝ}
    (zp : 0 < z) (ep : 0 ≤ 1-z) (big : 1 ≤ P+Q+R)
    (pm : P ≤ 1-z) (qm : Q ≤ 1-z) (rm : R ≤ 1-z) (gr : z ≤ R)
    (jl : j ≤ Q) (kp : 0 ≤ k) (kl : k ≤ R) (total : P+j+k = 1-z+(1-z)*z) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C = (1-z)*z ∧
      0 ≤ k-(1-z)*z+C ∧ P+2*A ≤ (1-z)*z+(1-z)*P ∧
      j+2*B ≤ (1-z)*z+(1-z)*Q ∧ k+2*C ≤ (1-z)*z+(1-z)*R := by
  have an : 0 ≤ ((1-z)*z+(1-z)*P-P)/2 := by
    linarith only [mul_le_mul_of_nonneg_left pm zp.le]
  have bn : 0 ≤ ((1-z)*z+(1-z)*Q-j)/2 := by
    linarith only [jl, mul_le_mul_of_nonneg_left qm zp.le]
  have cn : 0 ≤ ((1-z)*z+(1-z)*R-k)/2 := by
    linarith only [kl, mul_le_mul_of_nonneg_left rm zp.le]
  obtain ⟨A, B, C, ap, bp, cp, rev, ca, cb, cc, last⟩ :=
    positive_split (mul_nonneg ep zp.le) kp an bn cn
      (by linarith only [total, mul_le_mul_of_nonneg_left big ep])
      (by linarith only [kp, mul_le_mul_of_nonneg_left gr ep])
  exact ⟨A, B, C, ap, bp, cp, rev, by linarith only [last],
    by linarith only [ca], by linarith only [cb], by linarith only [cc]⟩

set_option maxHeartbeats 800000 in
private lemma positive_full {d : ℝ}
    (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (ep : 0 ≤ 1-z) (big : 1 ≤ P+Q+R)
    (gp : z ≤ P) (gq : z ≤ Q) (gr : z ≤ R)
    (pm : P ≤ 1-z) (qm : Q ≤ 1-z) (rm : R ≤ 1-z)
    (vn : 0 ≤ v) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (h3 : u-R = M-v-c) (top : t-Q ≤ u-R) (dy : d ≤ y) :
    chain s t u (s-P) (t-Q) + z*(x+d) < E := by
  obtain ⟨j, k, jv, jl, kp, kg, total, low⟩ := positive_prices zp big gp gq gr pm qm
  have kl : k ≤ R := by linarith only [kg, sq_nonneg z]
  obtain ⟨A, B, C, ap, bp, cp, rev, fc, ca, cb, cc⟩ :=
    positive_reverse zp ep big pm qm rm gr jl kp kl total
  have jp : 0 ≤ j := (mul_nonneg ep zp.le).trans jv
  have fa : 0 ≤ P-(1-z)*z+A := by linarith only [ap, gp, sq_nonneg z]
  have fb : 0 ≤ j-(1-z)*z+B := by linarith only [bp, jv]
  have val := positive_pay paid zp h3 P j k ((1-z)*z) A B C
    (zp.le.trans gp) le_rfl jp jl kp kl total ap bp cp rev fa fb fc
    (Or.inr (Or.inr ca)) (Or.inr (Or.inr cb)) (Or.inr (Or.inr cc)) le_rfl
  have cv := mul_nonneg (mul_nonneg ep zp.le) vn
  have cb' := mul_nonneg (sub_nonneg.mpr jl) bn
  have cc' := mul_nonneg (show 0 ≤ R-k-z^2 by linarith only [kg]) cn
  have gap := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr top)
  linarith only [val, cv, cb', cc', gap, mul_le_mul_of_nonneg_left dy zp.le]

-- The third load is on the grid, so its gap to the second pays for d.
set_option maxHeartbeats 600000 in
private lemma positive_zero_last {d : ℝ}
    (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (ep : 0 ≤ 1-z) (big : 1 ≤ P+Q+R)
    (pp : 0 ≤ P) (pl : P < 1) (ql : Q < 1) (pm : P ≤ 1-z)
    (bn : 0 ≤ b) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (hr : R = 0) (hv : v = 0) (dist : d ≤ (u-R)-(t-Q)) :
    chain s t u (s-P) (t-Q) + (z*x + (1-P)*(1-Q)*d) < E := by
  subst R
  have jl : 1-z-P ≤ Q := by linarith only [big, zp]
  have val := positive_forward paid zp ep h3 P (1-z-P) 0
    pp le_rfl (sub_nonneg.mpr pm) jl le_rfl le_rfl (by ring)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by simp)))
  have dpq := mul_nonneg (sub_nonneg.mpr pl.le) (sub_nonneg.mpr ql.le)
  have extra := mul_nonneg (show 0 ≤ P+Q-1 by linarith only [big]) bn
  have diff : (u-0)-(t-Q) = y+b-c := by linarith only [h2, h3, hv]
  linarith only [val, extra, mul_le_mul_of_nonneg_left dist dpq,
    congrArg (fun r : ℝ => z*r) diff]

set_option maxHeartbeats 600000 in
private lemma positive_zero_first {d : ℝ}
    (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (ep : 0 ≤ 1-z) (big : 1 ≤ P+Q+R)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (pm : P ≤ 1-z) (qm : Q ≤ 1-z)
    (cn : 0 ≤ c) (h3 : u-R = M-v-c) (top : t-Q ≤ u-R)
    (empty : P = 0 ∨ Q = 0) (dy : d ≤ y) :
    chain s t u (s-P) (t-Q) + z*(x+d) < E := by
  have kp : 0 ≤ 1-z-P-Q := by
    rcases empty with h | h <;> linarith only [h, pm, qm]
  have kl : 1-z-P-Q ≤ R := by linarith only [big, zp]
  have val := positive_forward paid zp ep h3 P Q (1-z-P-Q)
    pp le_rfl qp le_rfl kp kl (by ring)
    (by rcases empty with h | h <;> simp [h])
    (by rcases empty with h | h <;> simp [h])
    (by rcases empty with h | h <;> simp [h])
  have extra := mul_nonneg (show 0 ≤ P+Q+R-1 by linarith only [big]) cn
  have gap := mul_nonneg (mul_nonneg pp qp) (sub_nonneg.mpr top)
  linarith only [val, extra, gap, mul_le_mul_of_nonneg_left dy zp.le]

set_option maxHeartbeats 800000 in
private lemma positive_large {d : ℝ}
    (paid : Paid z E M s t u P Q R x y v a b c)
    (zp : 0 < z) (ep : 0 ≤ 1-z) (big : 1 ≤ P+Q+R)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R) (pl : P < 1) (qm : Q ≤ 1-z)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v)
    (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c) (large : 1-z < P)
    (isolated : s-P = -x ∧ b = 0 ∧ c = 0 ∧ M = a) (dy : d ≤ y) :
    chain s t u (s-P) (t-Q) + (1-P)*z*d < E := by
  have dp := sub_nonneg.mpr pl.le
  have shrink (r : ℝ) (rn : 0 ≤ r) : (1-z)*r ≤ r := by
    linarith only [mul_nonneg zp.le rn]
  let j := (1-z)*min Q (1-P)
  have jp : 0 ≤ j := mul_nonneg ep (le_min qp dp)
  have jq : j ≤ (1-z)*Q := mul_le_mul_of_nonneg_left (min_le_left Q (1-P)) ep
  have ju : j ≤ (1-z)*(1-P) := mul_le_mul_of_nonneg_left (min_le_right Q (1-P)) ep
  have kp := sub_nonneg.mpr ju
  have kr : (1-z)*(1-P)-j ≤ (1-z)*R := by
    have lo : 1-P-R ≤ min Q (1-P) :=
      le_min (by linarith only [big]) (by linarith only [rp])
    dsimp [j]
    linarith only [mul_le_mul_of_nonneg_left lo ep]
  have val := positive_forward paid zp ep h3 ((1-z)*P) j ((1-z)*(1-P)-j)
    (mul_nonneg ep pp) (shrink P pp) jp (jq.trans (shrink Q qp))
    kp (kr.trans (shrink R rp)) (by ring)
    (Or.inr (Or.inr le_rfl)) (Or.inr (Or.inr jq)) (Or.inr (Or.inr kr))
  obtain ⟨hs, hb, hc, hm⟩ := isolated
  have gap1 : (u-R)-(s-P) = a+x-v := by linarith only [hs, h3, hc, hm]
  have gap2 : (u-R)-(t-Q) = y-v := by linarith only [h2, h3, hb, hc]
  rw [hb, hc, gap1, gap2] at val
  have cy : (1-P)*z ≤ z+j-(1-P)*Q := by
    linarith only [jp, large, mul_le_mul_of_nonneg_left qm dp]
  have cv : 0 ≤ z+((1-z)*(1-P)-j)-(1-P)*(1-Q) := by
    linarith only [kp, large, mul_nonneg dp qp]
  linarith only [val, mul_nonneg (mul_nonneg dp zp.le) xn,
    mul_nonneg cv vn, mul_le_mul_of_nonneg_right cy yn,
    mul_le_mul_of_nonneg_left dy (mul_nonneg dp zp.le)]

lemma positive
    (zp : 0 < z) (zl : 3*z ≤ 1)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R)
    (pl : P < 1) (ql : Q < 1) (big : 1 ≤ P+Q+R)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v)
    (bn : 0 ≤ b) (cn : 0 ≤ c)
    (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (top : t-Q ≤ u-R)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (gp : P = 0 ∨ z ≤ P) (gq : Q = 0 ∨ z ≤ Q) (gr : R = 0 ∨ z ≤ R)
    (qmax : Q ≤ 1-z) (rmax : R ≤ 1-z)
    (pmax : 1-z < P → s-P = -x ∧ b = 0 ∧ c = 0 ∧ M = a)
    (pv : R = 0 → v = 0)
    (d : ℝ) (dy : d ≤ y) (dist : R = 0 → d ≤ (u-R)-(t-Q)) :
    chain s t u (s-P) (t-Q) +
      (if 1-z < P then (1-P)*z*d
       else if R = 0 then z*x + (1-P)*(1-Q)*d else z*(x+d)) < E := by
  have ep : 0 ≤ 1-z := by linarith only [zl]
  by_cases large : 1-z < P
  · rw [if_pos large]
    exact positive_large paid zp ep big pp qp rp pl qmax xn yn vn h2 h3 large (pmax large) dy
  have pm : P ≤ 1-z := le_of_not_gt large
  rw [if_neg large]
  by_cases hr : R = 0
  · rw [if_pos hr]
    exact positive_zero_last paid zp ep big pp pl ql pm bn h2 h3 hr (pv hr) (dist hr)
  rw [if_neg hr]
  by_cases empty : P = 0 ∨ Q = 0
  · exact positive_zero_first paid zp ep big pp qp pm qmax cn h3 top empty dy
  have pg : z ≤ P := gp.resolve_left (fun h => empty (Or.inl h))
  have qg : z ≤ Q := gq.resolve_left (fun h => empty (Or.inr h))
  have rg : z ≤ R := gr.resolve_left hr
  exact positive_full paid zp ep big pg qg rg pm qmax rmax vn bn cn h3 top dy

lemma aligned (zp : 0 < z) (zl : 3*z ≤ 1)
    (ds : Dim z E M s P x a) (dt : Dim z E M t Q y b) (du : Dim z E M u R v c)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (excl : ¬ (s ≤ P ∧ t ≤ Q ∧ u ≤ R ∧ 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)))
    (mn : a+b+c ≤ M) (big : 1 ≤ P+Q+R)
    (pay : Paid z E M s t u P Q R x y v a b c)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R) (test : tests z E s t u) : False := by
  obtain ⟨sp,sl,pp,pl,xn,an,h1,sx,gx,gp,_,lp⟩ := ds
  obtain ⟨tp,tl,qp,ql,yn,bn,h2,ty,gy,gq,_,lq⟩ := dt
  obtain ⟨up,ul,rp,rl,vn,cn,h3,uv,gv,gr,pv,lr⟩ := du
  rcases le_or_gt (t-Q) 0 with low|pos
  · have zero : grid z 0 := ⟨0,by simp⟩
    have nice : E ≤ (1-s)*(1-t)*(1-u) := by
      have q := test 0 0 zero zero le_rfl sp.le tp.le up.le
      unfold chain at q
      linarith only [q]
    exact (nonpositive zp zl up sl tl ul f1 f2 f3 excl pp qp rp pl ql rl big an bn cn ord pay low).not_ge nice
  have qm : Q ≤ 1-z := by
    by_contra! u1
    linarith only [lq u1,h2,pos,yn]
  have rm : R ≤ 1-z := by
    by_contra! u1
    linarith only [lr u1,h3,pos,top,vn]
  have pm (p : 1-z < P) : s-P = -x ∧ b = 0 ∧ c = 0 ∧ M = a := by
    have m := lp p
    exact ⟨by linarith only [m,h1],by linarith only [m,mn,bn,cn],
      by linarith only [m,mn,bn,cn],m⟩
  obtain ⟨d,_,dy,dist,bound⟩ := interpolate zp sl sp tp up f1 pp qp pl big xn yn vn
    ord top pos sx ty uv gx gy gv qm (fun p => by linarith only [(pm p).1,xn]) test
  exact (positive zp zl pp qp rp pl ql big xn yn vn bn cn h2 h3 top pay
    gp gq gr qm rm pm pv d dy dist).not_ge bound

set_option maxHeartbeats 900000 in
lemma sorted (zp : 0 < z) (zl : 3*z ≤ 1) (_en : 0 ≤ E)
    (ds : Dim z E M s P x a) (dt : Dim z E M t Q y b) (du : Dim z E M u R v c)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (excl : ¬ (s ≤ P ∧ t ≤ Q ∧ u ≤ R ∧ 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)))
    (mn : a+b+c ≤ M) (big : 1 ≤ P+Q+R)
    (pay : Paid z E M s t u P Q R x y v a b c)
    (st : s ≤ t) (su : s ≤ u) (test : tests z E s t u) : False := by
  have ff1 : (1-u)*(1-t) ≤ s := by rwa [mul_comm]
  have ff2 : (1-u)*(1-s) ≤ t := by rwa [mul_comm]
  have ff3 : (1-t)*(1-s) ≤ u := by rwa [mul_comm]
  have ts := test.shift st
  have us := test.last.shift su
  rcases le_total (s-P) (t-Q) with st'|ts'
  · rcases le_total (t-Q) (u-R) with tu'|ut'
    · exact aligned zp zl ds dt du f1 f2 f3 excl mn big pay st' tu' test
    rcases le_total (s-P) (u-R) with su'|us'
    · exact aligned zp zl ds du dt ff1 f3 f2
        (by rintro ⟨i,j,k,g⟩; exact excl ⟨i,k,j,by linarith only [g]⟩)
        (by linarith only [mn])
        (by linarith only [big]) pay.last su' ut' test.last
    exact aligned zp zl du ds dt f3 ff1 ff2
      (by rintro ⟨i,j,k,g⟩; exact excl ⟨j,k,i,by linarith only [g]⟩)
      (by linarith only [mn])
      (by linarith only [big]) pay.last.swap us' st' us
  rcases le_total (s-P) (u-R) with su'|us'
  · exact aligned zp zl dt ds du f2 f1 ff3
      (by rintro ⟨i,j,k,g⟩; exact excl ⟨j,i,k,by linarith only [g]⟩)
      (by linarith only [mn])
      (by linarith only [big]) pay.swap ts' su' ts
  rcases le_total (t-Q) (u-R) with tu'|ut'
  · exact aligned zp zl dt du ds ff2 ff3 f1
      (by rintro ⟨i,j,k,g⟩; exact excl ⟨k,i,j,by linarith only [g]⟩)
      (by linarith only [mn])
      (by linarith only [big]) pay.swap.last tu' us' ts.last
  exact aligned zp zl du dt ds ff3 ff2 ff1
    (by rintro ⟨i,j,k,g⟩; exact excl ⟨k,j,i,by linarith only [g]⟩)
    (by linarith only [mn])
    (by linarith only [big]) pay.last.swap.last ut' ts' us.last

end
end ColoringFreeHigh


namespace ColoringFreeCuts
open ColoringProjection ColoringDiff Finset

private lemma reduced {n : ℕ} {F : Finset (Finset (Fin n))}
    {z : ℝ} {W V U : Finset (Fin n) → ℝ} (R S T : Finset (Fin n))
    (r : Rec F z W) (v : Rec (insert T (insert S (insert R F))) z V)
    (w : Rec (insert S (insert R F)) z U) (pos : ∀ A, 0 < W A) :
    let G := base R S T
    let X := solo R S T
    let Y := solo S R T
    let C := pair T R S
    U (univ \ T) / W G = (1 - mass F W z G X)*(1 - mass F W z G Y) -
      (mass F W z G C + cross F W z G X Y) := by
  intro G X Y C
  have same : V (univ \ T) = U (univ \ T) := by
    refine unchanged v w ?_
    intro x hx y _
    simp only [ColoringScan.N,filter_insert,(mem_sdiff.mp hx).2,if_false]
  let K := insert T (insert S (insert R F))
  have dGX : Disjoint G X := by
    rw [disjoint_left]; intro i
    simp only [G,X,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have dGY : Disjoint G Y := by
    rw [disjoint_left]; intro i
    simp only [G,Y,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have dYX : Disjoint Y X := by
    rw [disjoint_left]; intro i
    simp only [X,Y,solo,mem_sdiff,mem_union]; tauto
  have sGG : sep K F G G := by
    intro x hx y hy
    simp only [K,G,nearby,base,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sXG : sep K F X G := by
    intro x hx y hy
    simp only [K,G,X,nearby,base,solo,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sYG : sep K F Y G := by
    intro x hx y hy
    simp only [K,G,Y,nearby,base,solo,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sXY : sep K F X Y := by
    intro x hx y hy
    simp only [K,X,Y,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cX : clique K X := by
    intro x hx y hy
    simp only [K,X,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cY : clique K Y := by
    intro x hx y hy
    simp only [K,Y,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cC : clique K C := by
    intro x hx y hy
    simp only [K,C,nearby,pair,mem_sdiff,mem_inter] at hx hy ⊢; tauto
  have dC : Disjoint (G ∪ Y ∪ X) C := by
    rw [disjoint_left]; intro i
    simp only [G,X,Y,C,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have lC (x : Fin n) (hx : x ∈ C) :
      (G ∪ Y ∪ X) \ ColoringScan.N K x = G \ ColoringScan.N F x := by
    ext y
    simp only [K,G,X,Y,C,nearby,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢
    tauto
  have whole : G ∪ Y ∪ X ∪ C = univ \ T := by
    ext x
    simp only [G,X,Y,C,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  rw [← same,← whole,eval_last v r sGG dC cC lC,
    eval_two_base v r pos sGG dGX dGY dYX cX cY sXG sYG sXY,cost_both]
  ring

private lemma adjusted {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {q z u : ℝ} {V W : Finset (Fin n) → ℝ}
    (recW : Rec (insert S (insert R F)) (q*z) W) (posW : ∀ A, 0 < W A)
    (vr : Rec (insert T (insert S (insert R F))) (q*z) V)
    (fail : 1-q*u < charge (insert S (insert R F)) W (q*z) (univ \ T) T)
    {D : ℝ} (dp : 0 < D) :
    V univ / D < q*(u-(T.card:ℝ)*z) * (W (univ \ T)/D) := by
  have ev := eval_row recW vr posW univ
  rw [univ_inter] at ev
  rw [ev,← mul_div_assoc]
  apply div_lt_div_of_pos_right _ dp
  apply mul_lt_mul_of_pos_right _ (posW _)
  linarith only [fail]

-- The virtual third size can be negative. Scale its deficit by q,
-- then add 1-q. Every increment is now nonnegative.
private lemma move {d e f a b x y w t q : ℝ} (dp : 0 < d) (ep : 0 < e) (fp : 0 < f)
    (an : 0 ≤ a) (bn : 0 ≤ b)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (wn : 0 ≤ w) (tn : 0 ≤ t) (qp : 0 < q) (ql : q < 1)
    (ub : d*x + e*y + f*w + t ≤ d*e*f) :
    0 ≤ (d+a)*(e+b)*(q*f+(1-q)) -
      (d+a)*(q*x) - (e+b)*(q*y) - (q*f+(1-q))*(q*w) - q*t := by
  have hx : x ≤ e*f := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [ub,tn,mul_nonneg ep.le yn,mul_nonneg fp.le wn]
  have hy : y ≤ d*f := by
    apply le_of_mul_le_mul_left _ ep
    linarith only [ub,tn,mul_nonneg dp.le xn,mul_nonneg fp.le wn]
  have hw : w ≤ d*e := by
    apply le_of_mul_le_mul_left _ fp
    linarith only [ub,tn,mul_nonneg dp.le xn,mul_nonneg ep.le yn]
  have cn := sub_nonneg.mpr ql.le
  have hw' : q*w ≤ d*e := (mul_le_of_le_one_left wn ql.le).trans hw
  have spare : 0 ≤ (a*e+d*b+a*b)*(1-q)+a*b*q*f+q*(1-q)*f*w := by positivity
  linarith only [spare,mul_le_mul_of_nonneg_left ub qp.le,
    mul_le_mul_of_nonneg_left hx (mul_nonneg an qp.le),
    mul_le_mul_of_nonneg_left hy (mul_nonneg bn qp.le),
    mul_le_mul_of_nonneg_left hw' cn]

private lemma virtual_violation {E q p₁ p₂ p₃ b₁ b₂ b₃ h x₁ x₂ x₃ a b c U : ℝ}
    (qp : 0 < q) (ql : q < 1)
    (x1 : 0 ≤ x₁) (x2 : 0 ≤ x₂) (x3 : 0 ≤ x₃)
    (a1 : 0 ≤ a) (a2 : 0 ≤ b) (a3 : 0 ≤ c) (n : 0 ≤ U)
    (hn : 0 ≤ h) (b1 : 0 ≤ b₁) (b2 : 0 ≤ b₂) (b3 : 0 ≤ b₃)
    (s1 : 0 ≤ p₁) (s2 : 0 ≤ p₂)
    (p1 : p₁ + E < 1) (p2 : p₂ + E < 1) (p3 : p₃ + E < 1)
    (xx : x₁+x₂+x₃ ≤ q*E)
    (bad : (1-(q*p₁+x₁))*(1-(q*p₂+x₂))*(1-(q*p₃+x₃)) -
      (1-(q*p₁+x₁))*(q*b₁+a) - (1-(q*p₂+x₂))*(q*b₂+b) -
      (1-(q*p₃+x₃))*(q*b₃+c) - (q*h+U) < 0) :
    (1-p₁-x₁/q)*(1-p₂-x₂/q)*(1-p₃-x₃/q) <
      (1-p₁-x₁/q)*(b₁+a/q) + (1-p₂-x₂/q)*(b₂+b/q) +
      (1-p₃-x₃/q)*(b₃+c/q) + (h+U/q) := by
  by_contra! ub
  have x := div_nonneg x1 qp.le
  have y := div_nonneg x2 qp.le
  have w := div_nonneg x3 qp.le
  have t : x₁/q+x₂/q+x₃/q ≤ E := by
    rw [← add_div,← add_div,div_le_iff₀ qp,mul_comm]
    exact xx
  have dp : 0 < 1-p₁-x₁/q := by linarith only [p1,t,y,w]
  have ep : 0 < 1-p₂-x₂/q := by linarith only [p2,t,x,w]
  have fp : 0 < 1-p₃-x₃/q := by linarith only [p3,t,x,y]
  have an := mul_nonneg (sub_nonneg.mpr ql.le) (add_nonneg (s1) x)
  have bn := mul_nonneg (sub_nonneg.mpr ql.le) (add_nonneg (s2) y)
  have scale (p a : ℝ) : 1-p-a/q+(1-q)*(p+a/q)=1-(q*p+a) := by field_simp; ring
  have third : q*(1-p₃-x₃/q)+(1-q)=1-(q*p₃+x₃) := by field_simp; ring
  have qa (v t : ℝ) : q*(v+t/q)=q*v+t := by rw [mul_add,mul_div_cancel₀ _ qp.ne']
  have endpt := move dp ep fp an bn
    (show 0 ≤ b₁+a/q by positivity) (show 0 ≤ b₂+b/q by positivity)
    (show 0 ≤ b₃+c/q by positivity) (show 0 ≤ h+U/q by positivity) qp ql ub
  rw [scale,scale,third,qa,qa,qa,qa] at endpt
  exact (not_lt.mpr endpt) bad

set_option maxHeartbeats 3000000 in
theorem free_cuts {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E q u : ℝ} {W : Finset (Fin n) → ℝ}
    (qp : 0 < q) (ql : q < 1)
    (recW : Rec (insert S (insert R F)) (q*z) W) (posW : ∀ A, 0 < W A)
    (fail : 1-q*u < charge (insert S (insert R F)) W (q*z) (univ \ T) T)
    (zp : 0 < z) (zl : 2*z ≤ 1) (en : 0 ≤ E) (safe : Safe F (q*z) (q^2*E)) :
    let p₁ := ((solo R S T).card:ℝ)*z
    let p₂ := ((solo S R T).card:ℝ)*z
    let p₃ := ((solo T R S).card:ℝ)*z + (u-(T.card:ℝ)*z)
    let b₁ := ((pair R S T).card:ℝ)*z
    let b₂ := ((pair S R T).card:ℝ)*z
    let b₃ := ((pair T R S).card:ℝ)*z
    let h := ((core R S T).card:ℝ)*z
    p₁ + E < 1 → p₂ + E < 1 → p₃ + E < 1 →
    ∃ x₁ x₂ x₃ y₁ y₂ y₃ C₁ C₂ C₃ e U K : ℝ,
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ y₃ ∧
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ e ∧ 0 ≤ U ∧ 0 ≤ K ∧
      (p₁ = 0 → x₁ = 0) ∧ (p₂ = 0 → x₂ = 0) ∧
      (b₁ = 0 → y₁ = 0) ∧ (b₂ = 0 → y₂ = 0) ∧ (b₃ = 0 → y₃ = 0) ∧
      (h = 0 → e = 0) ∧
      (p₁+x₁ = 0 → C₂ = 0 ∧ C₃ = 0) ∧
      (p₂+x₂ = 0 → C₁ = 0 ∧ C₃ = 0) ∧
      e+x₁+x₂+x₃+y₁+y₂+y₃ ≤ E ∧
      C₂+C₃+U+K ≤ (1-z)*(E-e-x₁-y₂-y₃) ∧
      C₁+C₃+U+K ≤ (1-z)*(E-e-x₂-y₁-y₃) ∧
      C₁+C₂+U+K ≤ (1-z)*(E-e-x₃-y₁-y₂) ∧
      C₂+C₃+U ≤ (1-z)*(E-e-y₁-x₂-x₃) ∧
      C₁+C₃+U ≤ (1-z)*(E-e-y₂-x₁-x₃) ∧
      C₁+C₂+U ≤ (1-z)*(E-e-y₃-x₁-x₂) ∧
      (3*z ≤ 1 →
        (1-z)*(C₂+C₃+U)+K ≤ (1-z)^2*(E-e-x₁-y₂-y₃) ∧
        (1-z)*(C₁+C₃+U)+K ≤ (1-z)^2*(E-e-x₂-y₁-y₃) ∧
        (1-z)*(C₁+C₂+U)+K ≤ (1-z)^2*(E-e-x₃-y₁-y₂)) ∧
      K ≤ (p₁+x₁)*C₁ + (p₂+x₂)*C₂ ∧
      (1-p₁-x₁)*(1-p₂-x₂)*(1-p₃-x₃) <
        (1-p₁-x₁)*(b₁+y₁+C₁) + (1-p₂-x₂)*(b₂+y₂+C₂) +
        (1-p₃-x₃)*(b₃+y₃+C₃) + (h+e+U+K) := by
  intro p₁ p₂ p₃ b₁ b₂ b₃ h p1 p2 p3
  have pp := mul_pos qp zp
  obtain ⟨V,_,hv⟩ := coloring_profile_indep_recurrence (insert T (insert S (insert R F))) (q*z)
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F (q*z)
  have wr : Rec F (q*z) W := hw
  have vr : Rec (insert T (insert S (insert R F))) (q*z) V := hv
  have pos := fun U => (safe W wr U).1
  have val := adjusted recW posW vr fail (pos (base R S T))
  rw [coloring_profile_projection_expansion R S T wr vr pos,reduced R S T wr vr recW pos] at val
  have pay := one_raw zp zl qp ql wr safe en
  have a := pay R S T
  have b := pay S R T
  have c := pay T R S
  have gb : base S R T = base R S T := by rw [base,base,union_comm S R]
  have gc : base T R S = base R S T := by simp only [base,union_comm,union_left_comm]
  have hb : core S R T = core R S T := by rw [core,core,inter_comm S R]
  have hc : core T R S = core R S T := by simp only [core,inter_comm,inter_left_comm]
  have sx (i j k : Finset (Fin n)) : solo i k j = solo i j k := by rw [solo,solo,union_comm k j]
  have px (i j k : Finset (Fin n)) : pair i k j = pair i j k := by rw [pair,pair,inter_comm k j]
  simp only [onecut,piece] at a
  simp only [gb,hb,sx T R S,px T R S,onecut,piece] at b
  simp only [gc,hc,sx R S T,sx S R T,px R S T,px S R T,onecut,piece] at c
  let G := base R S T
  let X := solo R S T
  let Y := solo S R T
  let Z := solo T R S
  let A := pair R S T
  let B := pair S R T
  let C := pair T R S
  let H := core R S T
  rw [cross_reverse _ _ _ _ Y X,triple_swap _ _ _ _ Y X Z] at b
  rw [cross_reverse _ _ _ _ Z X,cross_reverse _ _ _ _ Z Y,triple_swap _ _ _ _ Z X Y,triple_swap_last _ _ _ _ X Z Y] at c
  have m := nonneg_charge pp wr pos G
  have d := cross_nn pp wr pos G
  have hn : 0 ≤ h := by unfold h; positivity
  have bn1 : 0 ≤ b₁ := by unfold b₁; positivity
  have bn2 : 0 ≤ b₂ := by unfold b₂; positivity
  have bn3 : 0 ≤ b₃ := by unfold b₃; positivity

  have s1 : 0 ≤ p₁ := by unfold p₁; positivity
  have s2 : 0 ≤ p₂ := by unfold p₂; positivity
  have extra := add_nonneg (add_nonneg (d A X) (d B Y)) (d C Z)
  have kn := triple_pos pp wr pos G X Y Z
  have bound := (show charge F W (q*z) G X + charge F W (q*z) G Y + charge F W (q*z) G Z ≤ q*E by
    linarith only [a.2.1,m H,m A,m B,m C])
  have emp := empty_charge zp W F q G
  have cap := pair_cap zp qp ql wr pos G
  have pct {j : ℝ} (hj : 0 ≤ j) := div_nonneg hj qp.le
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,pct (m X),pct (m Y),pct (m Z),pct (m A),pct (m B),
    pct (m C),pct (d Y Z),pct (d X Z),pct (d X Y),pct (m H),pct extra,pct kn,
    emp X,emp Y,emp A,emp B,emp C,emp H,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have r := cap X Z
    have t := cap X Y
    rw [show (X.card:ℝ)*z+charge F W (q*z) G X/q = 0 from e,zero_mul] at r t
    exact ⟨le_antisymm r (pct (d X Z)),le_antisymm t (pct (d X Y))⟩
  · intro e
    have r := cap Y Z
    have t := cap X Y
    have y : (Y.card:ℝ)*z+charge F W (q*z) G Y/q = 0 := e
    rw [y,zero_mul] at r
    rw [y,mul_zero] at t
    exact ⟨le_antisymm r (pct (d Y Z)),le_antisymm t (pct (d X Y))⟩
  · field_simp
    linarith only [a.2.1]
  · field_simp
    linarith only [a.1]
  · field_simp
    linarith only [b.1]
  · field_simp
    linarith only [c.1]
  · field_simp
    linarith only [a.2.2.1]
  · field_simp
    linarith only [b.2.2.1]
  · field_simp
    linarith only [c.2.2.1]
  · intro zs
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp only [mul_comm z q]
    · linarith only [a.2.2.2 zs]
    · linarith only [b.2.2.2 zs]
    · linarith only [c.2.2.2 zs]
  · have t := scaled_cap zp qp ql wr pos G Z X Y
    rw [triple_swap,triple_swap_last,cross_reverse _ _ _ _ Z X,cross_reverse _ _ _ _ Z Y] at t
    exact t
  have bad := virtual_violation qp ql (m X) (m Y) (m Z) (add_nonneg (m A) (d Y Z))
    (add_nonneg (m B) (d X Z)) (add_nonneg (m C) (d X Y)) (add_nonneg (add_nonneg (m H) extra) kn)
    hn bn1 bn2 bn3 s1 s2 p1 p2 p3 bound (by
      simp only [pen,cost_mass] at val
      dsimp only [G,X,Y,Z,A,B,C,H,p₁,p₂,p₃,b₁,b₂,b₃,h]
      linarith only [val])
  simpa only [add_div,add_assoc] using bad

end ColoringFreeCuts


namespace ColoringVirtual
open ColoringProjection ColoringDiff Finset
noncomputable section

def Strong {n : ℕ} (F : Finset (Finset (Fin n))) (z E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → Safe F (q*z) (q^2*E)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)} {z E L q : ℝ}

lemma Strong.safe (bd : Strong F z E) : Safe F z E := by
  simpa using bd.2 1 zero_lt_one le_rfl

lemma Strong.mono (bd : Strong F z E) (h : E ≤ L) : Strong F z L := by
  refine ⟨bd.1.trans h,?_⟩
  intro q qp qu W r G
  obtain ⟨p,b⟩ := bd.2 q qp qu W r G
  exact ⟨p,b.trans (mul_le_mul_of_nonneg_left h (sq_nonneg q))⟩

lemma Strong.scale (bd : Strong F z E) (qp : 0 < q) (qu : q ≤ 1) :
    Strong F (q*z) (q^2*E) := by
  refine ⟨mul_nonneg (sq_nonneg q) bd.1,?_⟩
  intro t tp tu
  simpa only [mul_pow,mul_assoc] using
    bd.2 (t*q) (mul_pos tp qp) ((mul_le_mul_of_nonneg_left qu tp.le).trans (by simpa using tu))

lemma Strong.of_budget (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) : Strong F z E := by
  refine ⟨(quad zp bd (q := 1) zero_lt_one le_rfl).1,?_⟩
  intro q qp qu
  exact safe_budget (mul_pos qp zp)
    (by linarith only [mul_le_mul_of_nonneg_right qu zp.le,zl]) (quad zp bd qp qu).2

lemma Strong.step (bd : Strong F z E) (zp : 0 < z) (zl : z < 1)
    (al : Allows z E L R.card) : Strong (insert R F) z L := by
  obtain ⟨ss,sl,ls,grid⟩ := al
  have b := grid 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at b
  have ln : 0 ≤ L := by
    by_contra! neg
    exact (not_lt.mpr (bd.1.trans b)) (mul_neg_of_pos_of_neg (sub_pos.mpr ss) neg)
  refine ⟨ln,?_⟩
  intro q qp qb
  have sz := mul_le_mul_of_nonneg_right qb (show 0 ≤ (R.card:ℝ)*z by positivity)
  have q2 : q^2 ≤ q := by nlinarith
  have step := mul_le_mul_of_nonneg_right q2 ln
  have ql : q*z < 1 := by linarith only [mul_le_mul_of_nonneg_right qb zp.le,zl]
  refine coloring_profile_projection_step (mul_pos qp zp) ql (bd.2 q qp qb) ⟨?_,?_,?_,?_⟩
  · linarith only [sz,ss]
  · linarith only [sz,sl,mul_le_mul_of_nonneg_right qb ln,step]
  · linarith only [mul_le_mul_of_nonneg_left ls qp.le,step]
  intro j hj
  have lo : 0 ≤ (R.card:ℝ)*z - (j:ℝ)*z :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) zp.le)
  linarith only [mul_le_mul_of_nonneg_left (grid j hj) (sq_nonneg q),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr qb) lo) (mul_nonneg (sq_nonneg q) ln)]

end
end ColoringVirtual


namespace ColoringVirtual
open ColoringProjection Finset
open ColoringScan (N)
noncomputable section

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W V : Finset (Fin n) → ℝ}
  {z E q : ℝ}

private lemma factor_at (r : Rec F z W) {H : Finset (Fin n)} (p : 0 < W H)
    {a : Fin n} (h : a ∉ H) :
    W (insert a H) = W H * (1-z*ratio F W H a) := by
  rw [r.2 H a h, mul_comm (W H), sub_mul, one_mul, mul_assoc, ratio,
    div_mul_cancel₀ _ p.ne']

private lemma ratio_at (r : Rec F z W) {H : Finset (Fin n)} (p : 0 < W H)
    {a x : Fin n} (h : a ∉ H) (hit : a ∈ N F x) :
    ratio F W (insert a H) x = ratio F W H x / (1-z*ratio F W H a) := by
  change W (insert a H \ N F x) / W (insert a H) =
    W (H \ N F x) / W H / (1-z*ratio F W H a)
  rw [covDrop H hit, factor_at r p h, div_div]

private lemma scale_gain {w A B a b : ℝ} (zp : 0 < z) (qp : 0 < q) (wp : 0 ≤ w)
    (ha : a-1 ≤ w*(A-1)) (hA : 1 ≤ A) (hB : 1 ≤ B) (hb : b ≤ B)
    (dp : 0 < 1-z*B) (le : 1-z*B ≤ 1-q*z*b) (pay : q*(1-z*B) ≤ w*(1-q*z*b)) :
    a/(1-q*z*b)-1 ≤ w*(A/(1-z*B)-1) := by
  rw [div_sub_one (dp.trans_le le).ne', div_sub_one dp.ne', ← mul_div_assoc,
    div_le_div_iff₀ (dp.trans_le le) dp]
  linarith only [mul_le_mul_of_nonneg_right ha dp.le,
    mul_le_mul_of_nonneg_left le (mul_nonneg wp (sub_nonneg.mpr hA)),
    mul_le_mul_of_nonneg_right pay (mul_nonneg zp.le (zero_le_one.trans hB)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_pos qp zp).le dp.le)]

/-- Delete an actual neighbor first. The excess at that deletion scales by
the sharp one-edge factor, and the induction hypothesis handles the rest. -/
lemma sharp_ratios (zp : 0 < z) (zl : z < 1) (qp : 0 < q) (qu : q ≤ 1)
    (r : Rec F z W) (pos : ∀ H, 0 < W H) (v : Rec F (q*z) V) (G : Finset (Fin n)) :
    0 < V G ∧ ∀ x, ratio F V G x-1 ≤ q*(1-z)/(1-q*z)*(ratio F W G x-1) := by
  have den : 0 < 1-q*z := by linarith only [zl,mul_le_mul_of_nonneg_right qu zp.le]
  let w := q*(1-z)/(1-q*z)
  have wp : 0 ≤ w := (div_pos (mul_pos qp (sub_pos.mpr zl)) den).le
  have wu : w ≤ 1 := by
    apply (div_le_iff₀ den).mpr
    linarith only [qu]
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    have step (a : Fin n) (ha : a ∈ G) :
        0 < V G ∧ ∀ x, a ∈ N F x → ratio F V G x-1 ≤ w*(ratio F W G x-1) := by
      let H := G.erase a
      have fresh : a ∉ H := notMem_erase _ _
      have ins : insert a H = G := insert_erase ha
      have past : 0 < V H ∧ ∀ x, ratio F V H x-1 ≤ w*(ratio F W H x-1) :=
        ih H (erase_ssubset ha)
      have hB := ratio_ge zp r pos H a
      have hb : ratio F V H a ≤ ratio F W H a := by
        linarith only [past.2 a,mul_le_mul_of_nonneg_right wu (sub_nonneg.mpr hB)]
      have dp := covDenPos r pos fresh
      have le : 1-z*ratio F W H a ≤ 1-q*z*ratio F V H a := by
        linarith only [mul_le_mul_of_nonneg_left hb (mul_pos qp zp).le,
          mul_le_mul_of_nonneg_right qu (mul_nonneg zp.le (zero_le_one.trans hB))]
      have pay : q*(1-z*ratio F W H a) ≤ w*(1-q*z*ratio F V H a) := by
        refine le_trans (b := w*(1-q*z*ratio F W H a)) ?_
          (mul_le_mul_of_nonneg_left (sub_le_sub_left
            (mul_le_mul_of_nonneg_left hb (mul_pos qp zp).le) _) wp)
        unfold w
        rw [div_mul_eq_mul_div, le_div_iff₀ den]
        linarith only [mul_nonneg (mul_nonneg (mul_pos qp zp).le (sub_nonneg.mpr qu))
          (sub_nonneg.mpr hB)]
      rw [← ins]
      constructor
      · rw [factor_at v past.1 fresh]
        exact mul_pos past.1 (dp.trans_le le)
      intro x hit
      rw [ratio_at v past.1 fresh hit, ratio_at r (pos H) fresh hit]
      exact scale_gain zp qp wp (past.2 x) (ratio_ge zp r pos H x) hB hb dp le pay
    have vg : 0 < V G := by
      rcases G.eq_empty_or_nonempty with e|⟨a,ha⟩
      · rw [e,v.1]
        exact zero_lt_one
      exact (step a ha).1
    refine ⟨vg,?_⟩
    intro x
    by_cases hit : ∃ a ∈ G, a ∈ N F x
    · obtain ⟨a,ha,h⟩ := hit
      exact (step a ha).2 x h
    have keep : G \ N F x = G := by
      ext i
      exact ⟨fun e => (mem_sdiff.mp e).1, fun e =>
        mem_sdiff.mpr ⟨e,fun hi => hit ⟨i,e,hi⟩⟩⟩
    simp only [ratio,keep,div_self vg.ne',div_self (pos G).ne',sub_self,mul_zero,le_refl]

lemma safe_sharp (zp : 0 < z) (zl : z < 1) (safe : Safe F z E)
    (qp : 0 < q) (qu : q ≤ 1) :
    Safe F (q*z) (q^2*(1-z)/(1-q*z)*E) := by
  obtain ⟨W,_,rw'⟩ := coloring_profile_indep_recurrence F z
  have r : Rec F z W := rw'
  have p := fun G => (safe W r G).1
  intro V v G
  obtain ⟨vg,b⟩ := sharp_ratios zp zl qp qu r p v G
  refine ⟨vg,?_⟩
  have den : 0 < 1-q*z := by linarith only [zl,mul_le_mul_of_nonneg_right qu zp.le]
  have nn : 0 ≤ q^2*(1-z)/(1-q*z) :=
    (div_pos (mul_pos (pow_pos qp _) (sub_pos.mpr zl)) den).le
  have h := sum_le_sum (s := univ \ G) (fun x _ => b x)
  rw [← mul_sum] at h
  refine (mul_le_mul_of_nonneg_left h (mul_pos qp zp).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (safe W r G).2 nn)
  unfold ColoringProjection.charge
  ring

lemma Strong.of_safe (zp : 0 < z) (zl : z < 1) (safe : Safe F z E) : Strong F z E := by
  obtain ⟨W,_,rw'⟩ := coloring_profile_indep_recurrence F z
  have r : Rec F z W := rw'
  have en : 0 ≤ E := by simpa [ColoringProjection.charge] using (safe W r univ).2
  refine ⟨en,?_⟩
  intro q qp qu V v G
  obtain ⟨p,b⟩ := safe_sharp zp zl safe qp qu V v G
  have den : 0 < 1-q*z := by linarith only [zl,mul_le_mul_of_nonneg_right qu zp.le]
  refine ⟨p,b.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ den).mpr ?_) en)⟩
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg q) zp.le) (sub_nonneg.mpr qu)]

end
end ColoringVirtual


namespace ColoringVirtual
noncomputable section
variable {s t u P Q R z E : ℝ}
set_option maxHeartbeats 1800000 in
lemma stronger {h a b c x y v n o l I J L e U K : ℝ}
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ 1+R-P-Q) (sm : P+Q+R ≤ 1)
    (zp : 0 ≤ z) (en : 0 ≤ e) (hn : 0 ≤ h) (un : 0 ≤ U) (kn : 0 ≤ K)
    (s1 : s = P-x+b+c+h) (s2 : t = Q-y+a+c+h) (s3 : u = R-v+a+b+h)
    (all : e+x+y+v+n+o+l ≤ E)
    (_xn : 0 ≤ x) (_yn : 0 ≤ y) (_vn : 0 ≤ v) (nn : 0 ≤ n) (on' : 0 ≤ o) (ln : 0 ≤ l)
    (b1 : J+L+U+K ≤ (1-z)*(E-e-x-o-l))
    (b2 : I+L+U+K ≤ (1-z)*(E-e-y-n-l))
    (b3 : I+J+U+K ≤ (1-z)*(E-e-v-n-o))
    (mon : 1-P^2-Q^2-R^2+2*P*Q*R ≤ 2*z*((1-P)*x+(1-Q)*y+(1-R)*v)+
      (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E) :
    (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+l+L)+(h+e+U+K) ≤
      (1-P)*(1-Q)*(1-R) := by
  have a1 : J+L+U+K ≤ E-e-x-o-l-z*(y+v) := by
    linarith only [b1,mul_nonneg zp (show 0 ≤ E-e-x-o-l-(y+v) by linarith only [all,nn])]
  have a2 : I+L+U+K ≤ E-e-y-n-l-z*(x+v) := by
    linarith only [b2,mul_nonneg zp (show 0 ≤ E-e-y-n-l-(x+v) by linarith only [all,on'])]
  have a3 : I+J+U+K ≤ E-e-v-n-o-z*(x+y) := by
    linarith only [b3,mul_nonneg zp (show 0 ≤ E-e-v-n-o-(x+y) by linarith only [all,ln])]
  rw [s1,s2,s3] at mon
  linarith only [mon,
    mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1+P-Q-R by linarith only [sm,pn]),
    mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1+Q-P-R by linarith only [sm,qn]),
    mul_le_mul_of_nonneg_left a3 rn,
    mul_nonneg (sub_nonneg.mpr sm) (show 0 ≤ e+h+U+K by positivity)]

end
end ColoringVirtual

open ColoringHigh ColoringDiff ColoringProjection Finset in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_projection_virtual {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E ρ u : ℝ} {W : Finset (Fin n) → ℝ}
    (qp : 0 < ρ) (ql : ρ < 1)
    (recW : Rec (insert S (insert R F)) (ρ*z) W) (posW : ∀ A, 0 < W A)
    (lack : 1-ρ*u < charge (insert S (insert R F)) W (ρ*z) (univ \ T) T)
    (zp : 0 < z) (safe : Safe F z E) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let p₃ := ((solo T R S).card:ℝ)*z+(u-(T.card:ℝ)*z)
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    tests z E s t u → (p₃ < z → ((solo R S T).card:ℝ)*z+((solo S R T).card:ℝ)*z+p₃+E < 1) →
    ∃ P Q V : ℝ,
      ((solo R S T).card:ℝ)*z ≤ P ∧ ((solo S R T).card:ℝ)*z ≤ Q ∧
      p₃ ≤ V ∧ P+Q+V < 1 ∧ 0 ≤ 1+V-P-Q ∧
      (((solo R S T).card:ℝ)*z = 0 → P = 0) ∧ (((solo S R T).card:ℝ)*z = 0 → Q = 0) ∧
      2*z*((1-P)*(P-((solo R S T).card:ℝ)*z)+(1-Q)*(Q-((solo S R T).card:ℝ)*z)+
        (1-V)*(V-p₃))+
      (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E <
        1-P^2-Q^2-V^2+2*P*Q*V := by
  intro s t p₃ sz st tu ul f1 test tiny
  have bd := ColoringVirtual.Strong.of_safe zp (by linarith only [sz,st,tu,ul]) safe
  have en := bd.1
  obtain ⟨ue,zl⟩ := margins zp sz st tu ul en test
  let p := ((solo R S T).card:ℝ)*z
  let q := ((solo S R T).card:ℝ)*z
  let g := p₃
  let a := ((pair R S T).card:ℝ)*z
  let b := ((pair S R T).card:ℝ)*z
  let c := ((pair T R S).card:ℝ)*z
  let h := ((core R S T).card:ℝ)*z
  let M := h+a+b+c
  have gp : grid z p := ⟨_,rfl⟩
  have gq : grid z q := ⟨_,rfl⟩
  have ga : grid z a := ⟨_,rfl⟩
  have gb : grid z b := ⟨_,rfl⟩
  have gc : grid z c := ⟨_,rfl⟩
  have gh : grid z h := ⟨_,rfl⟩
  have an := ga.nonneg zp
  have bn := gb.nonneg zp
  have cn := gc.nonneg zp
  have hn := gh.nonneg zp
  have asg : grid z (M-a) := by
    rw [show M-a=b+c+h by unfold M; ring]
    exact (gb.add gc).add gh
  have bsg : grid z (M-b) := by
    rw [show M-b=a+c+h by unfold M; ring]
    exact (ga.add gc).add gh
  have csg : grid z (M-c) := by
    rw [show M-c=a+b+h by unfold M; ring]
    exact (ga.add gb).add gh
  have h1 : s=p+(M-a) := by
    unfold M
    rw [show h+a+b+c-a=b+c+h by ring]
    exact row_card R S T z
  have h2 : t=q+(M-b) := by
    unfold M
    rw [show h+a+b+c-b=a+c+h by ring]
    have r := row_card S R T z
    rwa [show pair T S R = pair T R S by rw [pair,pair,inter_comm S R],
      show core S R T = core R S T by rw [core,core,inter_comm S R]] at r
  have h3 : u=g+(M-c) := by
    unfold M
    rw [show h+a+b+c-c=a+b+h by ring]
    have r := row_card T R S z
    rw [show pair R T S = pair R S T by rw [pair,pair,inter_comm T S],
      show pair S T R = pair S R T by rw [pair,pair,inter_comm T R],
      show core T R S = core R S T by simp only [core,inter_comm,inter_left_comm]] at r
    unfold g p₃
    linarith only [r]
  have ps : p+E<1 := by linarith only [h1,asg.nonneg zp,st,tu,ue]
  have qt : q+E<1 := by linarith only [h2,bsg.nonneg zp,tu,ue]
  have gu : g+E<1 := by linarith only [h3,csg.nonneg zp,ue]
  obtain ⟨x,y,v,d,f,l,I,J,L,e,U,K,xn,yn,vn,dn,fn',ln,ni,nj,nl,ne,nu,nk,
    xe,ye,_,_,_,_,c1,c2,all,a1,a2,a3,rev1,rev2,rev3,fwd,cutK,bad⟩ :=
    ColoringFreeCuts.free_cuts qp ql recW posW lack zp (by linarith only [zl]) en (bd.2 ρ qp ql.le) ps qt gu
  have sp : 0 < s := by linarith only [sz,zp]
  have tp := sp.trans_le st
  have up := tp.trans_le tu
  have dx := make_dim (P := p+x) zp (show x ≤ E by linarith only [all,ne,yn,vn,dn,fn',ln])
    sp (by linarith only [st,tu,ue]) xn an (asg.nonneg zp) h1 rfl xe gp asg
  have dy := make_dim (P := q+y) zp (show y ≤ E by linarith only [all,ne,xn,vn,dn,fn',ln])
    tp (by linarith only [tu,ue]) yn bn (bsg.nonneg zp) h2 rfl ye gq bsg
  have pp : s-(p+x)=M-x-a := by linarith only [h1]
  have qq : t-(q+y)=M-y-b := by linarith only [h2]
  have rr : u-(g+v)=M-v-c := by linarith only [h3]
  have fail : (1-(p+x))*(1-(q+y))*(1-(g+v)) <
      (1-(p+x))*(a+d+I)+(1-(q+y))*(b+f+J)+(1-(g+v))*(c+l+L)+(h+e+U+K) := by
    simpa only [← sub_add_eq_sub_sub] using bad
  rcases lt_or_ge ((p+x)+(q+y)+(g+v)) 1 with lo|high
  · refine ⟨p+x,q+y,g+v,le_add_of_nonneg_right xn,le_add_of_nonneg_right yn,
      le_add_of_nonneg_right vn,lo,?_,?_,?_,?_⟩
    · unfold M at h1 h2 h3
      linarith only [h1,h2,h3,tu,st,ue,hn,cn,all,ne,vn,dn,fn',ln]
    · intro h; change p = 0 at h; rw [xe h,h,add_zero]
    · intro h; change q = 0 at h; rw [ye h,h,add_zero]
    have ep : 0 ≤ p+x := add_nonneg (gp.nonneg zp) xn
    have eq : 0 ≤ q+y := add_nonneg (gq.nonneg zp) yn
    have er : 0 ≤ 1+(g+v)-(p+x)-(q+y) := by
      unfold M at h1 h2 h3
      linarith only [h1,h2,h3,tu,st,ue,hn,cn,all,ne,vn,dn,fn',ln]
    by_contra! mon
    unfold p q g at mon
    simp only [add_sub_cancel_left] at mon
    exact fail.not_ge (ColoringVirtual.stronger ep eq er lo.le zp.le ne hn nu nk
      (show s=p+x-x+b+c+h by unfold M at h1; linarith only [h1])
      (show t=q+y-y+a+c+h by unfold M at h2; linarith only [h2])
      (show u=g+v-v+a+b+h by unfold M at h3; linarith only [h3])
      all xn yn vn dn fn' ln a1 a2 a3 (by unfold p q g; linarith only [mon]))
  exfalso
  have large : z ≤ g := by
    by_contra! small
    have hh : p+q+g+E < 1 := tiny small
    linarith only [hh,all,ne,dn,fn',ln,high]
  have nv : 0 < g+v := by linarith only [zp,large,vn]
  have dv := ColoringFreeHigh.make_dim (P := g+v) zp
    (show v ≤ E by linarith only [all,ne,xn,yn,dn,fn',ln]) up ue vn cn (zp.le.trans large) h3 rfl
    (Or.inr (by linarith only [large,vn])) csg
  have cap1 : q+y = 0 ∨ g+v = 0 → I = 0 := fun e => (c2 (e.resolve_right nv.ne')).1
  have cap2 : p+x = 0 ∨ g+v = 0 → J = 0 := fun e => (c1 (e.resolve_right nv.ne')).1
  have cap3 : p+x = 0 ∨ q+y = 0 → L = 0 :=
    fun e => e.elim (fun a => (c1 a).2) (fun b => (c2 b).2)
  have f2 : (1-s)*(1-u) ≤ t := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr st) up.le]
  have f3 : (1-s)*(1-t) ≤ u := by
    linarith only [f2,mul_nonneg (sub_nonneg.mpr tu) sp.le]
  have dp : ColoringFreeHigh.Dim z E M s (p+x) x a := by
    obtain ⟨j1,j2,j3,j4,j5,j6,j7,_,j9,j10,j11,j12⟩ := dx
    exact ⟨j1,j2,j3,j4,j5,j6,j7,by linarith only [gp.nonneg zp],j9,j10,j11,j12⟩
  have dq : ColoringFreeHigh.Dim z E M t (q+y) y b := by
    obtain ⟨j1,j2,j3,j4,j5,j6,j7,_,j9,j10,j11,j12⟩ := dy
    exact ⟨j1,j2,j3,j4,j5,j6,j7,by linarith only [gq.nonneg zp],j9,j10,j11,j12⟩
  obtain ⟨pay,excl⟩ := ColoringFreeHigh.priced_general (by linarith only [zl] : 0 < 1-z) nu nk ni nj nl dn fn' ln
    (show M=h+a+b+c from rfl) pp qq rr all cap1 cap2 cap3 (fwd zl).1
    (fwd zl).2.1 (fwd zl).2.2 rev1 rev2 rev3 fail
    (show K ≤ (p+x)*I+(q+y)*J from cutK) zp dp dq dv f1 f2 f3
    (show a+b+c ≤ M by unfold M; linarith only [hn]) st tu test
  exact ColoringFreeHigh.sorted zp zl en dp dq dv f1 f2 f3 excl (by unfold M; linarith only [hn])
    high pay st (st.trans tu) test
