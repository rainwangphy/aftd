import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_projection_deficit

Topic: information   Node: 0a35b3766024

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Project an earlier zero onto the seven supports and use the forward, reverse and all-query inequalities. At total singleton mass at least one apply the sorted two-load rounding theorem. Below one, give each forward cut its own singleton mass plus half the missing mass, leaving a single cubic obstruction.

Take 0<z and Budget z F E for an earlier family F on Fin n. Append rows R,S,T with lengths s,t,u given by z times cardinality. Assume 2z≤s≤t≤u<1 and (1−t)(1−u)≤s. For all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤min(t,u), suppose E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). If a covered-graph independence radius after these insertions is less than z, there exist P,Q,V at least the respective lengths of the three singleton classes among R,S,T, with sum below 1. They satisfy Σ(1+P−Q−V)(1−s)−(3−P−Q−V)E < 1−P²−Q²−V²+2PQV, the sum cycling only the first product.
-/

namespace ColoringHigh
noncomputable section

def chain (s t u l k : ℝ) := (1-s+l)*((1-t+k)*(1-u+k)-k+l)-l
def grid (z r : ℝ) : Prop := ∃ n : ℕ, r = (n:ℝ)*z
def tests (z E s t u : ℝ) : Prop :=
  ∀ l k : ℝ, grid z l → grid z k → l ≤ k → l ≤ s → k ≤ t → k ≤ u → E ≤ chain s t u l k

def Paid (z E M s t u P Q R x y v a b c : ℝ) : Prop :=
  ∀ i j k w V A B C d : ℝ,
  0 ≤ i → i ≤ P → 0 ≤ j → j ≤ Q → 0 ≤ k → k ≤ R →
  0 ≤ w → w ≤ z → i+j+k = 1-w+V →
  0 ≤ A → 0 ≤ B → 0 ≤ C → A+B+C = V →
  0 ≤ i-V+A → 0 ≤ j-V+B → 0 ≤ k-V+C → 0 ≤ d →
  (Q=0 ∨ R=0 ∨ (1-z)*(1-P+d*P) ≤ 1-w-i+V-2*A) →
  (P=0 ∨ R=0 ∨ (1-z)*(1-Q+d*Q) ≤ 1-w-j+V-2*B) →
  (P=0 ∨ Q=0 ∨ (1-z)*(1-R+d*R) ≤ 1-w-k+V-2*C) →
  (1-z)^2*(1-3*d/2) ≤ 1-w-V →
  (1-P)*(1-Q)*(1-R) - i*(s-P) - j*(t-Q) - k*(u-R) +
    (V-w)*M + w*(x+y+v) + (P-i)*a + (Q-j)*b + (R-k)*c < E


end
end ColoringHigh
namespace ColoringHigh
noncomputable section
variable {z E M s t u P Q R x y v a b c : ℝ}
set_option maxHeartbeats 900000 in
lemma aggregate {f g l i j k w V A B C I J L D U n o r e : ℝ}
    (wn : 0 ≤ w) (sm : i+j+k = 1-w+V)
    (an : 0 ≤ A) (bn : 0 ≤ B) (cn : 0 ≤ C) (rs : A+B+C = V)
    (fi : 0 ≤ i-V+A) (fj : 0 ≤ j-V+B) (fk : 0 ≤ k-V+C)
    (all : e+f+g+l+n+o+r ≤ E)
    (a1 : U+J+L+D ≤ E-e-f-o-r)
    (a2 : U+I+L+D ≤ E-e-g-n-r)
    (a3 : U+I+J+D ≤ E-e-l-n-o)
    (b1 : U+J+L ≤ E-e-n-g-l)
    (b2 : U+I+L ≤ E-e-o-f-l)
    (b3 : U+I+J ≤ E-e-r-f-g) :
    e+(w+i)*f+(w+j)*g+(w+k)*l+(1-i)*n+(1-j)*o+(1-k)*r+
      (1-w)*U+(1-w-i+V-2*A)*I+(1-w-j+V-2*B)*J+(1-w-k+V-2*C)*L+
      (1-w-V)*D ≤ E := by
  have pay := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left a1 fi) (mul_le_mul_of_nonneg_left a2 fj))
    (mul_le_mul_of_nonneg_left a3 fk)) (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left b1 an) (mul_le_mul_of_nonneg_left b2 bn))
    (add_le_add (mul_le_mul_of_nonneg_left b3 cn) (mul_le_mul_of_nonneg_left all wn)))
  subst V
  rw [show k = 1-w+(A+B+C)-i-j by linarith only [sm]] at pay ⊢
  linarith only [pay]

lemma cover {A i w V d I : ℝ} (ip : 0 ≤ I)
    (cap : (1-z)*I ≤ Q*R)
    (condition : Q=0 ∨ R=0 ∨ (1-z)*(1-P+d*P) ≤ 1-w-i+V-2*A)
    (zp : 0 < 1-z) :
    (1-P+d*P)*((1-z)*I) ≤ (1-w-i+V-2*A)*I := by
  rcases condition with q|r|t
  · rw [q,zero_mul] at cap
    rw [show I = 0 from le_antisymm (nonpos_of_mul_nonpos_right cap zp) ip]
    simp
  · rw [r,mul_zero] at cap
    rw [show I = 0 from le_antisymm (nonpos_of_mul_nonpos_right cap zp) ip]
    simp
  linarith only [mul_le_mul_of_nonneg_right t ip]

set_option maxHeartbeats 1600000 in
lemma priced {I J L D U n o r e h : ℝ}
    (eps : 0 < 1-z) (un : 0 ≤ U) (dn : 0 ≤ D)
    (ni : 0 ≤ I) (nj : 0 ≤ J) (nl : 0 ≤ L)
    (nn : 0 ≤ n) (on' : 0 ≤ o) (rn : 0 ≤ r)
    (hm : M = h+a+b+c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (all : e+x+y+v+n+o+r ≤ E)
    (c1 : I ≤ Q*R) (c2 : J ≤ P*R) (c3 : L ≤ P*Q)
    (total : 3*D ≤ 2*(P*I+Q*J+R*L))
    (a1 : (1-z)*(J+L+U)+D ≤ (1-z)^2*(E-e-x-o-r))
    (a2 : (1-z)*(I+L+U)+D ≤ (1-z)^2*(E-e-y-n-r))
    (a3 : (1-z)*(I+J+U)+D ≤ (1-z)^2*(E-e-v-n-o))
    (b1 : J+L+U ≤ (1-z)*(E-e-n-y-v))
    (b2 : I+L+U ≤ (1-z)*(E-e-o-x-v))
    (b3 : I+J+U ≤ (1-z)*(E-e-r-x-y))
    (fail : (1-P)*(1-Q)*(1-R) <
      (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+r+L)+(h+e+U+D)) :
    Paid z E M s t u P Q R x y v a b c := by
  intro i j k w V A B C d il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk dp vi vj vk vd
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
  have pay := aggregate wn sm an bn cn rs fi fj fk all (fwd a1) (fwd a2) (fwd a3)
    (rev b1) (rev b2) (rev b3)
  have cap {O T : ℝ} (bound : O ≤ T) : (1-z)*(O/(1-z)) ≤ T := by
    rwa [mul_div_cancel₀ _ eps.ne']
  have ci := cover (div_nonneg ni eps.le) (cap c1) vi eps
  have cj := cover (div_nonneg nj eps.le) (cap c2) vj eps
  have cl := cover (div_nonneg nl eps.le) (cap c3) vk eps
  rw [mul_div_cancel₀ _ eps.ne'] at ci cj cl
  have cu : U ≤ (1-w)*(U/(1-z)) := by
    simpa only [mul_div_cancel₀ _ eps.ne'] using
      mul_le_mul_of_nonneg_right (sub_le_sub_left wz 1) (div_nonneg un eps.le)
  have cd : (1-3*d/2)*D ≤ (1-w-V)*(D/(1-z)^2) := by
    have aux := mul_le_mul_of_nonneg_right vd (div_nonneg dn (sq_nonneg (1-z)))
    rwa [mul_comm ((1-z)^2) _,mul_assoc,mul_div_cancel₀ _ (pow_pos eps 2).ne'] at aux
  have bs := congrArg (fun m => m*M) sm
  linarith only [pay,ci,cj,cl,cu,cd,mul_le_mul_of_nonneg_left total dp,
    mul_le_mul_of_nonneg_right iu nn,mul_le_mul_of_nonneg_right ju on',
    mul_le_mul_of_nonneg_right ku rn,fail,bs,hm,congrArg (fun u => i*u) h1,
    congrArg (fun u => j*u) h2,congrArg (fun u => k*u) h3]
lemma Paid.swap (pay : Paid z E M s t u P Q R x y v a b c) :
    Paid z E M t s u Q P R y x v b a c := by
  intro i j k w V A B C d il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk dp vi vj vk vd
  have h := pay j i k w V B A C d jl ju il iu kl ku wn wz
    (by linarith only [sm]) bn an cn (by linarith only [rs]) fj fi fk dp vj vi
    (by tauto) vd
  linarith only [h]

lemma Paid.last (pay : Paid z E M s t u P Q R x y v a b c) :
    Paid z E M s u t P R Q x v y a c b := by
  intro i j k w V A B C d il iu jl ju kl ku wn wz sm an bn cn rs fi fj fk dp vi vj vk vd
  have h := pay i k j w V A C B d il iu kl ku jl ju wn wz
    (by linarith only [sm]) an cn bn (by linarith only [rs]) fi fk fj dp
    (by tauto) vk vj vd
  linarith only [h]

def Dim (z E M s P x a : ℝ) :=
  0 < s ∧ s < 1 ∧ 0 ≤ P ∧ P < 1 ∧ 0 ≤ x ∧ 0 ≤ a ∧ s-P = M-x-a ∧
  grid z s ∧ grid z (s-P+x) ∧ (P = 0 ∨ z ≤ P) ∧ (P = 0 → x = 0) ∧
  (1-z < P → M = a)

lemma make_dim {p : ℝ} (zp : 0 < z) (ex : x ≤ E) (sp : 0 < s) (su : s+E < 1)
    (xn : 0 ≤ x) (an : 0 ≤ a) (np : 0 ≤ M-a)
    (eq : s=p+(M-a)) (ep : P=p+x) (xe : p=0 → x=0)
    (gp : grid z p) (ga : grid z (M-a)) : Dim z E M s P x a := by
  obtain ⟨l,pl⟩ := gp
  obtain ⟨k,ck⟩ := ga
  have pn : 0 ≤ p := by rw [pl]; positivity
  refine ⟨sp,by linarith,by linarith,by linarith,xn,an,by linarith,
    ⟨l+k,?_⟩,⟨k,?_⟩,?_,by intro; linarith,?_⟩
  · rw [Nat.cast_add,eq,pl,ck,add_mul]
  · linarith only [ep,eq,ck]
  · by_cases e : l=0
    · have j : p = 0 := by simp [pl,e]
      left; rw [ep,j,xe j,add_zero]
    right
    have g : (1:ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    linarith only [mul_le_mul_of_nonneg_right g zp.le,pl,xn,ep]
  intro e
  by_cases u : k=0
  · simp only [u,Nat.cast_zero,zero_mul] at ck
    linarith only [ck]
  have g : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr u
  linarith only [mul_le_mul_of_nonneg_right g zp.le,eq,ck,ep,e,ex,su]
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

private lemma negCover {i V A : ℝ} (zp : 0 < z) (pp : 0 ≤ P) (pl : P < 1)
    (v0 : 0 ≤ V) (cost : 2*A ≤ V*(1-2*P/3)+(P-i)) :
    (1-z)*(1-P+(2*V/3)*P) ≤ 1-0-i+V-2*A := by
  have d0 : 0 ≤ 2*V/3 := by linarith only [v0]
  have dn := add_nonneg (sub_nonneg.mpr pl.le) (mul_nonneg d0 pp)
  linarith only [cost,mul_nonneg zp.le dn]

-- Use w=0 and d=2V/3. The extra pair coefficients pay the lost third term.
set_option maxHeartbeats 800000 in
private lemma negPaid {i j k V A B C : ℝ}
    (zp : 0 < z) (zl : 3*z ≤ 1) (pl : P < 1) (ql : Q < 1) (rl : R < 1)
    (mn : 0 ≤ M) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (ip : i ≤ P) (jq : j ≤ Q) (kr : k ≤ R)
    (v0 : 0 ≤ V) (vi : V ≤ i) (vj : V ≤ j) (vk : V ≤ k)
    (sum : i+j+k = 1+V)
    (a0 : 0 ≤ A) (b0 : 0 ≤ B) (c0 : 0 ≤ C) (total : A+B+C = V)
    (ca : 2*A ≤ V*(1-2*P/3)+(P-i))
    (cb : 2*B ≤ V*(1-2*Q/3)+(Q-j))
    (cc : 2*C ≤ V*(1-2*R/3)+(R-k)) :
    (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) < E := by
  have vl : V ≤ 1 := (vi.trans ip).trans pl.le
  have sq : 0 ≤ 1-(1-z)^2 := by
    linarith only [mul_nonneg zp.le (show 0 ≤ 2-z by linarith only [zl])]
  have last : (1-z)^2*(1-3*(2*V/3)/2) ≤ 1-0-V := by
    linarith only [mul_nonneg sq (sub_nonneg.mpr vl)]
  have ix := negCover zp ((v0.trans vi).trans ip) pl v0 ca
  have jx := negCover zp ((v0.trans vj).trans jq) ql v0 cb
  have kx := negCover zp ((v0.trans vk).trans kr) rl v0 cc
  have h := paid i j k 0 V A B C (2*V/3)
    (v0.trans vi) ip (v0.trans vj) jq (v0.trans vk) kr
    (le_refl _) zp.le (by linarith only [sum]) a0 b0 c0 total
    (by linarith only [vi,a0]) (by linarith only [vj,b0]) (by linarith only [vk,c0])
    (by linarith only [v0])
    (Or.inr (Or.inr ix)) (Or.inr (Or.inr jx)) (Or.inr (Or.inr kx)) last
  linarith only [h,mul_nonneg v0 mn,mul_nonneg (sub_nonneg.mpr ip) an,
    mul_nonneg (sub_nonneg.mpr jq) bn,mul_nonneg (sub_nonneg.mpr kr) cn]

private lemma negPlain {i j k : ℝ}
    (zp : 0 < z) (zl : 3*z ≤ 1) (pl : P < 1) (ql : Q < 1) (rl : R < 1)
    (mn : 0 ≤ M) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (i0 : 0 ≤ i) (ip : i ≤ P) (j0 : 0 ≤ j) (jq : j ≤ Q) (k0 : 0 ≤ k) (kr : k ≤ R)
    (sum : i+j+k = 1) :
    (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) < E := by
  exact negPaid (V := 0) (A := 0) (B := 0) (C := 0)
    zp zl pl ql rl mn an bn cn paid ip jq kr (le_refl _) i0 j0 k0
    (by linarith only [sum]) (le_refl _) (le_refl _) (le_refl _) (by ring)
    (by linarith only [ip]) (by linarith only [jq]) (by linarith only [kr])

-- In the all-negative case choose the three initial derivatives as prices
-- when they sum to more than one.
private lemma negShort (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (high : 1 < (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)) :
    s+t+u ≤ 3/2 := by
  by_contra! lt
  have h := mul_nonneg (sub_nonneg.mpr lt.le)
    (show 0 ≤ 3/2+(3-s-t-u) by linarith only [sl,tl,ul])
  linarith only [high,h,sq_nonneg (s-t),sq_nonneg (t-u),sq_nonneg (u-s)]

private lemma negWeight {i V S : ℝ} (v0 : 0 ≤ V) (vl : V ≤ 1)
    (sl : s < 1) (ps : s ≤ P) (fi : i ≤ s) (sn : 0 ≤ S) (sm : S ≤ 3/2) :
    0 ≤ V/9*(3-3*s+S) ∧ 2*(V/9*(3-3*s+S)) ≤ V*(1-2*P/3)+(P-i) := by
  constructor
  · exact mul_nonneg (by linarith only [v0]) (by linarith only [sl,sn])
  · linarith only [mul_nonneg v0 (sub_nonneg.mpr sm),
      mul_nonneg (sub_nonneg.mpr vl) (sub_nonneg.mpr ps),ps,fi]

private lemma negHeavy {i j k : ℝ}
    (zp : 0 < z) (zl : 3*z ≤ 1) (pl : P < 1) (ql : Q < 1) (rl : R < 1)
    (mn : 0 ≤ M) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (iw : i ≤ s) (jt : j ≤ t) (ku : k ≤ u) (ps : s ≤ P) (qt : t ≤ Q) (ru : u ≤ R)
    (ij : i+j ≤ 1) (ik : i+k ≤ 1) (jk : j+k ≤ 1)
    (sn : 0 ≤ s+t+u) (sm : s+t+u ≤ 3/2) (high : 1 < i+j+k) :
    (1-P)*(1-Q)*(1-R)-i*(s-P)-j*(t-Q)-k*(u-R) < E := by
  let V := i+j+k-1
  have sum : i+j+k = 1+V := by unfold V; ring
  have v0 : 0 ≤ V := sub_nonneg.mpr high.le
  have vi : V ≤ i := by linarith only [sum,jk]
  have vj : V ≤ j := by linarith only [sum,ik]
  have vk : V ≤ k := by linarith only [sum,ij]
  have vl : V ≤ 1 := (vi.trans iw).trans (ps.trans pl.le)
  obtain ⟨a0,ca⟩ := negWeight v0 vl (lt_of_le_of_lt ps pl) ps iw sn sm
  obtain ⟨b0,cb⟩ := negWeight v0 vl (lt_of_le_of_lt qt ql) qt jt sn sm
  obtain ⟨c0,cc⟩ := negWeight v0 vl (lt_of_le_of_lt ru rl) ru ku sn sm
  exact negPaid zp zl pl ql rl mn an bn cn paid
    (iw.trans ps) (jt.trans qt) (ku.trans ru) v0 vi vj vk sum
    a0 b0 c0 (by ring) ca cb cc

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


end
end ColoringHigh
open ColoringHigh in
set_option maxHeartbeats 800000 in
theorem coloring_profile_projection_nonpositive {z E M s t u P Q R x y v a b c : ℝ}
    (zp : 0 < z) (zl : 3*z ≤ 1) (en : 0 ≤ E)
    (sp : 0 < s) (tp : 0 < t) (up : 0 < u)
    (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R)
    (pl : P < 1) (ql : Q < 1) (rl : R < 1) (big : 1 ≤ P+Q+R)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R)
    (mn : 0 ≤ M)
    (paid : Paid z E M s t u P Q R x y v a b c)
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
      (negPlain zp zl pl ql rl mn an bn cn paid
        (f0.trans fi) ip (g0.trans gj) jq k0 kr sum)
  rcases le_or_gt ((1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t)) 1 with small|high
  · obtain ⟨i,j,k,fi,ip,gj,jq,hk,kr,sum,_⟩ :=
      negPick (f1.trans ps) (f2.trans qt) (f3.trans ru) small big
    exact lt_of_le_of_lt (negTangent sl tl rl ps qt ru fi gj hk)
      (negPlain zp zl pl ql rl mn an bn cn paid
        (f0.trans fi) ip (g0.trans gj) jq (h0.trans hk) kr sum)
  have ik : (1-t)*(1-u)+(1-s)*(1-t) ≤ 1 := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr sl.le) tp.le]
  have jk : (1-s)*(1-u)+(1-s)*(1-t) ≤ 1 := by
    linarith only [f2,mul_nonneg sp.le (sub_nonneg.mpr tl.le)]
  have heavy := negHeavy zp zl pl ql rl mn an bn cn paid f1 f2 f3 ps qt ru ij ik jk
    (add_nonneg (add_nonneg sp.le tp.le) up.le) (negShort sl tl ul high) high
  exact lt_of_le_of_lt (negTangent sl tl rl ps qt ru le_rfl le_rfl le_rfl) heavy

namespace ColoringHigh
noncomputable section
variable {z E M s t u P Q R x y v a b c : ℝ}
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
    (gs : grid z s) (gx : grid z (s-P+x)) (pos : 0 < s-P)
    (pmax : P ≤ 1-z) (qmax : Q ≤ 1-z) (bn : 0 ≤ b) (bz : b ≤ z)
    (yk : grid z (t-Q+b)) (yk' : grid z (t-Q+b-z))
    (yt : t-Q+b ≤ t) (yu : t-Q+b ≤ u) (test : tests z E s t u) :
    E ≤ chain s t u (s-P) (t-Q) +
      (if R = 0 then z*x + (1-P)*(1-Q)*b else z*(x+b)) := by
  obtain ⟨a,an,az,xl,xl',least⟩ := interpCell zp pos
  have xs := least _ gs (sub_le_self s pp)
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


end
end ColoringHigh
open ColoringHigh in
theorem coloring_profile_projection_interpolate {z E s t u P Q R x y : ℝ}
    (zp : 0 < z) (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (sp : 0 < s) (tp : 0 < t) (up : 0 < u)
    (f1 : (1-t)*(1-u) ≤ s)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R)
    (pl : P < 1) (ql : Q < 1) (rl : R < 1) (big : 1 ≤ P+Q+R)
    (xn : 0 ≤ x) (yn : 0 ≤ y)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R) (pos : 0 < t-Q)
    (gs : grid z s) (gt : grid z t) (gu : grid z u)
    (gx : grid z (s-P+x)) (gy : grid z (t-Q+y))
    (qmax : Q ≤ 1-z) (pmax : 1-z < P → s-P ≤ 0)
    (test : tests z E s t u) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ y ∧ (R = 0 → d ≤ (u-R)-(t-Q)) ∧
    E ≤ chain s t u (s-P) (t-Q) +
      (if 1-z < P then (1-P)*z*d
       else if R = 0 then z*x + (1-P)*(1-Q)*d else z*(x+d)) := by
  obtain ⟨d,dn,dz,yk,yk',least⟩ := interpCell zp pos
  have yt := least _ gt (sub_le_self t qp)
  have yu := least _ gu (top.trans (sub_le_self u rp))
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
  exact interpPositive zp pp qp big xn ord top gs gx (lt_of_not_ge low) (le_of_not_gt p)
    qmax dn dz yk yk' yt yu test

namespace ColoringHigh
noncomputable section
variable {z E M s t u P Q R x y v a b c : ℝ}
private lemma positive_cov {i V A : ℝ}
    (h : Q = 0 ∨ R = 0 ∨ i+2*A ≤ V+(1-z)*P) :
    Q = 0 ∨ R = 0 ∨ (1-z)*(1-P+0*P) ≤ 1-z-i+V-2*A := by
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
  have val := paid i j k z V A B C 0 ip il jp jl kp kl zp.le le_rfl total
    ap bp cp rev fa fb fc le_rfl (positive_cov ca) (positive_cov cb) (positive_cov cc)
    (by
      simp only [mul_zero, zero_div, sub_zero, mul_one]
      linarith only [vl])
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
    (zp : 0 < z) (zl : 3*z ≤ 1) (en : 0 ≤ E)
    (sp : 0 < s) (tp : 0 < t) (up : 0 < u)
    (sl : s < 1) (tl : t < 1) (ul : u < 1)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (pp : 0 ≤ P) (qp : 0 ≤ Q) (rp : 0 ≤ R)
    (pl : P < 1) (ql : Q < 1) (rl : R < 1) (big : 1 ≤ P+Q+R)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (h1 : s-P = M-x-a) (h2 : t-Q = M-y-b) (h3 : u-R = M-v-c)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R)
    (paid : Paid z E M s t u P Q R x y v a b c)
    (pos : 0 < t-Q)
    (gp : P = 0 ∨ z ≤ P) (gq : Q = 0 ∨ z ≤ Q) (gr : R = 0 ∨ z ≤ R)
    (qmax : Q ≤ 1-z) (rmax : R ≤ 1-z)
    (pmax : 1-z < P → s-P = -x ∧ b = 0 ∧ c = 0 ∧ M = a)
    (pv : R = 0 → v = 0)
    (d : ℝ) (dn : 0 ≤ d) (dy : d ≤ y) (dist : R = 0 → d ≤ (u-R)-(t-Q)) :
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

lemma aligned (zp : 0 < z) (zl : 3*z ≤ 1) (en : 0 ≤ E)
    (ds : Dim z E M s P x a) (dt : Dim z E M t Q y b) (du : Dim z E M u R v c)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
    (mn : a+b+c ≤ M) (big : 1 ≤ P+Q+R)
    (pay : Paid z E M s t u P Q R x y v a b c)
    (ord : s-P ≤ t-Q) (top : t-Q ≤ u-R) (test : tests z E s t u) : False := by
  obtain ⟨sp,sl,pp,pl,xn,an,h1,gs,gx,gp,_,lp⟩ := ds
  obtain ⟨tp,tl,qp,ql,yn,bn,h2,gt,gy,gq,_,lq⟩ := dt
  obtain ⟨up,ul,rp,rl,vn,cn,h3,gu,_,gr,pv,lr⟩ := du
  rcases le_or_gt (t-Q) 0 with low|pos
  · have zero : grid z 0 := ⟨0,by simp⟩
    have nice : E ≤ (1-s)*(1-t)*(1-u) := by
      have q := test 0 0 zero zero le_rfl sp.le tp.le up.le
      unfold chain at q
      linarith only [q]
    exact (coloring_profile_projection_nonpositive zp zl en sp tp up sl tl ul f1 f2 f3 pp qp rp pl ql rl big xn yn vn
      an bn cn h1 h2 h3 ord top (by linarith only [an,bn,cn,mn]) pay low).not_ge nice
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
  obtain ⟨d,dn,dy,dist,bound⟩ := coloring_profile_projection_interpolate zp sl tl ul sp tp up f1 pp qp rp pl ql rl big xn yn
    ord top pos gs gt gu gx gy qm (fun p => by linarith only [(pm p).1,xn]) test
  exact (positive zp zl en sp tp up sl tl ul f1 f2 f3 pp qp rp pl ql rl big xn yn vn
      an bn cn h1 h2 h3 ord top pay pos gp gq gr qm rm pm pv d dn dy dist).not_ge bound
lemma tests.last (ts : tests z E s t u) : tests z E s u t := by
  intro l k gl gk lk ls ku kt
  simpa only [chain,mul_comm (1-u+k) (1-t+k)] using ts l k gl gk lk ls kt ku

lemma tests.shift (ts : tests z E s t u) (ord : s ≤ t) : tests z E t s u := by
  intro l k gl gk lk _ ks ku
  have a := ts l k gl gk lk (lk.trans ks) (ks.trans ord) ku
  unfold chain at *
  linarith only [a,mul_nonneg (mul_nonneg (sub_nonneg.mpr ord)
    (sub_nonneg.mpr lk)) (sub_nonneg.mpr ku)]


end
end ColoringHigh
open ColoringHigh in
theorem coloring_profile_projection_sorted {z E M s t u P Q R x y v a b c : ℝ} (zp : 0 < z) (zl : 3*z ≤ 1) (en : 0 ≤ E)
    (ds : Dim z E M s P x a) (dt : Dim z E M t Q y b) (du : Dim z E M u R v c)
    (f1 : (1-t)*(1-u) ≤ s) (f2 : (1-s)*(1-u) ≤ t) (f3 : (1-s)*(1-t) ≤ u)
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
    · exact aligned zp zl en ds dt du f1 f2 f3 mn big pay st' tu' test
    rcases le_total (s-P) (u-R) with su'|us'
    · exact aligned zp zl en ds du dt ff1 f3 f2 (by linarith only [mn])
        (by linarith only [big]) pay.last su' ut' test.last
    exact aligned zp zl en du ds dt f3 ff1 ff2 (by linarith only [mn])
      (by linarith only [big]) pay.last.swap us' st' us
  rcases le_total (s-P) (u-R) with su'|us'
  · exact aligned zp zl en dt ds du f2 f1 ff3 (by linarith only [mn])
      (by linarith only [big]) pay.swap ts' su' ts
  rcases le_total (t-Q) (u-R) with tu'|ut'
  · exact aligned zp zl en dt du ds ff2 ff3 f1 (by linarith only [mn])
      (by linarith only [big]) pay.swap.last tu' us' ts.last
  exact aligned zp zl en du dt ds ff3 ff2 ff1 (by linarith only [mn])
    (by linarith only [big]) pay.last.swap.last ut' ts' us.last
namespace ColoringHigh
noncomputable section
variable {z E M s t u P Q R x y v a b c : ℝ}
lemma grid.add {z a b : ℝ} (ga : grid z a) (gb : grid z b) : grid z (a+b) := by
  obtain ⟨i,rfl⟩ := ga
  obtain ⟨j,rfl⟩ := gb
  exact ⟨i+j,by rw [Nat.cast_add,add_mul]⟩

lemma grid.nonneg {z a : ℝ} (ha : grid z a) (zp : 0 < z) : 0 ≤ a := by
  obtain ⟨i,rfl⟩ := ha
  positivity

open Finset ColoringDiff in
lemma row_card {n : ℕ} (X Y Z : Finset (Fin n)) (z : ℝ) :
    (X.card:ℝ)*z = ((solo X Y Z).card:ℝ)*z + (((pair Y X Z).card:ℝ)*z +
      ((pair Z X Y).card:ℝ)*z + ((core X Y Z).card:ℝ)*z) := by
  have a : Disjoint (solo X Y Z) (pair Y X Z) := by
    rw [disjoint_left]; intro i
    simp only [solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have b : Disjoint (solo X Y Z ∪ pair Y X Z) (pair Z X Y) := by
    rw [disjoint_left]; intro i
    simp only [solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have c : Disjoint (solo X Y Z ∪ pair Y X Z ∪ pair Z X Y) (core X Y Z) := by
    rw [disjoint_left]; intro i
    simp only [solo,pair,core,mem_sdiff,mem_union,mem_inter]; tauto
  have e : solo X Y Z ∪ pair Y X Z ∪ pair Z X Y ∪ core X Y Z = X := by
    ext i; simp only [solo,pair,core,mem_sdiff,mem_union,mem_inter]; tauto
  have k := congrArg Finset.card e
  rw [card_union_of_disjoint c,card_union_of_disjoint b,card_union_of_disjoint a] at k
  rw [← k]
  push_cast
  ring
lemma margins (zp : 0 < z) (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (en : 0 ≤ E) (test : tests z E s t u) : u+E < 1 ∧ 3*z ≤ 1 := by
  have sp : 0 < s := by linarith
  have tp : 0 < t := sp.trans_le st
  have sl : s < 1 := st.trans_lt (tu.trans_lt ul)
  have tl := tu.trans_lt ul
  have gz : grid z 0 := ⟨0,by simp⟩
  have ge : grid z z := ⟨1,by simp⟩
  constructor
  · have v := test 0 0 gz gz le_rfl sp.le tp.le (tp.le.trans tu)
    have lt := mul_lt_of_lt_one_left (sub_pos.mpr ul)
      (show (1-s)*(1-t)<1 from (mul_lt_of_lt_one_left (sub_pos.mpr tl)
        (sub_lt_self 1 sp)).trans (sub_lt_self 1 tp))
    unfold chain at v
    linarith only [v,lt]
  by_contra! neg
  have f := test z z ge ge le_rfl (by linarith) (by linarith) (by linarith)
  have p := mul_le_mul (show 1-t+z ≤ 2/3 by linarith) (show 1-u+z ≤ 2/3 by linarith)
    (by linarith) (by norm_num)
  have k := mul_le_mul (show 1-s+z ≤ 2/3 by linarith) p
    (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  unfold chain at f
  linarith only [en,neg,k,f]
set_option maxHeartbeats 1300000 in
lemma low_paid {h a b c x y v n o l I J L e U K : ℝ}
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (zp : 0 ≤ z) (en : 0 ≤ e) (hn : 0 ≤ h) (un : 0 ≤ U) (kn : 0 ≤ K)
    (s1 : s = P-x+b+c+h) (s2 : t = Q-y+a+c+h) (s3 : u = R-v+a+b+h)
    (all : e+x+y+v+n+o+l ≤ E)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (vn : 0 ≤ v) (nn : 0 ≤ n) (on' : 0 ≤ o) (ln : 0 ≤ l)
    (b1 : J+L+U+K ≤ (1-z)*(E-e-x-o-l))
    (b2 : I+L+U+K ≤ (1-z)*(E-e-y-n-l))
    (b3 : I+J+U+K ≤ (1-z)*(E-e-v-n-o))
    (mon : 1-P^2-Q^2-R^2+2*P*Q*R ≤
      (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E) :
    (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+l+L)+(h+e+U+K) ≤
      (1-P)*(1-Q)*(1-R) := by
  have a1 : J+L+U+K ≤ E-e-x-o-l := by
    linarith only [b1,mul_nonneg zp (show 0 ≤ E-e-x-o-l by linarith only [all,yn,vn,nn])]
  have a2 : I+L+U+K ≤ E-e-y-n-l := by
    linarith only [b2,mul_nonneg zp (show 0 ≤ E-e-y-n-l by linarith only [all,xn,vn,on'])]
  have a3 : I+J+U+K ≤ E-e-v-n-o := by
    linarith only [b3,mul_nonneg zp (show 0 ≤ E-e-v-n-o by linarith only [all,xn,yn,ln])]
  rw [s1,s2,s3] at mon
  linarith only [mon,
    mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1+P-Q-R by linarith only [sm,pn]),
    mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1+Q-P-R by linarith only [sm,qn]),
    mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1+R-P-Q by linarith only [sm,rn]),
    mul_nonneg (sub_nonneg.mpr sm) (show 0 ≤ e+h+U+K by positivity)]

end
end ColoringHigh

open ColoringHigh ColoringDiff ColoringProjection Finset in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_projection_deficit {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (small : r < z) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    tests z E s t u →
    ∃ P Q V : ℝ,
      ((solo R S T).card:ℝ)*z ≤ P ∧ ((solo S R T).card:ℝ)*z ≤ Q ∧
      ((solo T R S).card:ℝ)*z ≤ V ∧ P+Q+V < 1 ∧
      (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E <
        1-P^2-Q^2-V^2+2*P*Q*V := by
  intro s t u sz st tu ul f1 test
  have en := (quad zp bd (q := 1) zero_lt_one le_rfl).1
  obtain ⟨ue,zl⟩ := margins zp sz st tu ul en test
  let p := ((solo R S T).card:ℝ)*z
  let q := ((solo S R T).card:ℝ)*z
  let g := ((solo T R S).card:ℝ)*z
  let a := ((pair R S T).card:ℝ)*z
  let b := ((pair S R T).card:ℝ)*z
  let c := ((pair T R S).card:ℝ)*z
  let h := ((core R S T).card:ℝ)*z
  let M := h+a+b+c
  have gp : grid z p := ⟨_,rfl⟩
  have gq : grid z q := ⟨_,rfl⟩
  have gg : grid z g := ⟨_,rfl⟩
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
    rwa [show pair R T S = pair R S T by rw [pair,pair,inter_comm T S],
      show pair S T R = pair S R T by rw [pair,pair,inter_comm T R],
      show core T R S = core R S T by simp only [core,inter_comm,inter_left_comm]] at r
  have ps : p+E<1 := by linarith only [h1,asg.nonneg zp,st,tu,ue]
  have qt : q+E<1 := by linarith only [h2,bsg.nonneg zp,tu,ue]
  have gu : g+E<1 := by linarith only [h3,csg.nonneg zp,ue]
  obtain ⟨x,y,v,d,f,l,I,J,L,e,U,K,xn,yn,vn,dn,fn',ln,ni,nj,nl,ne,nu,nk,
    xe,ye,ve,_,_,_,_,cap1,cap2,cap3,_,all,a1,a2,a3,rev1,rev2,rev3,fwd,k1,k2,k3,bad⟩ :=
    coloring_profile_projection_cuts hr zp (by linarith only [zl]) bd small ps qt gu
  have sp : 0 < s := by linarith only [sz,zp]
  have tp := sp.trans_le st
  have up := tp.trans_le tu
  have dx := make_dim (P := p+x) zp (show x ≤ E by linarith only [all,ne,yn,vn,dn,fn',ln])
    sp (by linarith only [st,tu,ue]) xn an (asg.nonneg zp) h1 rfl xe gp asg
  have dy := make_dim (P := q+y) zp (show y ≤ E by linarith only [all,ne,xn,vn,dn,fn',ln])
    tp (by linarith only [tu,ue]) yn bn (bsg.nonneg zp) h2 rfl ye gq bsg
  have dv := make_dim (P := g+v) zp (show v ≤ E by linarith only [all,ne,xn,yn,dn,fn',ln])
    up ue vn cn (csg.nonneg zp) h3 rfl ve gg csg
  have pp : s-(p+x)=M-x-a := by linarith only [h1]
  have qq : t-(q+y)=M-y-b := by linarith only [h2]
  have rr : u-(g+v)=M-v-c := by linarith only [h3]
  have total : 3*K ≤ 2*((p+x)*I+(q+y)*J+(g+v)*L) := by linarith only [k1,k2,k3]
  have fail : (1-(p+x))*(1-(q+y))*(1-(g+v)) <
      (1-(p+x))*(a+d+I)+(1-(q+y))*(b+f+J)+(1-(g+v))*(c+l+L)+(h+e+U+K) := by
    simpa only [← sub_add_eq_sub_sub] using bad
  rcases lt_or_ge ((p+x)+(q+y)+(g+v)) 1 with lo|high
  · refine ⟨p+x,q+y,g+v,le_add_of_nonneg_right xn,le_add_of_nonneg_right yn,
      le_add_of_nonneg_right vn,lo,?_⟩
    have ep : 0 ≤ p+x := add_nonneg (gp.nonneg zp) xn
    have eq : 0 ≤ q+y := add_nonneg (gq.nonneg zp) yn
    have er : 0 ≤ g+v := add_nonneg (gg.nonneg zp) vn
    by_contra! mon
    exact fail.not_ge (low_paid ep eq er lo.le zp.le ne hn nu nk
      (show s=p+x-x+b+c+h by unfold M at h1; linarith only [h1])
      (show t=q+y-y+a+c+h by unfold M at h2; linarith only [h2])
      (show u=g+v-v+a+b+h by unfold M at h3; linarith only [h3])
      all xn yn vn dn fn' ln a1 a2 a3 mon)
  exfalso
  have pay := priced (by linarith only [zl] : 0 < 1-z) nu nk ni nj nl dn fn' ln
    (show M=h+a+b+c from rfl) pp qq rr all cap1 cap2 cap3 total (fwd zl).1
    (fwd zl).2.1 (fwd zl).2.2 rev1 rev2 rev3 fail
  have f2 : (1-s)*(1-u) ≤ t := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr st) up.le]
  have f3 : (1-s)*(1-t) ≤ u := by
    linarith only [f2,mul_nonneg (sub_nonneg.mpr tu) sp.le]
  exact coloring_profile_projection_sorted zp zl en dx dy dv f1 f2 f3 (by unfold M; linarith only [hn])
    high pay st (st.trans tu) test
