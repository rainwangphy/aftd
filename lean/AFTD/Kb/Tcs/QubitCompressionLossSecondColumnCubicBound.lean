import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossSecondColumnPhases
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# qubit_compression_loss_second_column_cubic_bound

Topic: quantum   Node: 092df8c3357d

Provenance: helper lemma. OP-3544. Part of the conditional second-column argument for qubit_compression_loss_critical_dimension_uniform_gain, using arXiv:2612.14414 Eq. (3).

For a traceless Hermitian family, let e be the entrywise sum of squared moduli and w its row sums. Assume w is at most three and the map of real diagonal coefficients into the vector of traces against the family is contractive. Fix x and put y_i=(2n−3)e_ix. For every L≥4 an orthonormal two-frame exists with the displayed loss bound. Its gain uses the sum of squares away from x, with deductions for the cubic tail divided by L and the square of the sum over all indices divided by n−1.
-/

namespace QAdjust
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m : ℕ}
abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Fam (n m : ℕ) := Fin m → Sq n
abbrev Vec (n : ℕ) := Fin n → ℝ

def E (A : Fam n m) (i k : Fin n) : ℝ := ∑ j, normSq (A j i k)
def W (A : Fam n m) (i : Fin n) : ℝ := ∑ k, E A i k
def P (x : Fin n) (h : Vec n) (i : Fin n) := (1 + h i - if i=x then 1 else 0)/((n:ℝ)-1)
def D (A : Fam n m) (h : Vec n) (j : Fin m) := ∑ i, (h i:ℂ) * A j i i
def V (h : Vec n) := ∑ i, h i^2
def bil (e : Fin n → Fin n → ℝ) (u v : Vec n) := ∑ i, ∑ k, u i*v k*e i k

lemma symm (A : Fam n m) (ha : ∀ j, (A j).IsHermitian) (i k : Fin n) :
    E A i k = E A k i := by
  refine sum_congr rfl fun j _ => ?_
  have e : conj (A j i k) = A j k i := congrFun (congrFun (ha j).eq k) i
  rw [← e,normSq_conj]

lemma pprops (hn : 2≤n) (x : Fin n) (h : Vec n) (hh : ∀ i, -1≤h i)
    (s : ∑ i, h i = 0) (hx : h x=0) :
    (∀ i, 0 ≤ P x h i) ∧ ∑ i, P x h i=1 ∧ P x h x=0 := by
  have m : (0:ℝ)<n-1 := by
    have u : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  refine ⟨fun i => div_nonneg ?_ m.le,?_,by simp [P,hx]⟩
  · split
    · subst i; simp [hx]
    linarith [hh i]
  simp only [P,← sum_div,sum_sub_distrib,sum_add_distrib,s]
  simp [ne_of_gt m]

lemma dform (A : Fam n m) (ht : ∀ j, (A j).trace = 0)
    (hn : 2≤n) (x : Fin n) (h : Vec n) (j : Fin m) :
    ((n:ℝ)-1)^2 * normSq (A j x x - ∑ i, (P x h i:ℂ)*A j i i) =
      normSq ((n:ℂ)*A j x x - D A h j) := by
  have u : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have b : ((n:ℝ)-1:ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr u.ne')
  have e : ((↑((n:ℝ)-1)):ℂ) * (A j x x - ∑ i, (P x h i:ℂ)*A j i i) =
      (n:ℂ)*A j x x - D A h j := by
    have g (i : Fin n) :
        (↑((n:ℝ)-1):ℂ) * ((P x h i:ℂ)*A j i i) =
        A j i i + (h i:ℂ)*A j i i - if i=x then A j x x else 0 := by
      rw [← mul_assoc,P,ofReal_div,mul_div_cancel₀ _ (by simpa using b)]
      by_cases a : i=x
      · subst i; simp
      simp [a,add_mul]
    have z : (∑ i, A j i i) = 0 := ht j
    rw [mul_sub,mul_sum]
    simp only [g,sum_sub_distrib,sum_add_distrib,z]
    simp [D]
    <;> ring
  rw [← e,normSq_mul,normSq_ofReal,sq]

lemma control (r L : ℝ) (_hl : 0<L) (x y : ℂ) :
    L * (normSq ((r:ℂ)*x-y) - r^2 * normSq x) ≤
    2*r^2 * normSq x + (L+L^2/2) * normSq y := by
  have g := normSq_nonneg (((2*r:ℝ):ℂ)*x+(L:ℂ)*y)
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
    sub_re,sub_im] at g ⊢
  linarith only [g]

lemma diagonal (A : Fam n m) (ht : ∀ j, (A j).trace = 0) (hn : 2≤n)
    (x : Fin n) (h : Vec n) (L : ℝ) (hl : 0<L)
    (b : ∑ j, normSq (D A h j) ≤ V h) :
    L*(((n:ℝ)-1)^2 * (∑ j, normSq (A j x x - ∑ i, (P x h i:ℂ)*A j i i))
      - (n:ℝ)^2 * E A x x) ≤
    2*(n:ℝ)^2*E A x x + (L+L^2/2) * V h := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by positivity : 0≤L+L^2/2)))
  unfold E
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib,dform A ht hn x h]
  refine sum_le_sum fun j _ => ?_
  simpa only [ofReal_natCast] using control (n:ℝ) L hl (A j x x) (D A h j)

lemma scaled (hn : 2≤n) (x : Fin n) (h : Vec n) (i : Fin n) :
    ((n:ℝ)-1)*P x h i = 1+h i - if i=x then 1 else 0 := by
  have u : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  rw [P,mul_div_cancel₀ _ (sub_ne_zero.mpr u.ne')]

lemma exchange (A : Fam n m) (ha : ∀ j, (A j).IsHermitian) (a : Vec n) :
    (∑ i, ∑ k, a k * E A i k) = ∑ i, a i * W A i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [W,mul_sum]
  exact sum_congr rfl fun k _ => by rw [symm A ha k i]

lemma bilinear (A : Fam n m) (ha : ∀ j, (A j).IsHermitian) (u : Vec n) :
    bil (E A) (fun i => 1+u i) (fun i => 1+u i) =
      (∑ i, W A i) + 2 * (∑ i, u i * W A i) + bil (E A) u u := by
  have t (i k : Fin n) :
      (1+u i)*(1+u k)*E A i k =
        E A i k + u i * E A i k + u k * E A i k + u i*u k*E A i k := by ring
  simp only [bil,t,sum_add_distrib,exchange A ha u]
  simp only [W,← mul_sum]
  ring

lemma bilBound (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (hw : ∀ i, W A i ≤ 3) (h : Vec n) :
    bil (E A) h h ≤ 3*V h := by
  have e : 2 * bil (E A) h h ≤
      ∑ i, ∑ k, (h i^2 * E A i k + h k^2 * E A i k) := by
    simp only [bil,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    have g : 0 ≤ E A i k := sum_nonneg fun _ _ => normSq_nonneg _
    linarith only [mul_nonneg (sq_nonneg (h i-h k)) g]
  simp only [sum_add_distrib,exchange A ha (fun i => h i^2)] at e
  have r : (∑ i, ∑ k, h i^2 * E A i k) = ∑ i, h i^2 * W A i := by
    simp only [W,mul_sum]
  rw [r] at e
  have w : (∑ i, h i^2 * W A i) ≤ 3*V h := by
    rw [V,mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  linarith only [w,e]

lemma weighted (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (hn : 2≤n) (x : Fin n) (h : Vec n) :
    ((n:ℝ)-1)^2 * bil (E A) (P x h) (P x h) =
      (∑ i, W A i) + 2 * (∑ i, h i * W A i) + bil (E A) h h -
      2 * (W A x + ∑ i, h i * E A i x) + E A x x := by
  let a := fun i => 1+h i
  let b := fun i => a i - if i=x then (1:ℝ) else 0
  have u : ((n:ℝ)-1)^2 * bil (E A) (P x h) (P x h) = bil (E A) b b := by
    simp only [bil,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [show b i = ((n:ℝ)-1) * P x h i from (scaled hn x h i).symm,
        show b k = ((n:ℝ)-1) * P x h k from (scaled hn x h k).symm]
    ring
  have f (i k : Fin n) : b i * b k * E A i k = a i*a k*E A i k -
      (if i=x then a k*E A k x else 0) - (if k=x then a i*E A i x else 0) +
      (if i=x then if k=x then E A x x else 0 else 0) := by
    by_cases ii : i=x
    · subst i
      by_cases kk : k=x
      · subst k; simp [b]; ring
      simp [b,kk,symm A ha k x]; ring
    by_cases kk : k=x
    · subst k; simp [b,ii]; ring
    simp [b,ii,kk]
  have t : (∑ i, a i * E A i x) = W A x + ∑ i, h i * E A i x := by
    simp only [a,add_mul,one_mul,sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => symm A ha i x
  rw [u,← bilinear A ha h]
  change bil (E A) b b = bil (E A) a a - _ + _
  simp only [bil,f,sum_add_distrib,sum_sub_distrib]
  simp [t]
  <;> ring

lemma linear (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (hn : 2≤n) (x : Fin n) (h : Vec n) :
    ((n:ℝ)-1) * (∑ i, P x h i * E A i x) = W A x + (∑ i, h i * E A i x) - E A x x := by
  simp only [mul_sum,← mul_assoc,scaled hn x h,sub_mul,add_mul,one_mul,ite_mul,
    zero_mul,sum_sub_distrib,sum_add_distrib]
  have d : (∑ i, E A i x) = W A x := sum_congr rfl fun i _ => symm A ha i x
  simp [d]

lemma exists_score (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (x : Fin n) (p : Vec n) (hp : ∀ i, 0 ≤ p i) (s : ∑ i, p i=1) (hx : p x=0) :
    ∃ Q : QFiber.Frame n, Qᴴ*Q=1 ∧ 2 * qubit_compression_loss A Q ≤
      (∑ j, normSq (A j x x - ∑ i, (p i : ℂ) * A j i i)) +
        bil (E A) p p + 4 * ∑ i, p i * E A i x := by
  obtain ⟨Q,q,_,_,b⟩ := qubit_compression_loss_second_column_phases A ha x p hp s hx
  refine ⟨Q,q,b.trans ?_⟩
  have e : bil (E A) p p = ∑ j, ∑ i, ∑ k, p i*p k*normSq (A j i k) := by
    unfold bil E
    simp only [mul_sum]
    rw [sum_comm (f:=fun j i => ∑ k, p i * p k * normSq (A j i k))]
    exact sum_congr rfl fun i _ => sum_comm
  have f : (∑ i, p i * E A i x) = ∑ j, ∑ i, p i * normSq (A j i x) := by
    simp only [E,mul_sum]
    rw [sum_comm]
  rw [e,f,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => add_le_add (add_le_add le_rfl ?_) le_rfl
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  split
  · exact mul_nonneg (mul_nonneg (hp i) (hp k)) (normSq_nonneg _)
  exact le_rfl

lemma werror (A : Fam n m) (h : Vec n) (L : ℝ) (s : ∑ i, h i=0) :
    2*L * (∑ i, h i * W A i) ≤ 2*(∑ i, (W A i-1)^2) + L^2/2 * V h := by
  rw [show (∑ i, h i * W A i) = ∑ i, h i * (W A i-1) by
      simp only [mul_sub,mul_one,sum_sub_distrib,s,sub_zero]]
  simp only [V,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (2*(W A i-1) - L*h i)]

lemma adjusted (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace = 0) (hn : 2≤n) (hw : ∀ i, W A i≤3)
    (x : Fin n) (h : Vec n) (hh : ∀ i, -1≤h i)
    (s : ∑ i, h i=0) (hx : h x=0) (b : ∑ j, normSq (D A h j) ≤ V h)
    (L : ℝ) (hl : 0<L)
    (gain : (2*(n:ℝ)-3) * (∑ i, h i * E A i x) ≤ -L * V h) :
    ∃ Q : QFiber.Frame n, Qᴴ*Q=1 ∧
      L * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q -
        ((∑ i, W A i)+(4*(n:ℝ)-6)*W A x+((n:ℝ)^2-4*(n:ℝ)+5)*E A x x)) ≤
        2*(∑ i, (W A i-1)^2) + 2*(n:ℝ)^2 * E A x x - (L^2-4*L)*V h := by
  obtain ⟨h1,h2,h3⟩ := pprops hn x h hh s hx
  obtain ⟨Q,q,u⟩ := exists_score A ha x _ h1 h2 h3
  refine ⟨Q,q,?_⟩
  have score := mul_le_mul_of_nonneg_left u (show 0≤L*((n:ℝ)-1)^2 by positivity)
  have v := mul_le_mul_of_nonneg_left (bilBound A ha hw h) hl.le
  have g := mul_le_mul_of_nonneg_left gain hl.le
  have e := weighted A ha hn x h
  have z := linear A ha hn x h
  have d := diagonal A ht hn x h L hl b
  have w := werror A h L s
  linarith only [score,v,g,d,w,congrArg (fun y => L*y) e,
    congrArg (fun y => L*((n:ℝ)-1)*y) z]
end
end QAdjust
theorem qubit_compression_loss_second_column_deformation {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace = 0) (hn : 2≤n)
    (e : Fin n → Fin n → ℝ) (he : ∀ i k, e i k = ∑ j, Complex.normSq (A j i k))
    (w : Fin n → ℝ) (ew : ∀ i, w i = ∑ k, e i k) (hw : ∀ i, w i≤3)
    (x : Fin n) (h : Fin n → ℝ) (hh : ∀ i, -1≤h i)
    (s : ∑ i, h i=0) (hx : h x=0)
    (b : ∑ j, Complex.normSq (∑ i, (h i:ℂ) * A j i i) ≤ ∑ i, h i^2)
    (L : ℝ) (hl : 0<L)
    (gain : (2*(n:ℝ)-3) * (∑ i, h i * e i x) ≤ -L * ∑ i, h i^2) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q=1 ∧
      L * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q -
        ((∑ i, w i)+(4*(n:ℝ)-6)*w x+((n:ℝ)^2-4*(n:ℝ)+5)*e x x)) ≤
        2*(∑ i, (w i-1)^2) + 2*(n:ℝ)^2 * e x x - (L^2-4*L)*(∑ i, h i^2)
  :=
by
  have de : e = QAdjust.E A := funext fun i => funext (he i)
  subst e
  have dw : w = QAdjust.W A := funext ew
  subst w
  exact QAdjust.adjusted A ha ht hn hw x h hh s hx b L hl gain
namespace QAdjust
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m : ℕ}

lemma clip (x : Fin n) (hn : 2 ≤ n) (L : ℝ) (hl : 4 ≤ L)
    (y : Vec n) (hy : ∀ i, 0 ≤ y i) :
    ∃ h : Vec n, (∀ i, -1 ≤ h i) ∧ (∑ i, h i) = 0 ∧ h x = 0 ∧
    (∑ i, h i * y i) ≤ -L*V h ∧
    (∑ i ∈ univ.erase x, y i^2) - (∑ i ∈ univ.erase x, y i^3)/L -
      (∑ i, y i)^2 / ((n:ℝ)-1) ≤ L^2*V h := by
  let s := univ.erase x
  let z := fun i => min L (y i)
  let a := (∑ i ∈ s, z i) / ((n:ℝ)-1)
  have lp : 0<L := by linarith
  have np : 0<(n:ℝ)-1 := by
    have u : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have cz : (s.card:ℝ) = (n:ℝ)-1 := by
    simp [s,card_erase_of_mem,Nat.cast_sub (by omega : 1≤n)]
  have zn (i) : 0≤z i := le_min lp.le (hy i)
  have zl (i) : z i≤L := min_le_left _ _
  have za : ((n:ℝ)-1)*a = ∑ i ∈ s, z i := mul_div_cancel₀ _ np.ne'
  have an : 0≤a := div_nonneg (sum_nonneg fun i _ => zn i) np.le
  have al : a≤L := by
    apply le_of_mul_le_mul_left _ np
    rw [za]
    have e := sum_le_sum (s:=s) fun i _ => zl i
    simpa only [sum_const,nsmul_eq_mul,cz] using e
  let h := fun i => if i=x then 0 else (a-z i)/L
  have hz : h x=0 := if_pos rfl
  have eq (i) (hi : i∈s) : L*h i=a-z i := by
    simp [h,(mem_erase.mp hi).1,mul_div_cancel₀ _ lp.ne']
  have red (f : Fin n → ℝ) (hf : f x=0) : ∑ i, f i = ∑ i ∈ s, f i := by
    simpa only [s,hf,add_zero] using (sum_erase_add _ f (mem_univ x)).symm
  have zero : ∑ i, h i=0 := by
    rw [red h hz]
    apply mul_left_cancel₀ lp.ne'
    rw [mul_zero,mul_sum]
    calc
      _ = ∑ i ∈ s, (a-z i) := sum_congr rfl eq
      _ = 0 := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,cz,za,sub_self]
  refine ⟨h,?_,zero,hz,?_,?_⟩
  · intro i
    by_cases e : i=x
    · subst i; rw [hz]; norm_num
    have d := eq i (mem_erase.mpr ⟨e,mem_univ _⟩)
    apply le_of_mul_le_mul_left _ lp
    linarith [zl i]
  · have t (i) (hi : i∈s) : h i * y i ≤ a*h i - L*h i^2 := by
      have w : h i * y i ≤ h i * z i := by
        rcases le_total (y i) L with e|e
        · simp [z,min_eq_right e]
        have ez : z i = L := min_eq_left e
        rw [ez]
        apply mul_le_mul_of_nonpos_left e
        apply nonpos_of_mul_nonpos_right _ lp
        rw [eq i hi,ez]
        linarith
      linarith only [w,congrArg (fun b => b*h i) (eq i hi)]
    rw [red (fun i => h i*y i) (by simp [hz]),V,red (fun i => h i^2) (by simp [hz])]
    rw [red h hz] at zero
    have b := sum_le_sum t
    rw [sum_sub_distrib,← mul_sum,← mul_sum,zero,mul_zero] at b
    linarith only [b]
  have v (i : Fin n) : y i^2 - y i^3/L ≤ z i^2 := by
    rcases le_total (y i) L with e|e
    · rw [show z i = y i from min_eq_right e]
      exact sub_le_self _ (div_nonneg (pow_nonneg (hy i) _) lp.le)
    have u := mul_le_mul_of_nonneg_left e (sq_nonneg (y i))
    have w : y i^2 ≤ y i^3/L := (le_div_iff₀ lp).mpr (by linarith only [u])
    exact le_trans (sub_nonpos.mpr w) (sq_nonneg _)
  have f (i) (hi : i∈s) : z i^2 = L^2*h i^2 + 2*a*z i - a^2 := by
    rw [← mul_pow,eq i hi]
    ring
  have p : ∑ i ∈ s, z i ≤ ∑ i, y i := by
    refine le_trans (sum_le_sum fun i _ => (min_le_right L (y i))) ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => hy i)
  have q : ((n:ℝ)-1)*a^2 ≤ (∑ i, y i)^2 / ((n:ℝ)-1) := by
    apply (le_div_iff₀ np).mpr
    rw [show ((n:ℝ)-1)*a^2*((n:ℝ)-1) = (((n:ℝ)-1)*a)^2 by ring,za]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => zn i) p _
  have d := sum_congr rfl f
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,cz,← za] at d
  rw [V,red (fun i => h i^2) (by simp [hz])]
  have e := sum_le_sum (s:=s) fun i _ => v i
  rw [sum_sub_distrib,← sum_div] at e
  change (∑ i ∈ s, y i^2) - (∑ i ∈ s, y i^3)/L - _ ≤ _
  linarith only [e,d,q]
end
end QAdjust

theorem qubit_compression_loss_second_column_cubic_bound {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace = 0) (hn : 2≤n)
    (e : Fin n → Fin n → ℝ) (he : ∀ i k, e i k = ∑ j, Complex.normSq (A j i k))
    (w : Fin n → ℝ) (ew : ∀ i, w i = ∑ k, e i k) (hw : ∀ i, w i≤3)
    (b : ∀ h : Fin n → ℝ, ∑ j, Complex.normSq (∑ i, (h i:ℂ) * A j i i) ≤ ∑ i, h i^2)
    (x : Fin n) (y : Fin n → ℝ) (ey : ∀ i, y i = (2*(n:ℝ)-3)*e i x)
    (L : ℝ) (hl : 4≤L) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q=1 ∧
      L * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q -
        ((∑ i, w i)+(4*(n:ℝ)-6)*w x+((n:ℝ)^2-4*(n:ℝ)+5)*e x x)) ≤
        2*(∑ i, (w i-1)^2) + 2*(n:ℝ)^2 * e x x -
        (1-4/L) * ((∑ i ∈ Finset.univ.erase x, y i^2) -
          (∑ i ∈ Finset.univ.erase x, y i^3)/L - (∑ i, y i)^2/((n:ℝ)-1)) := by
  have lp : 0<L := by linarith
  have yn : ∀ i, 0 ≤ y i := by
    have u : (2:ℝ)≤n := by exact_mod_cast hn
    intro i
    rw [ey,he]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  obtain ⟨h,hh,s,hx,g,k⟩ := QAdjust.clip x hn L hl y yn
  have j : (2*(n:ℝ)-3) * (∑ i, h i * e i x) ≤ -L * ∑ i, h i^2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) g
    rw [ey]; ring
  obtain ⟨Q,u,z⟩ := qubit_compression_loss_second_column_deformation A ha ht hn e he w ew hw x h hh s hx (b h) L lp j
  refine ⟨Q,u,z.trans (sub_le_sub_left ?_ _)⟩
  have t : 0 ≤ 1-4/L := sub_nonneg.mpr ((div_le_one lp).mpr hl)
  refine (mul_le_mul_of_nonneg_left k t).trans (le_of_eq ?_)
  unfold QAdjust.V
  field_simp
