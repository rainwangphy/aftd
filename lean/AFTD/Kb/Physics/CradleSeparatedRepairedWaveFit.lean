import AFTD.Prelude
import AFTD.Kb.Physics.CradleCyclicCardinalDecay
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_separated_repaired_wave_fit

Topic: classical_mechanics   Node: ea8714443bde

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use sine separation to prove interpolation on exact time labels, and split the exponential perturbation of the regular Fourier matrix into two factors with half the displacement. The inverse-distance estimate gives a bound on the column-weighted energy. Apply the sample maximum lemma and bound the sparse repairs by the uniform fourth-root estimate.

Suppose M≥4, e,D≥1, |a|≤1. Write J=[−M,M] in the integers, K=2M+1, E(x)=exp(2πix), S(x)=sin(πx/K) and cⱼ the cardinal products of CradleCard at a with nodes b. Assume |bⱼ−j|≤1 and |bⱼ|≤M+1/2, all pairwise differences have nonzero S, and (1+|j|)|cⱼ|≤e. Then (1+|j|)³(cⱼ−[j=0])⁴≤(10000e)⁴. For L≥K² samples, take d in [−1/2,1/2) with interval count discrepancy ≤D√L and v of magnitude ≤3/2 differing from d at ≤D√L sites. The sum of squared errors of approximating E(av) by the sum of cⱼ E(bⱼv) is ≤10¹⁶ D e² L/√K.
-/

open Finset Real Polynomial
open CradleCard hiding card I
open CradleFit
set_option maxHeartbeats 3800000
set_option maxRecDepth 3800
namespace CradleFar
noncomputable section
variable {M : ℕ} {e a : ℝ} {b t : ℤ → ℝ} {m j k : ℤ}

def Separated (M : ℕ) (b : ℤ → ℝ) :=
  ∀ i ∈ J M, ∀ j ∈ (J M).erase i, S M (b i-b j) ≠ 0

lemma inj (h : Separated M b) : Set.InjOn (fun i => z M (b i)) (J M : Set ℤ) := by
  intro i hi l hl w
  by_contra ne
  have u : l ∈ (J M).erase i := mem_erase.mpr ⟨Ne.symm ne,hl⟩
  have p := h i hi l u
  have q := atom M (b i) (b l)
  change z M (b i)=z M (b l) at w
  rw [w,sub_self] at q
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr p)) (CradleFit.ep _)) q.symm

lemma single (h : Separated M b) (a : ℝ) (hm : m ∈ J M) (hj : j ∈ (J M).erase m) :
    (z M (b m)-z M (b j))⁻¹*(z M a-z M (b j)) =
      ↑(S M (a-b j)/S M (b m-b j))*E ((a-b m)/(2*K M)) := by
  have ne : (S M (b m-b j):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (h m hm j hj)
  have e1 := CradleFit.ep ((b m+b j)/(2*K M))
  rw [atom,atom,Complex.ofReal_div,
    show (a-b m)/(2*K M)=(a+b j)/(2*K M)-(b m+b j)/(2*K M) by ring,esub]
  field_simp [Complex.I_ne_zero]

lemma basis (h : Separated M b) (a : ℝ) (hm : m ∈ J M) :
    (Lagrange.basis (J M) (fun j => z M (b j)) m).eval (z M a) =
    ↑(CradleCard.card M a b m)*E ((a-b m)*M/K M) := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
  have q := prod_congr (rfl : (J M).erase m=(J M).erase m) (fun j hj => single h a hm hj)
  rw [q,prod_mul_distrib,prod_const,card_erase_of_mem hm,cardJ,epow]
  rw [CradleCard.card,Complex.ofReal_prod]
  congr 2
  rw [Nat.add_sub_cancel]
  push_cast
  ring

lemma interp (h : Separated M b) (a : ℝ) (hk : k ∈ J M) :
    ∑ j ∈ J M, (CradleCard.card M a b j:ℂ)*E (b j*((k:ℝ)/K M)) = E (a*((k:ℝ)/K M)) := by
  let d := (k+(M:ℤ)).toNat
  have q := mem_Icc.mp hk
  have dk : d ≤ 2*M := by unfold d;omega
  have de : (d:ℝ)=(k:ℝ)+(M:ℝ) := by
    have x : (d:ℤ)=k+M := by unfold d;omega
    exact_mod_cast x
  let f : ℂ[X] := X^d
  have dg : f.degree < (J M).card := by
    rw [cardJ]
    exact degree_le_natDegree.trans_lt (by simp only [f,natDegree_X_pow];exact_mod_cast Nat.lt_succ_of_le dk)
  let zc := fun j => z M (b j)
  have rep : (∑ j ∈ J M, f.eval (zc j)*(Lagrange.basis (J M) zc j).eval (z M a)) =
      f.eval (z M a) := by
    have w := congrArg (Polynomial.eval (z M a)) (Lagrange.eq_interpolate (inj h) dg).symm
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] using w
  have y (x : ℝ) : f.eval (z M x)=E (x/K M*((k:ℝ)+M)) := by simp [f,z,epow,de]
  apply mul_right_cancel₀ (CradleFit.ep (a*M/K M))
  rw [←eadd,show a*((k:ℝ)/K M)+a*M/K M=a/K M*((k:ℝ)+M) by ring,
    ←y,←rep,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  unfold zc
  rw [basis h a hj,y,mul_assoc,←eadd,mul_left_comm (E _),←eadd]
  congr 2
  ring

lemma old_bound (h : ∀ j ∈ J M, |b j-(j:ℝ)| ≤ 1) : bounded M (old M b) (164*(164*K M)) := by
  let α (k : ℤ) : ℂ := ↑(π*((k:ℝ)/K M))*Complex.I
  let β (j : ℤ) : ℂ := ↑(b j-(j:ℝ))
  have p := kp M
  have ha (k : ℤ) (hk : k ∈ J M) : ‖α k‖≤2 := by
    unfold α
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
      abs_of_pos pi_pos,abs_of_pos p,←mul_div_assoc,div_le_iff₀ p,K]
    nlinarith [modest hk,Real.pi_lt_four,abs_nonneg (k:ℝ)]
  have hb (j : ℤ) (hj : j ∈ J M) : ‖β j‖≤1 := by
    unfold β
    rw [Complex.norm_real,Real.norm_eq_abs];exact h _ hj
  have eq : old M b = fun k j => mat M k j*Complex.exp (α k*β j)*Complex.exp (α k*β j) := by
    funext k j
    unfold old mat E α β
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eq]
  exact full (full (parseval M) p.le ha hb) (by positivity) ha hb

lemma move (sb : ∀ j ∈ J M, |b j-(j:ℝ)| ≤ 1) (rng : ∀ j ∈ J M, |b j| ≤ (M:ℝ)+1/2) (ht : ∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) (c : ℤ → ℂ) :
    (∑ k ∈ J M, ‖∑ j ∈ J M, c j*(E (b j*t k)-old M b k j)‖^2) ≤
      81*(164*(164*K M)*∑ j ∈ J M, ‖c j*col M b j‖^2) := by
  let α (k : ℤ) : ℂ := ↑(π*(K M*t k-(k:ℝ)))*Complex.I
  have p := kp M
  have ha (k : ℤ) (hk : k ∈ J M) : ‖α k‖≤2 := by
    unfold α
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pi_pos]
    nlinarith [ht k hk,Real.pi_lt_four,Real.pi_pos]
  have hb (j : ℤ) (hj : j ∈ J M) : ‖col M b j‖≤1 := by
    unfold col
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos p,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ p,K]
    linarith only [rng j hj]
  have eq (k j : ℤ) : c j*(E (b j*t k)-old M b k j) =
      c j*old M b k j*(Complex.exp (α k*col M b j)-1) := by
    have u : E (b j*t k)=old M b k j*Complex.exp (α k*col M b j) := by
      unfold old E α col
      rw [←Complex.exp_add]
      congr 1
      have pn := Complex.ofReal_ne_zero.mpr p.ne'
      push_cast
      field_simp
      ring
    rw [u]
    ring
  simp_rw [eq]
  exact perturb (old_bound sb) (by positivity) ha hb c

lemma budget (sb : ∀ j ∈ J M, |b j-(j:ℝ)| ≤ 1)
    (dec : ∀ j ∈ J M, (1+|(j:ℝ)|) * |CradleCard.card M a b j| ≤ e) :
    K M*(∑ j ∈ J M, ‖(CradleCard.card M a b j:ℂ)*col M b j‖^2) ≤
      4*e^2 := by
  have p := kp M
  let r := 4*e^2
  have row (j : ℤ) (hj : j ∈ J M) :
      K M*‖(CradleCard.card M a b j:ℂ)*col M b j‖^2 ≤ r/K M := by
    rw [norm_mul,col,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs]
    have bs : |b j| ≤ 1+|(j:ℝ)| := by linarith only [abs_sub_abs_le_abs_sub (b j) j,sb j hj]
    have z : |CradleCard.card M a b j*b j| ≤ e := by
      rw [abs_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_right bs (abs_nonneg _)).trans (dec j hj)
    have k := pow_le_pow_left₀ (abs_nonneg _) z 2
    rw [sq_abs,mul_pow] at k
    unfold r
    field_simp
    linarith only [k]
  rw [mul_sum]
  apply le_trans (sum_le_sum row)
  rw [sum_const,cardJ,nsmul_eq_mul]
  push_cast
  change K M*(r/K M)≤r
  rw [mul_div_cancel₀ _ p.ne']

lemma uniform (_pm : 1 ≤ M) (_pe : 1 ≤ e) (sa : |a| ≤ e)
    (sb : ∀ j ∈ J M, |b j-(j:ℝ)| ≤ 1)
    (rng : ∀ j ∈ J M, |b j| ≤ (M:ℝ)+1/2) (h : Separated M b)
    (dec : ∀ j ∈ J M, (1+|(j:ℝ)|) * |CradleCard.card M a b j| ≤ e)
    (t : ℤ → ℝ) (ht : ∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) :
    (∑ k ∈ J M, ‖E (a*t k) - ∑ j ∈ J M, (CradleCard.card M a b j:ℂ)*E (b j*t k)‖^2) ≤
      10^10*e^2*Real.sqrt (K M) := by
  let c := fun j => (CradleCard.card M a b j:ℂ)
  have row (k : ℤ) (hk : k ∈ J M) :
      ‖E (a*t k)-(∑ j ∈ J M, c j*E (b j*t k))‖^2 ≤
      2*‖E (a*t k)-E (a*((k:ℝ)/CradleCard.K M))‖^2+
      2*‖∑ j ∈ J M, c j*(E (b j*t k)-old M b k j)‖^2 := by
    let d := E (a*((k:ℝ)/CradleCard.K M))
    let v := ∑ j ∈ J M, c j*E (b j*t k)
    have r := twice (u:=E (a*t k)-d) (v:=-(v-d))
    rw [norm_neg,show E (a*t k)-d + -(v-d)= E (a*t k)-v by ring] at r
    have y : (∑ j ∈ J M, c j*(E (b j*t k)-old M b k j)) = v-d := by
      simp only [mul_sub,Finset.sum_sub_distrib]
      exact congrArg (fun z => v-z) (interp h a hk)
    rw [y]
    exact r
  have s := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at s
  apply le_trans s
  have q := move sb rng ht c
  have u := budget sb dec
  change CradleCard.K M*(∑ j ∈ J M, ‖c j*col M b j‖^2) ≤ _ at u
  have g : 1 ≤ K M := by unfold K;linarith
  linarith only [carrier sa ht,q,u,
    mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr g) (sq_nonneg e),sq_nonneg e]

end
end CradleFar

theorem cradle_separated_repaired_wave_fit {M : ℕ} {e a D : ℝ}
    (pM : 4 ≤ M) (pe : 1 ≤ e) (pd : 1 ≤ D) (sa : |a| ≤ 1) (b : ℤ → ℝ)
    (sb : ∀ j ∈ CradleCard.I M, |b j-(j:ℝ)| ≤ 1)
    (rng : ∀ j ∈ CradleCard.I M, |b j| ≤ (M:ℝ)+1/2)
    (sep : ∀ i ∈ CradleCard.I M, ∀ j ∈ (CradleCard.I M).erase i, CradleCard.S M (b i-b j) ≠ 0)
    (dec : ∀ j ∈ CradleCard.I M, (1+|(j:ℝ)|) * |CradleCard.card M a b j| ≤ e) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let E := fun x : ℝ => Complex.exp (↑(2*Real.pi*x)*Complex.I)
    let c := CradleCard.card M a b
    (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) ∧
      ∀ (S : Finset ℕ) (d v : ℕ → ℝ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ D*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ D*Real.sqrt L) →
        ∑ k ∈ S, ‖E (a*v k) - ∑ j ∈ J, (c j:ℂ)*E (b j*v k)‖^2 ≤
          10^16*D*e^2*L/Real.sqrt K := by
  intro K J E c
  have hc (m) (hm : m ∈ J) : (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4 := by
    have s : (1+|(m:ℝ)|) * |c m| ≤ e := dec _ hm
    by_cases z : m=0
    · subst m
      rw [if_pos rfl,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]
      rw [Int.cast_zero,abs_zero,add_zero,one_mul] at s
      rw [←Even.pow_abs (by decide : Even 4)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub (c 0) 1,abs_one (α:=ℝ)]) 4
    rw [if_neg z,sub_zero]
    have w := pow_le_pow_left₀ (by positivity) (s.trans (show e ≤ 10000*e by linarith)) 4
    rw [mul_pow,Even.pow_abs (by decide : Even 4)] at w
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith [abs_nonneg (m:ℝ)] : 1 ≤ 1+|(m:ℝ)|) (by omega : 3≤4)) (by positivity)) w
  refine ⟨hc,?_⟩
  have fit := CradleFar.uniform (M:=M) (by omega) pe (sa.trans pe) sb rng sep dec
  have posE : 0 ≤ e := by linarith
  have posD : 0 ≤ D := by linarith
  intro S d v L hl hd hv he hcnt
  have pk : 0 < K := by unfold K; positivity
  have pl : 0 < L := lt_of_lt_of_le (by positivity) hl
  have le : Real.sqrt L ≤ L/K := by
    rw [le_div_iff₀ pk]
    exact (mul_le_mul_of_nonneg_left ((Real.le_sqrt pk.le pl.le).mpr hl)
      (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt pl.le).le
  let p := CradleSample.energy M a b c
  have hp (t : ℝ) : 0 ≤ p t := sq_nonneg _
  have cnt (x y : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1/2) (eq : y-x = 1/K) :
      ((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) ≤ 2*D*(L/K) := by
    have h := (abs_le.mp (hcnt x y hx hy hy')).2
    rw [eq,one_div,inv_mul_eq_div] at h
    linarith only [h,mul_le_mul_of_nonneg_left le posD,mul_le_mul_of_nonneg_right pd (by positivity : 0≤L/K)]
  have hsum : ∑ k ∈ S, p (d k) ≤ 2*D*(L/K)*(10^10*e^2*Real.sqrt K) :=
    CradleSample.sample (M:=M) S d hd _ (by positivity) cnt p hp _ fit
  let A := 10^12*e^2*Real.sqrt K
  have hstep (k : ℕ) (hk : k ∈ S) :
      p (v k) ≤ p (d k) + (if v k ≠ d k then (1:ℝ) else 0)*A := by
    by_cases h : v k = d k
    · simp [h]
    rw [if_pos h,one_mul]
    exact (CradleSample.pointwise (M:=M) posE (sa.trans pe) (fun j hj => (sb j hj).trans pe) hc (hv k hk)).trans
      (le_add_of_nonneg_left (hp _))
  apply le_trans (sum_le_sum hstep)
  rw [sum_add_distrib,← sum_mul,sum_boole]
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_trans (add_le_add hsum (mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left le posD)) hA))
  unfold A
  rw [le_div_iff₀ (by positivity)]
  field_simp
  have h := Real.sq_sqrt pk.le
  linarith only [h,pk]
