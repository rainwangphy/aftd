import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_reflected_wave_fit

Topic: classical_mechanics   Node: e8d26cfec2ad

Provenance: helper lemma. OP-3551. AFTD trial for low-mode rounding in arXiv:2008.01685. Trigonometric interpolation at perturbed points is studied in arXiv:1612.04018 and arXiv:2202.04722. This mean square test is for aligned reflected waves.

Take an integer M≥1, K=2M+1, J={−M,…,M}, 0≤e≤10⁻⁸ and real a,bⱼ satisfying |a|≤e and |bⱼ−j|≤e for j in J. Put E(x)=exp(2πix). There are real coefficients cₘ with (1+|m|)³(cₘ−[m=0])⁴≤(10000e)⁴ for m in J. For every set of real samples tₖ with |Ktₖ−k|≤1/2 for k in J, the sum over k in J of |E(atₖ)−∑_{j∈J}cⱼE(bⱼtₖ)|² is at most 10¹⁶e²√K.
-/

namespace CradleFit
open Finset Real Polynomial Filter
open scoped ComplexConjugate Topology
open CradleCard hiding card I
noncomputable section
set_option maxHeartbeats 2400000
variable {M : ℕ} {e a : ℝ} {b t : ℤ → ℝ} {m j k : ℤ}

abbrev J := CradleCard.I
def E (x : ℝ) := Complex.exp (↑(2*Real.pi*x)*Complex.I)
def z (M : ℕ) (x : ℝ) := E (x/K M)

lemma eadd (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma eneg (x : ℝ) : E (-x)=(E x)⁻¹ := by simp [E,Complex.exp_neg]
lemma ez : E 0=1 := by simp [E]
lemma en (x : ℝ) : ‖E x‖=1 := Complex.norm_exp_ofReal_mul_I _
lemma ep (x : ℝ) : E x ≠ 0 := Complex.exp_ne_zero _
lemma esub (x y : ℝ) : E (x-y)=E x/E y := by rw [sub_eq_add_neg,eadd,eneg,div_eq_mul_inv]
lemma epow (x : ℝ) (n : ℕ) : E x^n=E (x*(n:ℝ)) := by
  unfold E
  rw [←Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma atom (M : ℕ) (x y : ℝ) :
    z M x-z M y = (2*Complex.I)*↑(S M (x-y))*E ((x+y)/(2*K M)) := by
  have y1 : E ((x-y)/(2*K M))-E (-((x-y)/(2*K M))) =
      2*Complex.I*↑(S M (x-y)) := by
    have u : 2*π*((x-y)/(2*K M))=π*(x-y)/K M := by ring
    unfold E S
    rw [mul_neg,u,Complex.ofReal_neg,Complex.ofReal_sin,Complex.sin]
    rw [show ∀ p q : ℂ, 2*Complex.I*((p-q)*Complex.I/2)=(q-p)*(-(Complex.I^2))
      from fun _ _ => by ring,Complex.I_sq]
    ring
  rw [←y1,sub_mul,←eadd,←eadd,z,z]
  congr 2 <;> ring

lemma cardJ (M : ℕ) : (J M).card=2*M+1 := by
  rw [J,CradleCard.I,Int.card_Icc]
  omega

lemma inj (h : Info M e b) : Set.InjOn (fun i => z M (b i)) (J M : Set ℤ) := by
  intro i hi l hl w
  by_contra ne
  have u : l ∈ (J M).erase i := mem_erase.mpr ⟨Ne.symm ne,hl⟩
  have p := nz (low hi u) (ss h hi (h.sb _ hi) u).1
  have q := atom M (b i) (b l)
  change z M (b i)=z M (b l) at w
  rw [w,sub_self] at q
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr p)) (ep _)) q.symm

lemma single (h : Info M e b) (a : ℝ) (hm : m ∈ J M) (hj : j ∈ (J M).erase m) :
    (z M (b m)-z M (b j))⁻¹*(z M a-z M (b j)) =
      ↑(S M (a-b j)/S M (b m-b j))*E ((a-b m)/(2*K M)) := by
  have ne : (S M (b m-b j):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (nz (low hm hj) (ss h hm (h.sb _ hm) hj).1)
  have e1 := ep ((b m+b j)/(2*K M))
  rw [atom,atom,Complex.ofReal_div,
    show (a-b m)/(2*K M)=(a+b j)/(2*K M)-(b m+b j)/(2*K M) by ring,esub]
  field_simp [Complex.I_ne_zero]

lemma basis (h : Info M e b) (a : ℝ) (hm : m ∈ J M) :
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

lemma interp (h : Info M e b) (a : ℝ) (hk : k ∈ J M) :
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
  apply mul_right_cancel₀ (ep (a*M/K M))
  rw [←eadd,show a*((k:ℝ)/K M)+a*M/K M=a/K M*((k:ℝ)+M) by ring,
    ←y,←rep,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  unfold zc
  rw [basis h a hj,y,mul_assoc,←eadd,mul_left_comm (E _),←eadd]
  congr 2
  ring

lemma unif (M : ℕ) : Info M 0 (fun j => (j:ℝ)) := by
  exact ⟨le_rfl,by norm_num,by simp⟩

lemma fourier {i j : ℤ} (hi : i ∈ J M) (hj : j ∈ J M) (ne : i≠j) :
    (∑ k ∈ J M, E (((i:ℝ)-j)*((k:ℝ)/K M)))=0 := by
  let r := E (((i:ℝ)-j)/K M)
  have kr := kp M
  have rn : r ≠ 1 := by
    unfold r
    rw [sub_div,esub,Ne,div_eq_one_iff_eq (ep _)]
    exact (inj (unif M)).ne hi hj ne
  have unit : r^(2*M+1)=1 := by
    unfold r
    rw [epow,show ((i:ℝ)-j)/K M*↑(2*M+1)=(i:ℝ)-j by
      push_cast
      change ((i:ℝ)-j)/K M*K M=(i:ℝ)-j
      exact div_mul_cancel₀ _ kr.ne']
    unfold E
    rw [show (↑(2*π*((i:ℝ)-j)):ℂ)*Complex.I=↑(i-j)*(2*π*Complex.I) by push_cast;ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have gp : ∑ n ∈ range (2*M+1), r^n=0 := by rw [geom_sum_eq rn,unit,sub_self,zero_div]
  rw [←mul_zero (E (((i:ℝ)-j)*(-(M:ℝ)/K M))),←gp,mul_sum]
  refine sum_bij' (fun k _ => (k+(M:ℤ)).toNat) (fun n _ => (n:ℤ)-M) ?_ ?_ ?_ ?_ ?_
  · intro k hk;rw [J,CradleCard.I,mem_Icc] at hk;rw [mem_range];omega
  · intro n hn;rw [mem_range] at hn;rw [J,CradleCard.I,mem_Icc];omega
  · intro k hk;rw [J,CradleCard.I,mem_Icc] at hk;omega
  · intro n _;omega
  intro k hk
  have hk' : 0 ≤ k+(M:ℤ) := by rw [J,CradleCard.I,mem_Icc] at hk;omega
  unfold r
  have y : ((k+(M:ℤ)).toNat:ℝ)=(k:ℝ)+M := by exact_mod_cast Int.toNat_of_nonneg hk'
  rw [epow,←eadd,y]
  push_cast
  ring_nf

def bounded (M : ℕ) (F : ℤ → ℤ → ℂ) (L : ℝ) :=
  ∀ c : ℤ → ℂ, (∑ k ∈ J M, ‖∑ j ∈ J M, c j*F k j‖^2) ≤ L * ∑ j ∈ J M, ‖c j‖^2

def mat (M : ℕ) (k j : ℤ) := E ((j:ℝ)*((k:ℝ)/K M))

lemma parseval (M : ℕ) : bounded M (mat M) (K M) := by
  have iso (i : ℤ) (hi : i ∈ J M) (j : ℤ) (hj : j ∈ J M) :
      (∑ k ∈ J M, mat M k i*conj (mat M k j)) = if i=j then (↑(K M):ℂ) else 0 := by
    have eq (k : ℤ) : mat M k i*conj (mat M k j)=E (((i:ℝ)-j)*((k:ℝ)/K M)) := by
      rw [mat,mat,←Complex.inv_eq_conj (en _),sub_mul,esub,←div_eq_mul_inv]
    simp_rw [eq]
    split_ifs with h
    · simp [h,ez,cardJ,K]
    exact fourier hi hj h
  intro c
  apply le_of_eq
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj',
    map_sum,map_mul,sum_mul,mul_sum]
  have p (k i j : ℤ) : c i*mat M k i*(conj (c j)*conj (mat M k j)) =
      c i*conj (c j)*(mat M k i*conj (mat M k j)) := by ring
  simp_rw [p]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [sum_eq_single_of_mem i hi]
  · rw [iso i hi i hi,if_pos rfl]
    ring
  intro j hj h
  rw [iso j hj i hi,if_neg h,mul_zero]

variable {F : ℤ → ℤ → ℂ} {L : ℝ} {α β : ℤ → ℂ}
def factor (n : ℕ) : ℝ := 2^(n+1)/(n+1).factorial

lemma factorSum (N : ℕ) : ∑ n ∈ range N, factor n ≤ 9 := by
  have g := NormedSpace.expSeries_div_hasSum_exp (2:ℝ)
  rw [←Real.exp_eq_exp_ℝ] at g
  have h := g.summable.sum_le_tsum (range (N+1)) (fun _ _ => by positivity)
  rw [g.tsum_eq] at h
  rw [sum_range_succ'] at h
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  have t : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  unfold factor
  linarith

lemma mean {N : ℕ} (w : ℕ → ℤ → ℂ) (A : ℝ) (pa : 0≤A)
    (bd : ∀ n, ∑ k ∈ J M, ‖w n k‖^2 ≤ (factor n)^2*A) :
    (∑ k ∈ J M, ‖∑ n ∈ range N, w n k‖^2) ≤ 81*A := by
  have pos (i : ℕ) : 0 < factor i := by unfold factor;positivity
  have test (k : ℤ) :
      ‖∑ n ∈ range N, w n k‖^2 ≤ 9 * ∑ n ∈ range N, ‖w n k‖^2/factor n := by
    have x := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range N) (fun n => w n k)) 2
    refine x.trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (factorSum N)
      (show 0 ≤ ∑ n ∈ range N, ‖w n k‖^2/factor n from sum_nonneg fun n _ =>
        div_nonneg (sq_nonneg _) (pos n).le))
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun n _ => (pos n).le
    · exact fun n _ => div_nonneg (sq_nonneg _) (pos n).le
    intro i _
    rw [mul_div_cancel₀ _ (pos i).ne']
  apply le_trans (sum_le_sum fun k _ => test k)
  rw [←mul_sum,sum_comm]
  have h : (∑ n ∈ range N, ∑ k ∈ J M, ‖w n k‖^2/factor n) ≤
      ∑ n ∈ range N, factor n*A := by
    apply sum_le_sum
    intro i _
    rw [←sum_div,div_le_iff₀ (pos i)]
    linarith only [bd i]
  rw [←sum_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right (factorSum N) pa]

lemma perturb (f : bounded M F L) (pl : 0 ≤ L)
    (ha : ∀ k ∈ J M, ‖α k‖ ≤ 2) (hb : ∀ j ∈ J M, ‖β j‖ ≤ 1) (c : ℤ → ℂ) :
    (∑ k ∈ J M, ‖∑ j ∈ J M, c j*F k j*(Complex.exp (α k*β j)-1)‖^2) ≤
      81*(L*∑ j ∈ J M, ‖c j*β j‖^2) := by
  let w (n : ℕ) (k : ℤ) :=
    (α k)^(n+1)/(n+1).factorial * ∑ j ∈ J M, (c j*β j*β j^n)*F k j
  let A := L*∑ j ∈ J M, ‖c j*β j‖^2
  have pa : 0≤A := by unfold A;positivity
  have bd (n : ℕ) : ∑ k ∈ J M, ‖w n k‖^2 ≤ (factor n)^2*A := by
    calc
      _ ≤ ∑ k ∈ J M, (factor n)^2*‖∑ j ∈ J M, (c j*β j*β j^n)*F k j‖^2 := by
        refine sum_le_sum fun k hk => ?_
        unfold w
        rw [norm_mul,mul_pow,norm_div,norm_pow,Complex.norm_natCast]
        unfold factor
        gcongr
        exact ha k hk
      _ ≤ _ := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply le_trans (f (fun j => c j*β j*β j^n))
        apply mul_le_mul_of_nonneg_left _ pl
        refine sum_le_sum fun j hj => ?_
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb j hj))
  have conv (k : ℤ) :
      Tendsto (fun N => ∑ n ∈ range N, w n k) atTop
        (𝓝 (∑ j ∈ J M, c j*F k j*(Complex.exp (α k*β j)-1))) := by
    have id (N : ℕ) : ∑ n ∈ range N, w n k =
        ∑ j ∈ J M, c j*F k j*((∑ n ∈ range (N+1),
          (α k*β j)^n/(n.factorial:ℂ))-1) := by
      unfold w
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_range_succ']
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,add_sub_cancel_right,
        add_sub_cancel,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_pow,pow_succ (β j)]
      ring
    simp_rw [id]
    apply tendsto_finsetSum
    intro j _
    have t := NormedSpace.expSeries_div_hasSum_exp (α k*β j)
    rw [←Complex.exp_eq_exp_ℂ] at t
    exact ((t.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _).const_mul _
  apply le_of_tendsto (tendsto_finsetSum _ (fun k _ => (conv k).norm.pow 2))
  exact Filter.Eventually.of_forall (fun N => mean w A pa bd)

lemma twice {u v : ℂ} : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have y := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  linarith only [y,sq_nonneg (‖u‖-‖v‖)]

lemma full (f : bounded M F L) (pl : 0 ≤ L)
    (ha : ∀ k ∈ J M, ‖α k‖ ≤ 2) (hb : ∀ j ∈ J M, ‖β j‖ ≤ 1) :
    bounded M (fun k j => F k j*Complex.exp (α k*β j)) (164*L) := by
  intro c
  have h (k : ℤ) :
      ‖∑ j ∈ J M, c j*(F k j*Complex.exp (α k*β j))‖^2 ≤
      2*‖∑ j ∈ J M, c j*F k j‖^2+
      2*‖∑ j ∈ J M, c j*F k j*(Complex.exp (α k*β j)-1)‖^2 := by
    apply le_trans _ twice
    rw [←sum_add_distrib]
    exact le_of_eq (by congr 2;exact sum_congr rfl fun _ _ => by ring)
  have g := sum_le_sum (s:=J M) (fun i _ => h i)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at g
  have sm : (∑ j ∈ J M, ‖c j*β j‖^2) ≤ ∑ j ∈ J M, ‖c j‖^2 := by
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hb j hj)) 2
  linarith only [g,f c,perturb f pl ha hb c,mul_le_mul_of_nonneg_left sm pl]

lemma modest (hj : j ∈ J M) : |(j:ℝ)| ≤ M := by
  have v : |j| ≤ (M:ℤ) := abs_le.mpr (mem_Icc.mp hj)
  exact_mod_cast v

def old (M : ℕ) (b : ℤ → ℝ) (k j : ℤ) := E (b j*((k:ℝ)/K M))

lemma old_bound (h : Info M e b) : bounded M (old M b) (164*K M) := by
  let α (k : ℤ) : ℂ := ↑(π*((k:ℝ)/K M))*Complex.I
  let β (j : ℤ) : ℂ := ↑(2*(b j-(j:ℝ)))
  have p := kp M
  have ha (k : ℤ) (hk : k ∈ J M) : ‖α k‖≤2 := by
    unfold α
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
      abs_of_pos pi_pos,abs_of_pos p,←mul_div_assoc,div_le_iff₀ p,K]
    nlinarith [modest hk,Real.pi_lt_four,abs_nonneg (k:ℝ)]
  have hb (j : ℤ) (hj : j ∈ J M) : ‖β j‖≤1 := by
    unfold β
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [h.sb j hj,h.se]
  have eq : old M b = fun k j => mat M k j*Complex.exp (α k*β j) := by
    funext k j
    unfold old mat E α β
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eq]
  exact full (parseval M) p.le ha hb

def col (M : ℕ) (b : ℤ → ℝ) (j : ℤ) : ℂ := ↑(2*b j/K M)

lemma range_b (h : Info M e b) (hj : j ∈ J M) : |b j|≤|(j:ℝ)|+1/2 := by
  linarith [abs_sub_abs_le_abs_sub (b j) (j:ℝ),h.sb j hj,h.se]

lemma move (h : Info M e b) (ht : ∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) (c : ℤ → ℂ) :
    (∑ k ∈ J M, ‖∑ j ∈ J M, c j*(E (b j*t k)-old M b k j)‖^2) ≤
      81*(164*K M*∑ j ∈ J M, ‖c j*col M b j‖^2) := by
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
    linarith [range_b h hj,modest hj]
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
  exact perturb (old_bound h) (by positivity) ha hb c

lemma size (h : Info M e b) (pm : 1 ≤ M) (sa : |a|≤e) (hj : j ∈ J M) :
    (CradleCard.card M a b j)^2*(b j)^2 ≤ 10^8*e^2*Real.sqrt (K M) := by
  have p := kp M
  by_cases q : j=0
  · subst j
    have f := CradleCard.origin h sa
    have bd : |CradleCard.card M a b 0| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp f,h.se]
    have aa := pow_le_pow_left₀ (abs_nonneg _) bd 2
    rw [sq_abs] at aa
    have u := h.sb 0 (zi M)
    rw [Int.cast_zero,sub_zero] at u
    have v := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at v
    have s : 1 ≤ Real.sqrt (K M) := Real.one_le_sqrt.mpr (by unfold K;linarith)
    have z := mul_le_mul aa v (sq_nonneg _) (by norm_num)
    linarith only [z,mul_le_mul_of_nonneg_left s (sq_nonneg e),sq_nonneg e]
  have cv : (1+|(j:ℝ)|)^3*(CradleCard.card M a b j)^4 ≤ (10000*e)^4 :=
    CradleCard.tail h sa hj q
  have v := pow_le_pow_left₀ (abs_nonneg _) (show |b j| ≤ 1+|(j:ℝ)| by linarith [range_b h hj]) 4
  rw [Even.pow_abs (by decide : Even 4)] at v
  have y : 1+|(j:ℝ)| ≤ K M := by unfold K;linarith [modest hj]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (10^8*e^2),Real.sq_sqrt p.le]
  linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ (CradleCard.card M a b j)^4 by positivity),
    mul_le_mul_of_nonneg_left y (show 0 ≤ (10000*e)^4 by positivity),
    mul_le_mul_of_nonneg_left cv (show 0 ≤ 1+|(j:ℝ)| by positivity)]

lemma budget (h : Info M e b) (pm : 1 ≤ M) (sa : |a|≤e) :
    K M*(∑ j ∈ J M, ‖(CradleCard.card M a b j:ℂ)*col M b j‖^2) ≤
      4*10^8*e^2*Real.sqrt (K M) := by
  have p := kp M
  let r := 4*10^8*e^2*Real.sqrt (K M)
  have row (j : ℤ) (hj : j ∈ J M) :
      K M*‖(CradleCard.card M a b j:ℂ)*col M b j‖^2 ≤ r/K M := by
    rw [norm_mul,col,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs]
    unfold r
    field_simp
    linarith only [size h pm sa hj]
  rw [mul_sum]
  apply le_trans (sum_le_sum row)
  rw [sum_const,cardJ,nsmul_eq_mul]
  push_cast
  change K M*(r/K M)≤r
  rw [mul_div_cancel₀ _ p.ne']

lemma carrier (sa : |a|≤e) (ht : ∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) :
    (∑ k ∈ J M, ‖E (a*t k)-E (a*((k:ℝ)/K M))‖^2) ≤ 16*e^2*Real.sqrt (K M) := by
  have p := kp M
  have g : 1 ≤ K M := by unfold K;linarith
  have h (k : ℤ) (hk : k ∈ J M) : ‖E (a*t k)-E (a*((k:ℝ)/K M))‖ ≤ 4*e/K M := by
    have id : E (a*t k)-E (a*((k:ℝ)/K M)) =
        E ((a*(K M*t k))/K M)-E ((a*(k:ℝ))/K M) := by field_simp
    rw [id]
    change ‖z M (a*(K M*t k))-z M (a*(k:ℝ))‖ ≤ _
    rw [atom,norm_mul,norm_mul,en,mul_one,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat,mul_one,le_div_iff₀ p]
    have z := sine M (a*(K M*t k)-a*(k:ℝ))
    have w : |a*(K M*t k)-a*(k:ℝ)|≤e*(1/2) := by
      rw [←mul_sub,abs_mul]
      exact mul_le_mul sa (ht _ hk) (abs_nonneg _) ((abs_nonneg _).trans sa)
    linarith
  refine le_trans (sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (h k hk) 2)) ?_
  rw [sum_const,cardJ,nsmul_eq_mul]
  push_cast
  change K M*(4*e/K M)^2 ≤ _
  have y : 1≤K M*Real.sqrt (K M) := one_le_mul_of_one_le_of_one_le g (Real.one_le_sqrt.mpr g)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left y (sq_nonneg e)]

end
end CradleFit

open CradleFit

theorem cradle_reflected_wave_fit {M : ℕ} {e a : ℝ}
    (pM : 1 ≤ M) (pe : 0 ≤ e) (se : e ≤ 1/10^8) (sa : |a| ≤ e)
    (b : ℤ → ℝ) (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let E := fun x : ℝ => Complex.exp (↑(2*Real.pi*x)*Complex.I)
    ∃ c : ℤ → ℝ,
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) ∧
      ∀ t : ℤ → ℝ, (∀ k ∈ J, |K*t k-(k:ℝ)| ≤ 1/2) →
        ∑ k ∈ J, ‖E (a*t k) - ∑ j ∈ J, (c j:ℂ)*E (b j*t k)‖^2 ≤
          10^16*e^2*Real.sqrt K := by
  dsimp only
  have h : CradleCard.Info M e b := ⟨pe,se,sb⟩
  refine ⟨CradleCard.card M a b,fun m hm => cradle_trigonometric_cardinal_decay pM pe se sa b sb m hm,?_⟩
  intro t ht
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
  have q := CradleFit.move h ht c
  have u := budget h pM sa
  change CradleCard.K M*(∑ j ∈ J M, ‖c j*col M b j‖^2) ≤ _ at u
  change _ ≤ 10^16*e^2*Real.sqrt (CradleCard.K M)
  linarith only [carrier sa ht,q,u,show 0 ≤ e^2*Real.sqrt (CradleCard.K M) by positivity]
