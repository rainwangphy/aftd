import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainNegativePrefixKernel
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_negative_kernel_recursion

Topic: classical_mechanics   Node: 7a05e4135e33

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Choose the prefix kernels simultaneously. The polynomial identity evaluated at −t² gives the ratio of successive displacements there. Substitute the flux and prefix recurrences to propagate the kernel at any nonnegative point and bound its value directly.

With spectral data on nonnegative injective nodes x starting at zero, component upper bound H>0, row polynomials pᵢ of degree at most i and t>0, there are polynomials Dᵢ and 0≤cᵢ≤tH with D₀=0 and pᵢ(−t²)>0. For i>0 the lower degree Dᵢ reproduces lower degree evaluation at −t² divided by pᵢ(−t²). Each of its squared norms with spectral weights times x or t² is at most kᵢ₋₁. For r≥0, Dᵢ₊₁(r)=(1−cᵢ₊₁/kᵢ)(Dᵢ(r)+mᵢpᵢ(r)) with nonnegative prefactor. For y≥0, |pᵢ₊₁(y²)|≤128 and |yFᵢ(y²)|≤128H imply (t+y)|Dᵢ₊₁(y²)|≤512H.
-/

open Finset Polynomial CradleScale CradleOff
set_option maxHeartbeats 2000000
namespace CradleBridge
open CradleCuts hiding P
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ} {p : Fin (n+1) → ℝ[X]} {t H : ℝ}

noncomputable def past (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin (n+1)) (s : ℝ) :=
  ∑ j ∈ univ.filter (fun j => j < i), m j*(p j).eval s

lemma next (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (s : ℝ) :
    past m p i.succ s=total m p i s := by
  have e : univ.filter (fun j => j < i.succ)=pre i.castSucc := by
    ext l
    simp only [mem_filter,mem_univ,true_and,CradleScale.mem]
    exact Nat.lt_succ_iff
  rw [past,e];rfl

lemma include_site (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (s : ℝ) :
    total m p i s=past m p i.castSucc s+m i.castSucc*(p i.castSucc).eval s := by
  have e : pre i.castSucc=insert i.castSucc (univ.filter (fun j => j < i.castSucc)) := by
    ext l
    simp only [CradleScale.mem,mem_insert,mem_filter,mem_univ,true_and]
    exact (le_iff_eq_or_lt : l ≤ i.castSucc ↔ _)
  rw [CradleOff.total,e,sum_insert (by simp),add_comm,past]

lemma transfer {X t k m a b s P Q F U D R : ℝ} (pt : 0 < t) (px : 0 ≤ X)
    (pk : 0 < k) (s1 : s=1-b/k) (s2 : b=s*(a+t^2*m))
    (dp : (X+t^2)*D=X*U+a*P)
    (dq : (X+t^2)*R=X*F+b*Q) (fl : X*F=k*(P-Q)) (fs : F=U+m*P) :
    R=s*(D+m*P) := by
  have w : k*(1-s)=b := by rw [s1];field_simp;ring
  apply mul_left_cancel₀ (show X+t^2 ≠ 0 by positivity)
  have e : X*F*(1-s)=b*(P-Q) := by rw [fl,show k*(P-Q)*(1-s)=k*(1-s)*(P-Q) by ring,w]
  linear_combination dq - s*dp + e + P*s2 + s*X*fs

lemma size {H t y F c p D : ℝ} (ph : 0 < H) (pt : 0 < t) (py : 0 ≤ y)
    (pc : 0 ≤ c) (cc : c ≤ t*H) (pe : |p| ≤ 128) (fe : |y*F| ≤ 128*H)
    (eq : (y^2+t^2)*D=y^2*F+c*p) :
    (t+y)*|D| ≤ 512*H := by
  have u : (y^2+t^2)*|D| ≤ 128*H*(t+y) := by
    rw [←abs_of_nonneg (show 0 ≤ y^2+t^2 by positivity),←abs_mul,eq]
    refine (abs_add_le _ _).trans ?_
    rw [show y^2*F=y*(y*F) by ring,abs_mul y,abs_mul c,abs_of_nonneg py,abs_of_nonneg pc]
    linarith only [mul_le_mul_of_nonneg_left fe py,mul_le_mul cc pe (abs_nonneg _) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < y^2+t^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ t+y by positivity),
    mul_nonneg ph.le (sq_nonneg (t-y)),mul_nonneg ph.le (sq_nonneg t),
    mul_nonneg ph.le (sq_nonneg y)]

end CradleBridge

theorem spring_chain_negative_kernel_recursion {n : ℕ} {x m : Fin (n+1) → ℝ}
    {k : Fin n → ℝ} {p : Fin (n+1) → Polynomial ℝ} {t H : ℝ}
    (V : CradleCuts.Spectral x m k) (hx : Function.Injective x)
    (px : ∀ j, 0 ≤ x j) (x0 : x 0=0)
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (pt : 0 < t) (ph : 0 < H) (mh : ∀ i, m i ≤ H) (kh : ∀ i, k i ≤ H) :
    ∃ (D : Fin (n+1) → Polynomial ℝ) (c : Fin (n+1) → ℝ), D 0=0 ∧
      (∀ i, 0 < (p i).eval (-(t^2)) ∧ 0 ≤ c i ∧ c i ≤ t*H) ∧
      (∀ i : Fin n, (D i.succ).natDegree < i.succ.val ∧
        (∀ f : Polynomial ℝ, f.natDegree < i.succ.val →
          CradleScale.proj x V.p f (D i.succ) = f.eval (-(t^2))/(p i.succ).eval (-(t^2))) ∧
        t^2*CradleScale.E V.p (CradleScale.ev x (D i.succ)) ≤ k i ∧
        (∑ j, V.p j*x j*((D i.succ).eval (x j))^2) ≤ k i) ∧
      (∀ i : Fin n, 0 ≤ 1-c i.succ/k i ∧ ∀ r, 0 ≤ r →
        (D i.succ).eval r = (1-c i.succ/k i)*
          ((D i.castSucc).eval r+m i.castSucc*(p i.castSucc).eval r)) ∧
      (∀ i : Fin n, ∀ y : ℝ, 0 ≤ y → |(p i.succ).eval (y^2)| ≤ 128 →
        |y*CradleOff.total m p i (y^2)| ≤ 128*H →
        (t+y)*|(D i.succ).eval (y^2)| ≤ 512*H) := by
  have row := spring_chain_negative_prefix_kernel V hx px x0 dp vp pt ph mh kh
  choose d b h using fun i => (row i).2
  let D : Fin (n+1) → ℝ[X] := Fin.cases 0 d
  let c : Fin (n+1) → ℝ := Fin.cases 0 b
  have eqD (i : Fin n) : D i.succ=d i := by simp [D]
  have eqc (i : Fin n) : c i.succ=b i := by simp [c]
  have init := CradleOff.exact_row V hx dp vp
  have pos (i) : 0 < (p i).eval (-(t^2)) ∧ 0 ≤ c i ∧ c i ≤ t*H := by
    cases i using Fin.cases with
    | zero => simp [c,init.1,(mul_pos pt ph).le]
    | succ i => rw [eqc];exact ⟨(row i).1,(h i).2.1,(h i).2.2.1⟩
  have eq (i) (r : ℝ) : (r+t^2)*(D i).eval r =
      r*CradleBridge.past m p i r+c i*(p i).eval r := by
    cases i using Fin.cases with
    | zero => simp [c,D,CradleBridge.past]
    | succ i => rw [eqc,eqD,CradleBridge.next];exact (h i).2.2.2.1 _
  refine ⟨D,c,by simp [D],pos,?_,?_,?_⟩
  · intro i
    rw [eqD]
    obtain ⟨deg,pb,_,_,rep,total⟩ := h i
    have z : 0 ≤ ∑ j, V.p j*x j*((d i).eval (x j))^2 :=
      sum_nonneg fun j _ => mul_nonneg (mul_nonneg (V.pp j).le (px j)) (sq_nonneg _)
    have e := mul_nonneg (sq_nonneg t) (ep (fun j => (V.pp j).le) (ev x (d i)))
    exact ⟨deg,rep,by linarith only [pb,total,z],by linarith only [pb,total,e]⟩
  · intro i
    let z := -(t^2)
    let s := 1-c i.succ/k i
    have q := (pos i.succ).1
    have r := eq i.succ z
    rw [CradleBridge.next] at r
    have sc : s*(p i.succ).eval z=(p i.castSucc).eval z := by
      apply mul_left_cancel₀ (V.hk i).ne'
      have es : k i*s=k i-c i.succ := by
        unfold s;rw [mul_sub,mul_one,mul_div_cancel₀ _ (V.hk i).ne']
      rw [←mul_assoc,es]
      unfold z at r ⊢
      linarith only [r,init.2 i (-(t^2))]
    have s2 : c i.succ=s*(c i.castSucc+t^2*m i.castSucc) := by
      apply mul_right_cancel₀ q.ne'
      change c i.succ*(p i.succ).eval z=s*(c i.castSucc+t^2*m i.castSucc)*(p i.succ).eval z
      rw [mul_right_comm s,sc]
      rw [CradleBridge.include_site] at r
      unfold z at r ⊢
      linarith only [r,eq i.castSucc (-(t^2))]
    refine ⟨?_,fun r pr => ?_⟩
    · apply nonneg_of_mul_nonneg_left _ q
      rw [show 1-c i.succ/k i=s from rfl,sc]
      exact (pos _).1.le
    have l := eq i.succ r
    rw [CradleBridge.next] at l
    exact CradleBridge.transfer pt pr (V.hk i) rfl s2 (eq i.castSucc r) l
      (init.2 i r) (CradleBridge.include_site m p i r)
  intro i y py a b
  have l := eq i.succ (y^2)
  rw [CradleBridge.next] at l
  exact CradleBridge.size ph pt py (pos _).2.1 (pos _).2.2 a b l
