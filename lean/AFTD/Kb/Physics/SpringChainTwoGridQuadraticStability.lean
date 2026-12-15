import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormQuadraticDrift
import AFTD.Kb.Physics.CradleTwoGridPerturbation
import AFTD.Kb.Physics.SpringChainStiffnessFromMassComparison
import AFTD.Kb.Physics.SpringChainSignedFluxStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_two_grid_quadratic_stability

Topic: classical_mechanics   Node: 91c00694b2cf

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Suppose V,W are free chain spectral data on grids x,v with symmetric masses m,M and symmetric springs k,K. Let x be injective with displacement polynomials pᵢ of degree at most i and pᵢ(xⱼ)=V.vᵢⱼ. Let x,y,v start at zero, all remaining x,y entries belong to [1,h·2ᴸ], 0<h≤1, h/mᵢ≤V.p₀/4. For c>0 suppose c W.p₀ ∏_{j>0} vⱼ=V.p₀ ∏_{j>0} xⱼ. Suppose weights z on x match w≥0 on y through degree n, and weights t on y match c W.p on v through degree n. Let |V.p−z|≤e V.p, |w−t|≤e w with 0≤e≤1/400. Write D(f)=∑(z−V.p)f(x)+∑(t−w)f(y). For each 2i≤n put Lf=∑_{j<i}mⱼ D(f pⱼ)pⱼ and assume |mᵢD(pᵢ²)+2(Lpᵢ)(0)−2(L²pᵢ)(0)+(Lpᵢ)(0)²|≤a. Then m and M/c compare within factor b=exp(a+220(4e)²+328(L+1)(4e)³) in both directions, and k and K/c within b(1+8e).
-/

namespace CradleTest
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2200000
variable {n r L : ℕ} {m M x y z v t w : Vec n} {k K : Fin n → ℝ}
    {V : Spectral x m k} {W : Spectral y M K}
    {p : Fin (n+1) → ℝ[X]} {a b c e h : ℝ}
    {G U T : Vec r}

def lower (i : Fin (n+1)) := univ.filter (fun j => j < i)
def expansion (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin (n+1)) (J : ℝ[X] → ℝ) :=
    ∑ j ∈ lower i, C (m j*J (p j))*p j
def delta (x u z y w t : Vec n) (f : ℝ[X]) :=
    (∑ j, (z j-u j)*f.eval (x j)) + ∑ j, (t j-w j)*f.eval (y j)
def action (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin (n+1)) (D : ℝ[X] → ℝ)
    (f : ℝ[X]) := expansion m p i (fun g => D (f*g))
def test (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin (n+1)) (D : ℝ[X] → ℝ) :=
    let l := action m p i D (p i)
    let q := action m p i D l
    m i*D (p i*p i) + 2*l.eval 0 - 2*q.eval 0 + (l.eval 0)^2

structure Basis (V : Spectral x m k) (p : Fin (n+1) → ℝ[X]) : Prop where
  inj : Function.Injective x
  d : ∀ j, (p j).natDegree ≤ j.val
  eval : ∀ i j, (p i).eval (x j) = V.v i j

variable (A : Basis V p)
include A
theorem small (i : Fin (n+1)) (J : ℝ[X] → ℝ) :
    expansion m p i J = 0 ∨ (expansion m p i J).natDegree < i.val := by
  by_cases y : i.val=0
  · left
    have t : lower i=∅ := by
      ext j;simp only [lower,mem_filter,Fin.lt_def,y,Nat.not_lt_zero,and_false,notMem_empty]
    simp [expansion,t]
  right
  have sm : (expansion m p i J).natDegree ≤ i.val-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have e : j.val < i.val := (mem_filter.mp hj).2
    exact (natDegree_C_mul_le _ _).trans ((A.d _).trans (by omega))
  omega

theorem reproduces (i : Fin (n+1)) (f : ℝ[X]) (df : f=0 ∨ f.natDegree < i.val) :
    expansion m p i (fun g => proj x V.p g f) = f := by
  rcases df with z|df
  · simp [z,proj,expansion]
  have lo (u : ℝ[X]) (hu : u.natDegree < i.val) :
      u.degree < (↑(#(univ : Finset (Fin (n+1)))) : WithBot ℕ) := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (hu.trans i.isLt))
  have d := small A i (fun g => proj x V.p g f)
  have lt : (expansion m p i (fun g => proj x V.p g f)).natDegree < i.val := by
    rcases d with e|e
    · rw [e,natDegree_zero];omega
    exact e
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ A.inj.injOn (lo _ lt) (lo _ df)
  intro j _
  let u := fun l => m l*(∑ a, V.p a*V.v l a*f.eval (x a))*V.v l j
  have up : (∑ l ∈ lower i, u l) = ∑ l, u l := by
    apply sum_subset (subset_univ _)
    intro l _ nl
    have y : i ≤ l := le_of_not_gt (fun h => nl (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp only [u,zero_poly V l f (df.trans_le y),mul_zero,zero_mul]
  simp only [expansion,eval_finsetSum,eval_mul,eval_C,proj,A.eval]
  change (∑ l ∈ lower i, u l)=_
  rw [up]
  calc
    _ = ∑ a, ((∑ l, V.v l j*m l*V.v l a)*V.p a)*f.eval (x a) := by
      simp only [u,mul_sum,sum_mul]
      rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [V.complete]

theorem pairing (i : Fin (n+1)) {D : ℝ[X] → ℝ}
    (d : ∀ f : ℝ[X], (∑ j, (T j-U j)*f.eval (G j))=D f)
    (mom : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, U j*f.eval (G j))=∑ j, V.p j*f.eval (x j))
    (deg : 2*i.val ≤ n) (g f : ℝ[X]) (df : f=0 ∨ f.natDegree < i.val) :
    proj G U (action m p i D g) f=∑ j, (T j-U j)*g.eval (G j)*f.eval (G j) := by
  let l := action m p i D g
  rcases df with z|df
  · simp [z,proj]
  have dl := small A i (fun q => D (g*q))
  have b : l.natDegree ≤ i.val := by
    change l=0 ∨ l.natDegree < i.val at dl
    rcases dl with z|z
    · simp [z]
    exact z.le
  have eq : proj G U l f=proj x V.p l f := by
    simpa only [proj,eval_mul,mul_assoc] using mom (l*f) (natDegree_mul_le.trans (by omega))
  rw [eq]
  let s := expansion m p i (fun q => proj x V.p q f)
  calc
    _ = ∑ a ∈ lower i, m a*D (g*p a)*proj x V.p (p a) f := by
      simp only [l,action,expansion,proj,eval_finsetSum,eval_mul,eval_C,mul_sum,sum_mul]
      rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j, (T j-U j)*g.eval (G j)*s.eval (G j) := by
      simp only [←d,s,expansion,eval_finsetSum,eval_mul,eval_C,mul_sum,sum_mul]
      rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [show s=f from reproduces A i f (.inr df)]

omit A in
theorem lift {x u : Vec n}
    (mom : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, U j*f.eval (G j))=∑ j, u j*f.eval (x j))
    {i : ℕ} (deg : 2*i≤n) {f g : ℝ[X]} (df : f.natDegree ≤ i) (dg : g.natDegree ≤ i) :
    proj G U f g = proj x u f g := by
  simpa only [proj,eval_mul,mul_assoc] using mom (f*g) (natDegree_mul_le.trans (by omega))

omit A in
theorem norm {x u : Vec n}
    (mom : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, U j*f.eval (G j))=∑ j, u j*f.eval (x j))
    {f : ℝ[X]} (df : 2*f.natDegree ≤ n) :
    E U (ev G f) = E u (ev x f) := by
  simpa only [E,ev,proj,pow_two,mul_assoc] using CradleTest.lift mom df le_rfl le_rfl

omit A in
theorem energy (pe : 0 ≤ e) (se : e ≤ 1/100) (ne : near e U T) (pu : ∀ i, 0 ≤ U i)
    (mom : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, U j*f.eval (G j))=∑ j, V.p j*f.eval (x j))
    (new : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, T j*f.eval (G j))=∑ j, wf W c j*f.eval (y j))
    (f : ℝ[X]) (df : 2*f.natDegree ≤ n) :
    E V.p (ev x f) ≤ (1+2*e)*(c*E W.p (ev y f)) ∧
      c*E W.p (ev y f) ≤ (1+2*e)*E V.p (ev x f) := by
  have t : c*E W.p (ev y f)=E T (ev G f) := by
    rw [CradleTest.norm new df]
    simp only [E,wf,mul_sum,mul_assoc]
  rw [t,←CradleTest.norm mom df]
  have h := CradleSignal.sqbound ne (ev G f)
  simp only [sub_mul,sum_sub_distrib] at h
  change |E T (ev G f)-E U (ev G f)| ≤ _ at h
  have q := mul_nonneg pe (ep pu (ev G f))
  constructor
  · linarith only [abs_le.mp h,mul_le_mul_of_nonneg_left (abs_le.mp h).1 pe,
      mul_le_mul_of_nonneg_right se q,q]
  linarith only [abs_le.mp h,q]

def loss (a e : ℝ) (L : ℕ) := Real.exp (a+220*e^2+328*((L:ℝ)+1)*e^3)

theorem mass {D : ℝ[X] → ℝ} (pc : 0 < c) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (ne : near e U T) (pu : ∀ i, 0 ≤ U i) (x0 : x 0=0) (v0 : y 0=0)
    (d : ∀ f : ℝ[X], (∑ j, (T j-U j)*f.eval (G j))=D f)
    (mom : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, U j*f.eval (G j))=∑ j, V.p j*f.eval (x j))
    (new : ∀ f : ℝ[X], f.natDegree≤n →
      (∑ j, T j*f.eval (G j))=∑ j, wf W c j*f.eval (y j))
    (g0 : G 0=0) (fl : ∀ j, j≠0 → 1 ≤ G j)
    (ph : 0<h) (sh : h ≤ 1) (mx : ∀ j, G j ≤ h*2^L)
    (i : Fin (n+1)) (deg : 2*i.val ≤ n) (base : h/m i ≤ U 0)
    (bd : |test m p i D| ≤ a) :
    m i ≤ CradleTest.loss a e L*(M i/c) ∧ M i/c ≤ CradleTest.loss a e L*m i := by
  let l := action m p i D (p i)
  let k' := action m p i D l
  obtain ⟨q,q0,dq,oq,nq⟩ := mass_poly W v0 c i
  have ep : E U (ev G (p i)) = 1/m i := by
    rw [CradleTest.norm mom (by have := A.d i;omega)]
    simp only [E,ev,A.eval,pow_two,←mul_assoc,V.orth,if_true]
  have eq : E T (ev G q) = c/M i := by
    rw [CradleTest.norm new (by omega),nq]
  have mp := V.hm i
  have Mp := W.hm i
  have hp := A.d i
  have data : CradleDrift.Data G U T (p i) q l i.val e := by
    refine ⟨?_,pu,pe,se,ne,hp,dq,small A i _,?_,q0,?_,?_,by rw [ep];positivity,
      by rw [eq];positivity,pairing A i d mom deg (p i)⟩
    · intro j
      by_cases u : j=0
      · rw [u,g0]
      exact zero_le_one.trans (fl _ u)
    · rw [←x0,A.eval,V.dc]
    · intro f df
      rw [CradleTest.lift mom deg hp df.le]
      simp only [proj,A.eval,zero_poly V i f df]
    intro f df
    rw [CradleTest.lift new deg dq df.le,oq f df]
  have bound := cradle_log_norm_quadratic_drift (k:=k') data (small A i _)
    (pairing A i d mom deg l) g0 fl ph sh mx (fun _ => by rw [ep,mul_one_div];exact base)
  have diff : E T (ev G (p i))-E U (ev G (p i))=D (p i*p i) := by
    rw [←d]
    simp only [E,ev,pow_two,eval_mul,sub_mul,sum_sub_distrib]
  dsimp only at bound
  rw [diff,ep,eq,div_eq_mul_inv (D _) (1/m i),one_div,inv_inv] at bound
  change |m i*D (p i*p i)+2*l.eval 0-2*k'.eval 0+(l.eval 0)^2| ≤ a at bd
  have est : |Real.log (m i/(M i/c))| ≤ a+220*e^2+328*((L:ℝ)+1)*e^3 := by
    rw [show m i/(M i/c)=c/M i/(1/m i) by field_simp,one_div,abs_le]
    constructor <;> linarith only [abs_le.mp bd,abs_le.mp bound]
  unfold CradleTest.loss
  constructor
  · rw [←div_le_iff₀ (by positivity : 0<M i/c),←Real.log_le_iff_le_exp (by positivity)]
    exact (abs_le.mp est).2
  rw [←div_le_iff₀ mp,←Real.log_le_iff_le_exp (by positivity),
    ←inv_div,Real.log_inv]
  linarith only [(abs_le.mp est).1]

end
end CradleTest

open CradleScale Polynomial Finset
set_option maxHeartbeats 2500000

theorem spring_chain_two_grid_quadratic_stability {n L : ℕ}
    {m M x y z v t w : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {V : CradleCuts.Spectral x m k} {W : CradleCuts.Spectral v M K}
    {p : Fin (n+1) → Polynomial ℝ} (A : CradleTest.Basis V p)
    {a c e h : ℝ} (pc : 0 < c) (pe : 0 ≤ e) (se : e ≤ 1/400)
    (mm : ∀ i, m i.rev=m i) (MM : ∀ i, M i.rev=M i)
    (kk : ∀ i, k i.rev=k i) (KK : ∀ i, K i.rev=K i)
    (scale : c*(W.p 0*CradleWave.P v)=V.p 0*CradleWave.P x)
    (x0 : x 0=0) (y0 : y 0=0) (v0 : v 0=0)
    (fx : ∀ i, i≠0 → 1 ≤ x i) (fy : ∀ i, i≠0 → 1 ≤ y i)
    (ph : 0<h) (sh : h ≤ 1)
    (mx : ∀ i, x i ≤ h*2^L) (my : ∀ i, y i ≤ h*2^L) (base : ∀ i, h/m i ≤ V.p 0/4)
    (pw : ∀ i, 0 ≤ w i) (mom : moments n x z y w) (new : moments n y t v (wf W c))
    (u : near e V.p z) (r : near e w t)
    (bd : ∀ i : Fin (n+1), 2*i.val ≤ n →
      |CradleTest.test m p i (CradleTest.delta x V.p z y w t)| ≤ a) :
    let b := Real.exp (a+220*(4*e)^2+328*((L:ℝ)+1)*(4*e)^3)
    (∀ i, m i ≤ b*(M i/c) ∧ M i/c ≤ b*m i) ∧
    ∀ i, k i ≤ b*(1+8*e)*(K i/c) ∧ K i/c ≤ b*(1+8*e)*k i := by
  obtain ⟨G,U,T,g0,fg,mem,ub,pu,_,ne,old,mid,d⟩ :=
    cradle_two_grid_perturbation pe (by linarith) x0 y0 fx fy (fun j => (V.pp j).le) pw mom u r
  have top (j) : G j ≤ h*2^L := by
    rcases mem j with ⟨i,q⟩|⟨i,q⟩
    · rw [q];exact mx i
    rw [q];exact my i
  have fin (f : ℝ[X]) (df : f.natDegree ≤ n) := (mid f df).trans (new f df)
  have eq (f : ℝ[X]) :
      (∑ j, (T j-U j)*f.eval (G j))=CradleTest.delta x V.p z y w t f :=
    d (fun s => f.eval s)
  have ps : 0 ≤ 4*e := by positivity
  have ss : 4*e ≤ 1/100 := by linarith
  let b := CradleTest.loss a (4*e) L
  have am (j : Fin (n+1)) (deg : 2*j.val ≤ n) : m j ≤ b*(M j/c) ∧ M j/c ≤ b*m j :=
    CradleTest.mass A (W:=W) pc ps ss ne pu x0 v0 eq old fin g0 fg ph sh top j deg
      ((base j).trans ub) (bd j deg)
  have all (j) : m j ≤ b*(M j/c) ∧ M j/c ≤ b*m j := by
    by_cases l : 2*j.val≤n
    · exact am j l
    simpa only [mm,MM] using am j.rev (by rw [Fin.val_rev];omega)
  refine ⟨all,spring_chain_stiffness_from_mass_comparison V W x0 v0 mm MM kk KK
    (by exact Real.exp_pos _) (by positivity) pc scale ?_ all⟩
  intro f df
  have ene := CradleTest.energy (V:=V) (W:=W) (c:=c) ps ss ne pu old fin f df
  rw [show 2*(4*e)=8*e by ring] at ene
  exact ene
