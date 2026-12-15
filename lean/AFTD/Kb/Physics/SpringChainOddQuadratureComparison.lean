import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainReflectedDisplacement
import AFTD.Kb.Physics.SpringChainTwoGridQuadraticStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSignedFluxStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_odd_quadrature_comparison

Topic: classical_mechanics   Node: 6d58b792c541

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let V,W be free chain spectral systems on injective x and strictly increasing y respectively, with masses m,M and springs k,K, where M,K are symmetric. Suppose pₐ has degree at most a and pₐ(xⱼ)=V.vₐⱼ. Let c>0 and let z on x match the moments of c W.p on y through degree n with |z−V.p|≤e V.p and 0≤e<1. If n=2i or n+1=2i then for each odd j, |2c W.pⱼ ∑_{a<i} mₐ pₐ(yⱼ)²−1|≤e.
-/

namespace CradleHalf
open CradleScale Polynomial Finset CradleTest
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x y m M z : Vec n} {k K : Fin n → ℝ}
  {V : Spectral x m k} {W : Spectral y M K} {p q : Fin (n+1) → ℝ[X]}
  {c e : ℝ} {i : Fin (n+1)}

def size (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin (n+1)) (y : ℝ) :=
    ∑ l ∈ lower i, m l*((p l).eval y)^2

theorem gram (A : CradleTest.Basis V p) (i : Fin (n+1)) (u : ℝ) :
    ∃ f : ℝ[X], (f=0 ∨ f.natDegree < i.val) ∧
      f.eval u = size m p i u ∧ E V.p (ev x f) = size m p i u ∧
      ∀ g : ℝ[X], (g=0 ∨ g.natDegree < i.val) → proj x V.p f g=g.eval u := by
  let f := expansion m p i (fun t => t.eval u)
  have sm : f=0 ∨ f.natDegree < i.val := small A i _
  have ht : f.eval u=size m p i u := by
    simp only [f,expansion,size,eval_finsetSum,eval_mul,eval_C,pow_two,mul_assoc]
  have rep (g : ℝ[X]) (dg : g=0 ∨ g.natDegree < i.val) : proj x V.p f g=g.eval u := by
    calc
      _ = ∑ a ∈ lower i, m a*(p a).eval u*proj x V.p (p a) g := by
        simp only [f,expansion,proj,eval_finsetSum,eval_mul,eval_C,mul_sum,sum_mul]
        rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = (expansion m p i (fun t => proj x V.p t g)).eval u := by
        simp only [expansion,eval_finsetSum,eval_mul,eval_C]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [reproduces A i g dg]
  refine ⟨f,sm,ht,?_,rep⟩
  simpa only [proj,E,ev,pow_two,mul_assoc] using (rep f sm).trans ht

theorem domination (A : CradleTest.Basis V p) (B : CradleTest.Basis W q)
    (pc : 0 ≤ c) (h : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < i.val) →
      E W.p (ev y f) ≤ c*E V.p (ev x f)) (u : ℝ) :
    size m p i u ≤ c*size M q i u := by
  obtain ⟨f,df,ef,nf,_⟩ := gram A i u
  obtain ⟨g,_,_,ng,rep⟩ := gram B i u
  have mp : 0 ≤ size M q i u := ng ▸ ep (fun j => (W.pp j).le) (ev y g)
  have z := CradleDrift.inner (x:=y) (fun j => (W.pp j).le) g f
  rw [rep f df,ef,sq_abs,ng] at z
  by_cases pos : 0 < size m p i u
  · have e := h f df
    rw [nf] at e
    apply le_of_mul_le_mul_left _ pos
    linarith only [z,mul_le_mul_of_nonneg_left e mp]
  have a : size m p i u = 0 := le_antisymm (le_of_not_gt pos)
    (nf ▸ ep (fun j => (V.pp j).le) (ev x f))
  rw [a]
  exact mul_nonneg pc mp

theorem column (B : CradleTest.Basis W q) (hx : StrictMono y)
    (mm : ∀ a, M a.rev=M a) (km : ∀ a, K a.rev=K a)
    (hs : n=2*i.val ∨ n+1=2*i.val)
    (j : Fin (n+1)) (odd : (-1:ℝ)^j.val= -1) :
    2*W.p j*size M q i (y j)=1 := by
  let u := fun l => W.v l j*M l*W.v l j
  have ref (l) : W.v l.rev j = -W.v l j := by
    rw [spring_chain_reflected_displacement W hx mm km,odd,neg_one_mul]
  let v := fun l => if l < i then u l else 0
  have point (l) : u l = v l + v l.rev := by
    have t : u l.rev=u l := by unfold u;rw [ref,mm];ring
    by_cases a : l < i
    · have w : ¬ l.rev < i := by simp only [Fin.lt_def,Fin.val_rev] at a ⊢;omega
      rw [show v l=u l from if_pos a,show v l.rev=0 from if_neg w,add_zero]
    by_cases b : l.rev < i
    · rw [show v l=0 from if_neg a,show v l.rev=u l.rev from if_pos b,t,zero_add]
    have e : l.rev=l := Fin.ext (by simp only [Fin.lt_def,Fin.val_rev] at a b ⊢;omega)
    have z := ref l
    rw [e] at z
    have se : W.v l j=0 := by linarith
    simp only [v,if_neg a,if_neg b,u,se,zero_mul,add_zero]
  have rep : ∑ l, u l = 2*size M q i (y j) := by
    calc
      _ = (∑ l, v l)+(∑ l : Fin (n+1), v l.rev) := by
        rw [←sum_add_distrib];exact sum_congr rfl fun _ _ => point _
      _ = _ := by
        rw [show (∑ l : Fin (n+1), v l.rev) = ∑ l, v l from Equiv.sum_comp (Fin.revPerm (n:=n+1)) v]
        rw [←two_mul]
        congr 1
        simp only [v,size,lower,sum_filter,B.eval]
        exact sum_congr rfl fun l _ => by unfold u;split <;> ring
  rw [mul_right_comm,←rep]
  simpa only [u,if_true] using W.complete j j

end
end CradleHalf
open CradleHalf CradleScale Polynomial
set_option maxHeartbeats 2000000

theorem spring_chain_odd_quadrature_comparison {n : ℕ}
    {x y m M z : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {V : CradleCuts.Spectral x m k} {W : CradleCuts.Spectral y M K}
    {p : Fin (n+1) → Polynomial ℝ}
    {c e : ℝ} {i : Fin (n+1)}
    (A : CradleTest.Basis V p) (hy : StrictMono y)
    (mm : ∀ a, M a.rev=M a) (km : ∀ a, K a.rev=K a)
    (hs : n=2*i.val ∨ n+1=2*i.val)
    (pc : 0<c) (pe : 0≤e) (se : e < 1)
    (ne : near e V.p z) (mom : moments n x z y (wf W c))
    (j : Fin (n+1)) (odd : (-1:ℝ)^j.val= -1) :
    |2*(c*W.p j)*(∑ a ∈ CradleTest.lower i, m a*((p a).eval (y j))^2)-1| ≤ e := by
  obtain ⟨q,d,v⟩ := CradleScale.rows W
  have B : CradleTest.Basis W q := ⟨hy.injective,d,v⟩
  have pq := W.pp j
  have col := CradleHalf.column B hy mm km hs j odd
  have ze : 0 < 1-e := by linarith
  have bound (g : ℝ[X]) (dg : g=0 ∨ g.natDegree < i.val) :
      E W.p (ev y g) ≤ (1+e)/c*E V.p (ev x g) ∧
      E V.p (ev x g) ≤ c/(1-e)*E W.p (ev y g) := by
    have deg : 2*g.natDegree ≤ n := by
      rcases dg with rfl|d
      · simp
      omega
    have q0 := CradleTest.norm mom deg
    have z0 : E (wf W c) (ev y g) = c*E W.p (ev y g) := by simp [E,wf,Finset.mul_sum,mul_assoc]
    have h := CradleSignal.sqbound ne (ev x g)
    simp only [sub_mul,Finset.sum_sub_distrib] at h
    change |E z (ev x g)-E V.p (ev x g)| ≤ _ at h
    rw [q0,z0] at h
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ pc,le_div_iff₀ ze]
    constructor <;> linarith only [abs_le.mp h]
  have lo := domination B A (div_pos pc ze).le (fun f df => (bound f df).2) (y j)
  have up := domination A B (c:=(1+e)/c) (by positivity) (fun f df => (bound f df).1) (y j)
  rw [div_mul_eq_mul_div,le_div_iff₀ ze] at lo
  rw [div_mul_eq_mul_div,le_div_iff₀ pc] at up
  change |2*(c*W.p j)*size m p i (y j)-1| ≤ e
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo pq.le,col,
      congrArg (fun w => w*e) col]
  linarith only [mul_le_mul_of_nonneg_left up pq.le,col,
    congrArg (fun w => w*e) col]
