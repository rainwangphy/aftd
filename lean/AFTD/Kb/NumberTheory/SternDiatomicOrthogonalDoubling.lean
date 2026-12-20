import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedNonzero
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.Monomial

/-!
# stern_diatomic_orthogonal_doubling

Topic: elementary_number_theory   Node: d6345b727e8c

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1 and Theorem 1.1. A binary recurrence for testing the shifted and filtered determinants.

Let the ith row functional on a polynomial sum its coefficients at powers j against the diatomic values s(i+j). Say a polynomial is orthogonal at order m if it has degree m and rows zero through m−1, starting at zero. Fix n≥2 and rational polynomials P,Q orthogonal at n,n+1. Suppose they are congruent to a+bX,c+dX respectively modulo ρ=X²+X+1. Set A=a²−ab+b², B=ad−bc, D=ac−bc+bd, E=c²−cd+d². There are polynomials U,V orthogonal at orders 2n and 2n+1 such that ρU=A Q(X²)+(B−D+B X)P(X²) and ρV=(D+B X)Q(X²)−E P(X²).
-/

namespace DiatomicJet
open Polynomial DiatomicBlocks LUMoment
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
abbrev Poly := Polynomial ℚ
def rho : Poly := X^2+X+1

def sum (f : ℕ → ℚ) : Poly →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j => f j • LinearMap.id

def row (i : ℕ) := sum (fun j => s (i+j))
def col (e i : ℕ) := sum (fun j => if j%2=e then s (i+j/2) else 0)
def orth (n : ℕ) (p : Poly) := p.natDegree=n ∧ ∀ i<n, row i p=0

lemma term (f : ℕ → ℚ) (j : ℕ) (a : ℚ) :
    sum f (C a*X^j)= f j*a := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial j a).sum (fun i x => f i*x)=_
  rw [sum_monomial_index _ _ (by simp)]

lemma scale (f : ℕ → ℚ) (a : ℚ) (p : Poly) :
    sum f (C a*p)=a*sum f p := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

lemma times (p : Poly) (i : ℕ) : row i (X*p)=row (i+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q h g => rw [mul_add,map_add,h,g,map_add]
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial,show X*(C a*X^j)=C a*X^(j+1) by ring,
      row,row,term,term,show i+(j+1)=i+1+j by omega]

lemma filt (p : Poly) (i : ℕ) : row i (rho*p)=sum (fun j=>t (i+j)) p := by
  induction p using Polynomial.induction_on' with
  | add p q h g => rw [mul_add,map_add,h,g,map_add]
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial,rho,add_mul,add_mul,one_mul,
      show X^2*(C a*X^j)=C a*X^(j+2) by ring,
      show X*(C a*X^j)=C a*X^(j+1) by ring,
      map_add,map_add,row,term,term,term,term]
    simp only [t,Nat.add_assoc]
    ring

lemma halve (i : ℕ) (p : Poly) :
    col 0 i (p.comp (X^2))=row i p ∧ col 1 i (p.comp (X^2))=0 ∧
    col 0 i (X*p.comp (X^2))=0 ∧ col 1 i (X*p.comp (X^2))=row i p := by
  induction p using Polynomial.induction_on' with
  | add p q h g =>
    obtain ⟨h1,h2,h3,h4⟩:=h
    obtain ⟨g1,g2,g3,g4⟩:=g
    simp only [add_comp,mul_add,map_add,h1,h2,h3,h4,g1,g2,g3,g4,add_zero,and_self]
  | monomial j a =>
    rw [monomial_comp,←pow_mul,←C_mul_X_pow_eq_monomial,
      show X*(C a*X^(2*j))=C a*X^(2*j+1) by ring]
    simp [col,row,term,show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]

lemma push (i : ℕ) (p : Poly) :
    row (2*i) p=col 1 i (rho*p) ∧ row (2*i+1) p=col 0 i (rho*p) := by
  induction p using Polynomial.induction_on' with
  | add p q h g => simp only [mul_add,map_add,h.1,h.2,g.1,g.2,and_self]
  | monomial j a =>
    have h0 (k : ℕ) : s (2*k)=s k := by
      exact_mod_cast (stern_diatomic_double_pair k).1
    have h1 (k : ℕ) : s (2*k+1)=s k+s (k+1) := by
      exact_mod_cast (stern_diatomic_double_pair k).2
    rw [←C_mul_X_pow_eq_monomial,rho,add_mul,add_mul,one_mul,
      show X^2*(C a*X^j)=C a*X^(j+2) by ring,
      show X*(C a*X^j)=C a*X^(j+1) by ring]
    obtain ⟨l,rfl|rfl⟩ : ∃ l,j=2*l ∨ j=2*l+1 := ⟨j/2,by omega⟩
    · simp only [map_add,col,row,term,show (2*l+2)%2=0 by omega,show (2*l+2)/2=l+1 by omega,
        show (2*l+1)%2=1 by omega,show (2*l+1)/2=l by omega,show 2*l%2=0 by omega,
        show 2*l/2=l by omega,show 2*i+2*l=2*(i+l) by omega,
        show 2*i+1+2*l=2*(i+l)+1 by omega,h0,h1]
      simp [Nat.add_assoc];ring
    · simp only [map_add,col,row,term,show (2*l+1+2)%2=1 by omega,show (2*l+1+2)/2=l+1 by omega,
        show (2*l+1+1)%2=0 by omega,show (2*l+1+1)/2=l+1 by omega,
        show (2*l+1)%2=1 by omega,show (2*l+1)/2=l by omega,
        show 2*i+(2*l+1)=2*(i+l)+1 by omega,
        show 2*i+1+(2*l+1)=2*(i+(l+1)) by omega,h0,h1]
      simp [Nat.add_assoc];ring

lemma step (p u v : Poly) (r : rho*p=u.comp (X^2)+X*v.comp (X^2)) (i : ℕ) :
    row (2*i) p=row i v ∧ row (2*i+1) p=row i u := by
  rw [(push i p).1,(push i p).2,r,map_add,map_add]
  simp only [(halve i u).1,(halve i u).2.1,(halve i v).2.2.1,(halve i v).2.2.2,
    add_zero,zero_add,and_self]

lemma vanish {f : ℕ → ℚ} {n : ℕ} (h : (hankel f 0 n).det ≠ 0)
    (p : Poly) (hn : p.natDegree<n) (hp : ∀ i<n, sum (fun j=>f (i+j)) p=0) : p=0 := by
  let v : Fin n → ℚ := fun j => p.coeff j.val
  have e : (hankel f 0 n).mulVec v=0 := by
    funext i
    have q:=hp i.val i.isLt
    change p.sum (fun j a=>f (i.val+j)*a)=0 at q
    rw [sum_eq_of_subset _ (by simp) (s:=Finset.range n) (by
      intro j hj
      exact Finset.mem_range.mpr ((le_natDegree_of_mem_supp _ hj).trans_lt hn)),←Fin.sum_univ_eq_sum_range] at q
    simpa [Matrix.mulVec,dotProduct,hankel,v] using q
  have he:=Matrix.eq_zero_of_mulVec_eq_zero h e
  ext i
  rw [coeff_zero]
  by_cases hi : i<n
  · exact congrFun he ⟨i,hi⟩
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma rhoD : rho.natDegree=2 := by
  unfold rho
  compute_degree!

lemma noSmall {n : ℕ} (hn : 2≤n) (f : Poly) (d : f.natDegree≤n+1) (r : rho ∣ f)
    (h : ∀ i<n,row i f=0) : f=0 := by
  obtain ⟨g,rfl⟩:=r
  by_cases hg : g=0
  · rw [hg,mul_zero]
  have hr : rho≠0 := by intro e;have:=rhoD;rw [e,natDegree_zero] at this;omega
  rw [natDegree_mul hr hg,rhoD] at d
  have ht : (hankel t 0 n).det ≠ 0 := by
    intro hz
    exact stern_diatomic_unshifted_nonzero _ (by omega : 2≤2*n+1) ((odd_iff 0 n).mpr (.inr hz))
  have e:=vanish ht g (by omega) (fun i hi => by rw [←filt];exact h i hi)
  exact (hg e).elim

variable {n : ℕ} {P Q : Poly} {a b c d : ℚ}
def norm (a b : ℚ) := a^2-a*b+b^2
def wedge (a b c d : ℚ) := a*d-b*c
def mixed (a b c d : ℚ) := a*c-b*c+b*d
def rem (P : Poly) (a b : ℚ) := rho ∣ P-(C a + C b*X)

lemma separate (hn : 2≤n) (hp : orth n P) (hq : orth (n+1) Q)
    (u : rem P a b) (v : rem Q c d) : norm a b≠0 ∧ wedge a b c d≠0 := by
  have nz : a≠0 ∨ b≠0 := by
    by_contra! e
    have h : rho ∣ P := by simpa [rem,e] using u
    have z:=noSmall hn P (hp.1.le.trans (by omega)) h hp.2
    have t:=hp.1
    rw [z,natDegree_zero] at t
    omega
  constructor
  · unfold norm
    rcases nz with na|nb
    · nlinarith [sq_pos_of_ne_zero na,sq_nonneg (a-2*b)]
    · nlinarith [sq_pos_of_ne_zero nb,sq_nonneg (b-2*a)]
  intro hz
  have f (x y : ℚ) (hx : x≠0) (e : x*c=y*a) (g : x*d=y*b) : False := by
    have deg : (C x*Q-C y*P).natDegree=n+1 := by
      have t:=natDegree_C_mul_le y P
      rw [hp.1] at t
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C_mul hx,hq.1];omega),
        natDegree_C_mul hx,hq.1]
    have h : rho ∣ C x*Q - C y*P := by
      have eq : C x*Q-C y*P = C x*(Q-(C c+C d*X))-C y*(P-(C a+C b*X)) := by
        have e1:=congrArg (C : ℚ →+* Poly) e
        have e2:=congrArg (C : ℚ →+* Poly) g
        rw [map_mul,map_mul] at e1 e2
        linear_combination e1 + X*e2
      rw [eq]
      exact dvd_sub (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right u _)
    have z:=noSmall hn _ deg.le h (by
      intro i hi
      rw [map_sub,row,scale,scale]
      have h1:=hp.2 i hi
      have h2:=hq.2 i (by omega)
      unfold row at h1 h2
      rw [h1,h2,mul_zero,mul_zero,sub_self])
    rw [z,natDegree_zero] at deg
    omega
  unfold wedge at hz
  rcases nz with na|nb
  · exact f a c na (mul_comm _ _) (by linarith)
  exact f b d nb (by linarith) (mul_comm _ _)

lemma substRem (u : rem P a b) :
    ∃ g : Poly, P.comp (X^2)=C a+C b*X^2+rho*g := by
  obtain ⟨g,hg⟩:=u
  refine ⟨(X^2-X+1)*g.comp (X^2),?_⟩
  rw [sub_eq_iff_eq_add.mp hg,add_comp,mul_comp,add_comp,C_mul_comp,X_comp,C_comp]
  simp only [rho,add_comp,pow_comp,X_comp,one_comp]
  ring

def top (P Q : Poly) (a b c d : ℚ) :=
  C (norm a b)*Q+C (wedge a b c d-mixed a b c d)*P
def bot (P Q : Poly) (a b c d : ℚ) :=
  C (mixed a b c d)*Q-C (norm c d)*P
def build (U V : Poly) := U.comp (X^2)+X*V.comp (X^2)

lemma divisible (u : rem P a b) (v : rem Q c d) :
    rho ∣ build (top P Q a b c d) (C (wedge a b c d)*P) ∧
    rho ∣ build (bot P Q a b c d) (C (wedge a b c d)*Q) := by
  obtain ⟨f,hf⟩:=substRem u
  obtain ⟨g,hg⟩:=substRem v
  constructor
  · use C (norm a b)*g + C (wedge a b c d-mixed a b c d)*f +
      X*C (wedge a b c d)*f + C (wedge a b c d)*(C (a-b)+C b*X)
    simp only [build,top,add_comp,C_mul_comp,hf,hg]
    simp only [norm,wedge,mixed,rho,map_add,map_mul,map_pow,map_sub]
    ring
  · use C (mixed a b c d)*g-C (norm c d)*f+
      X*C (wedge a b c d)*g + C (wedge a b c d)*(C (c-d)+C d*X)
    simp only [build,bot,sub_comp,C_mul_comp,hf,hg]
    simp only [norm,wedge,mixed,rho,map_add,map_mul,map_pow,map_sub]
    ring

lemma liftDegree (p : Poly) (i : ℕ) (e : (rho*p).natDegree=i+2) :
    p.natDegree=i := by
  have nz : rho*p≠0 := by intro t; rw [t,natDegree_zero] at e;omega
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),rhoD] at e
  omega

lemma left (hp : orth n P) (hq : orth (n+1) Q)
    (ha : norm a b≠0) (p : Poly) (e : rho*p=build (top P Q a b c d) (C (wedge a b c d)*P)) :
    orth (2*n) p := by
  have hd : (top P Q a b c d).natDegree=n+1 := by
    have h:=natDegree_C_mul_le (wedge a b c d-mixed a b c d) P
    rw [hp.1] at h
    rw [top,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul ha,hq.1];omega),
      natDegree_C_mul ha,hq.1]
  have h (V : Poly) (hv : V.natDegree≤n) : (X*V.comp (X^2)).natDegree ≤ 2*n+1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_comp,natDegree_X,natDegree_X_pow]
    omega
  constructor
  · apply liftDegree
    have lo:=h _ ((natDegree_C_mul_le (wedge a b c d) P).trans hp.1.le)
    rw [e,build,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_comp,hd,natDegree_X_pow];omega),
      natDegree_comp,hd,natDegree_X_pow]
    omega
  intro j hj
  obtain ⟨i,rfl|rfl⟩ : ∃ i,j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
  · rw [(step _ _ _ e i).1,row,scale,←row,hp.2 i (by omega),mul_zero]
  rw [(step _ _ _ e i).2,top,map_add,row,scale,scale,←row,hp.2 i (by omega),
    hq.2 i (by omega),mul_zero,mul_zero,add_zero]

lemma right (hp : orth n P) (hq : orth (n+1) Q)
    (hb : wedge a b c d≠0) (p : Poly) (e : rho*p=build (bot P Q a b c d) (C (wedge a b c d)*Q)) :
    orth (2*n+1) p := by
  have hd : (bot P Q a b c d).natDegree ≤ n+1 := by
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hq.1.le)
      ((natDegree_C_mul_le _ _).trans (hp.1.le.trans (by omega))))
  have deg : ((C (wedge a b c d)*Q).comp (X^2)).natDegree=(n+1)*2 := by
    rw [natDegree_comp,natDegree_C_mul hb,hq.1,natDegree_X_pow]
  have nz : (C (wedge a b c d)*Q).comp (X^2)≠0 := by
    intro h;rw [h,natDegree_zero] at deg;omega
  have hi : (X*(C (wedge a b c d)*Q).comp (X^2)).natDegree=2*n+3 := by
    rw [natDegree_mul X_ne_zero nz,natDegree_X,deg]
    omega
  constructor
  · apply liftDegree
    rw [e,build,add_comm,natDegree_add_eq_left_of_natDegree_lt
      (by rw [hi,natDegree_comp,natDegree_X_pow];omega),hi]
  intro j hj
  obtain ⟨i,rfl|rfl⟩ : ∃ i,j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
  · rw [(step _ _ _ e i).1,row,scale,←row,hq.2 i (by omega),mul_zero]
  rw [(step _ _ _ e i).2,bot,map_sub,row,scale,scale,←row,hp.2 i (by omega),
    hq.2 i (by omega),mul_zero,mul_zero,sub_self]

end
end DiatomicJet

theorem stern_diatomic_orthogonal_doubling (n : ℕ) (hn : 2 ≤ n)
    (P Q : DiatomicJet.Poly) (hp : DiatomicJet.orth n P) (hq : DiatomicJet.orth (n+1) Q)
    (a b c d : ℚ) (u : DiatomicJet.rem P a b) (v : DiatomicJet.rem Q c d) :
    ∃ U V : DiatomicJet.Poly, DiatomicJet.orth (2*n) U ∧ DiatomicJet.orth (2*n+1) V ∧
      DiatomicJet.rho*U=DiatomicJet.build (DiatomicJet.top P Q a b c d)
        (Polynomial.C (DiatomicJet.wedge a b c d)*P) ∧
      DiatomicJet.rho*V=DiatomicJet.build (DiatomicJet.bot P Q a b c d)
        (Polynomial.C (DiatomicJet.wedge a b c d)*Q) := by
  open DiatomicJet in
    obtain ⟨x,y⟩:=separate hn hp hq u v
    obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩:=divisible u v
    exact ⟨U,V,left hp hq x _ hu.symm,right hp hq y _ hv.symm,hu.symm,hv.symm⟩
