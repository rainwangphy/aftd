import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# three_equal_prices_with_a_relation_gap_give_a_primitive_character

Topic: elementary_number_theory   Node: af44d63ec62f

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 gives the sharp three-site value and the asymptotic lower bound for unrestricted support.

Let P be a finite indexed family of integral pairs with rational prices, equal to one on three sites making a triangle of nonzero signed doubled area D. Suppose any integer zero relation of positive price has cost more than half the absolute doubled area. Then there is an integral linear form giving all prices modulo D, which in particular are integral. Every integer vector admits a signed integral lift through P at every integer price congruent to the form modulo D.
-/

open scoped BigOperators
namespace BoxPrices
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {ι : Type*} [Fintype ι]
private def seen (P : ι → ℤ×ℤ) (w : ι → ℚ) (x y : ℤ) (c : ℚ) : Prop :=
  ∃ z : ι → ℤ,(∑ i,(P i).1*z i)=x ∧ (∑ i,(P i).2*z i)=y ∧ (∑ i,w i*z i)=c

variable {P : ι → ℤ×ℤ} {w : ι → ℚ}
private theorem combine {x y u v : ℤ} {c d : ℚ}
    (a : seen P w x y c) (b : seen P w u v d) :
    seen P w (x+u) (y+v) (c+d):=by
  obtain ⟨z,h,k,l⟩:=a
  obtain ⟨z',h',k',l'⟩:=b
  exact ⟨z+z',by simp [mul_add,Finset.sum_add_distrib,h,h'],
    by simp [mul_add,Finset.sum_add_distrib,k,k'],by simp [mul_add,Finset.sum_add_distrib,l,l']⟩

private theorem scale {x y : ℤ} {c : ℚ} (a : seen P w x y c) (r : ℤ) :
    seen P w (r*x) (r*y) (r*c):=by
  obtain ⟨z,rfl,rfl,rfl⟩:=a
  refine ⟨fun i=>r*z i,?_,?_,?_⟩ <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
    intros <;> push_cast <;> ring

private theorem one (P : ι → ℤ×ℤ) (w : ι → ℚ) (a : ι) :
    seen P w (P a).1 (P a).2 (w a):=by
  classical
  refine ⟨fun i=>if i=a then 1 else 0,?_,?_,?_⟩ <;> simp [mul_ite]

private theorem three (a b c : ι) (ea : w a=1) (eb : w b=1) (ec : w c=1)
    (r s t : ℤ) : seen P w (r*(P a).1+s*(P b).1+t*(P c).1)
    (r*(P a).2+s*(P b).2+t*(P c).2) ((r+s+t:ℤ):ℚ):=by
  simpa [ea,eb,ec] using combine (combine (scale (one P w a) r) (scale (one P w b) s)) (scale (one P w c) t)

private theorem exact_price {D : ℤ} {c : ℚ} (ne : D≠0)
    (whole : seen P w 0 0 D)
    (gap : ∀ u : ℚ,seen P w 0 0 u → 0<u → |(D:ℚ)|<2*u)
    (a : seen P w 0 0 c) : ∃ t : ℤ,c=D*(t:ℚ):=by
  have dn : (D:ℚ)≠0:=by exact_mod_cast ne
  let t : ℤ:=round (c/D)
  have z : seen P w 0 0 (c-D*t):=by
    simpa [sub_eq_add_neg,mul_comm] using combine a (scale whole (-t))
  have cap : |c-(D:ℚ)*t|≤|(D:ℚ)| *(1/2):=by
    have h : |c/(D:ℚ)-(t:ℚ)|≤1/2:=abs_sub_round (c/(D:ℚ))
    have e : c-(D:ℚ)*t=D*(c/D-t):=by rw [mul_sub,mul_div_cancel₀ _ dn]
    rw [e,abs_mul];exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  refine ⟨t,?_⟩
  rcases lt_trichotomy (c-(D:ℚ)*t) 0 with h|h|h
  · have neg : seen P w 0 0 (-(c-(D:ℚ)*t)):=by simpa using scale z (-1)
    linarith only [gap _ neg (neg_pos.mpr h),(abs_le.mp cap).1]
  · exact sub_eq_zero.mp h
  · linarith only [gap _ z h,(abs_le.mp cap).2]

private theorem primitive {A B C : ℤ} (a b c : ℤ×ℤ)
    (ne : A+B+C≠0)
    (f : A*a.1+B*b.1+C*c.1=0) (g : A*a.2+B*b.2+C*c.2=0)
    (unit : ∀ r s t : ℤ, r*a.1+s*b.1+t*c.1=0 → r*a.2+s*b.2+t*c.2=0 → A+B+C ∣ r+s+t) :
    ∃ l n k : ℤ,A*l+B*n+C*k=1:=by
  let G : ℕ:=Int.gcd A B
  let H : ℕ:=Int.gcd (G:ℤ) C
  have h : (H:ℤ)∣(G:ℤ):=Int.gcd_dvd_left _ _
  obtain ⟨r,rh⟩:=h.trans (Int.gcd_dvd_left A B)
  obtain ⟨s,sh⟩:=h.trans (Int.gcd_dvd_right A B)
  obtain ⟨t,th⟩:=(show (H:ℤ)∣C from Int.gcd_dvd_right _ _)
  have eq : A+B+C=H*(r+s+t):=by rw [rh,sh,th];ring
  have nz : (H:ℤ)≠0:=by
    intro z;rw [z,zero_mul] at eq;exact ne eq
  have u:=unit r s t
    (mul_left_cancel₀ nz (by rw [mul_zero];rw [rh,sh,th] at f;linear_combination f))
    (mul_left_cancel₀ nz (by rw [mul_zero];rw [rh,sh,th] at g;linear_combination g))
  obtain ⟨m,hm⟩:=u
  have small : (H:ℤ)*m=1:=by
    apply mul_left_cancel₀ ne
    rw [mul_one];linear_combination -eq-H*hm
  have h1 : H=1:=by
    have dvd : (H:ℤ)∣1:=⟨m,small.symm⟩
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast dvd)
  have first := Int.gcd_eq_gcd_ab A B
  change (G:ℤ)=_ at first
  have second := Int.gcd_eq_gcd_ab (G:ℤ) C
  rw [show Int.gcd (G:ℤ) C=1 from h1,Nat.cast_one] at second
  refine ⟨Int.gcdA A B*Int.gcdA G C,Int.gcdB A B*Int.gcdA G C,Int.gcdB G C,?_⟩
  linear_combination -(Int.gcdA (G:ℤ) C)*first - second


private theorem basis (a b c : ℤ×ℤ)
    (one : ∃ l n k : ℤ,davenport_det b c*l+davenport_det c a*n+davenport_det a b*k=1)
    (p : ℤ×ℤ) :
    ∃ u v z : ℤ,p.1=u*a.1+v*b.1+z*c.1 ∧ p.2=u*a.2+v*b.2+z*c.2:=by
  obtain ⟨l,n,k,eq⟩:=one
  let u := n*davenport_det c p+k*davenport_det p b
  let v := l*davenport_det p c+k*davenport_det a p
  let z := l*davenport_det b p+n*davenport_det p a
  unfold davenport_det at eq
  refine ⟨u,v,z,?_,?_⟩ <;> dsimp only [u,v,z,davenport_det]
  · linear_combination -p.1*eq
  · linear_combination -p.2*eq

end BoxPrices

theorem three_equal_prices_with_a_relation_gap_give_a_primitive_character
    {ι : Type*} [Fintype ι] (P : ι → ℤ×ℤ) (w : ι → ℚ)
    (a b c : ι) (ea : w a=1) (eb : w b=1) (ec : w c=1)
    (D : ℤ) (de : D=davenport_det (P b-P a) (P c-P a)) (ne : D≠0)
    (gap : ∀ y : ι → ℤ,(∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 →
      0<(∑ i,w i*y i) → |(D:ℚ)|<2*(∑ i,w i*y i)) :
    ∃ u v : ℤ,(∀ i,∃ r : ℤ,w i=(r:ℚ) ∧ D ∣ r-(u*(P i).1+v*(P i).2)) ∧
      ∀ x y r : ℤ,D ∣ r-(u*x+v*y) →
        ∃ z : ι → ℤ,(∑ i,(P i).1*z i)=x ∧ (∑ i,(P i).2*z i)=y ∧ (∑ i,w i*z i)=(r:ℚ) := by
  let A:=davenport_det (P b) (P c)
  let B:=davenport_det (P c) (P a)
  let C:=davenport_det (P a) (P b)
  have area : D=A+B+C:=by rw [de];dsimp [A,B,C,davenport_det];ring
  have f : A*(P a).1+B*(P b).1+C*(P c).1=0:=by dsimp [A,B,C,davenport_det];ring
  have g : A*(P a).2+B*(P b).2+C*(P c).2=0:=by dsimp [A,B,C,davenport_det];ring
  have full:=BoxPrices.three (P:=P) a b c ea eb ec A B C
  rw [f,g,←area] at full
  have exactCost (q : ℚ) (hq : BoxPrices.seen P w 0 0 q) : ∃ t : ℤ,q=D*(t:ℚ):=by
    apply BoxPrices.exact_price ne full _ hq
    rintro _ ⟨z,p,e,rfl⟩
    exact gap z p e
  have coeff:=BoxPrices.primitive (P a) (P b) (P c) (show A+B+C≠0 by rwa [←area]) f g
    (by
      intro r s t p q
      have h:=BoxPrices.three (P:=P) a b c ea eb ec r s t
      rw [p,q] at h
      obtain ⟨k,hk⟩:=exactCost _ h
      rw [←area];exact ⟨k,by exact_mod_cast hk⟩)
  have vector (p : ℤ×ℤ) : ∃ u : ℤ,BoxPrices.seen P w p.1 p.2 u:=by
    obtain ⟨r,s,t,e,e'⟩:=BoxPrices.basis (P a) (P b) (P c) coeff p
    exact ⟨r+s+t,by rw [e,e'];exact BoxPrices.three a b c ea eb ec r s t⟩
  obtain ⟨u,hu⟩:=vector (1,0)
  obtain ⟨v,hv⟩:=vector (0,1)
  have lin (x y : ℤ) : BoxPrices.seen P w x y ((u*x+v*y:ℤ):ℚ):=by
    simpa [mul_comm] using BoxPrices.combine (BoxPrices.scale hu x) (BoxPrices.scale hv y)
  refine ⟨u,v,?_,?_⟩
  · intro i
    let R:=u*(P i).1+v*(P i).2
    have h : BoxPrices.seen P w 0 0 (w i-R):=by
      simpa [R,sub_eq_add_neg] using BoxPrices.combine (BoxPrices.one P w i)
        (BoxPrices.scale (lin (P i).1 (P i).2) (-1))
    obtain ⟨k,hk⟩:=exactCost _ h
    refine ⟨D*k+R,?_,k,?_⟩
    · push_cast;linarith only [hk]
    · dsimp [R];ring
  · rintro x y r ⟨k,eq⟩
    have h:=BoxPrices.combine (lin x y) (BoxPrices.scale full k)
    have e : ((u*x+v*y:ℤ):ℚ)+(k:ℚ)*D=r:=by
      have s : u*x+v*y+k*D=r:=by linarith only [eq]
      exact_mod_cast s
    rw [mul_zero,add_zero,add_zero,e] at h
    exact h
