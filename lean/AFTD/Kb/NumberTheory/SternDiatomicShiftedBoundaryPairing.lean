import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_shifted_boundary_pairing

Topic: elementary_number_theory   Node: ac4020b47453

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

Fix a natural order n and an integral frame d with a lifted pair of response corrections p,q and error w as in the four-column response theorem. Write K and A for the unshifted Hankel forms of respectively the three-term half-filter and the diatomic sequence. Put P=d.f 2 and let α be one if the frame flag is true and zero otherwise. The expression 2K(q,α(P+w)−p)−K(P,w)+αA(w,w) is two modulo four.
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Tail
def early (t : Z n) : Prop := ∀ i : Fin n,n ≤ i.val+2 → t i=0
def tri (t : Z n) (g : ℕ → ℤ) := ev g t 0+ev g t 1+ev g t 2

lemma coordinate (i : ℕ) (hi : i < n) : ∃ (a b : ℤ) (t : Z n),
    early t ∧ ∀ g : ℕ → ℤ,g i=a*g 0+b*g 1+tri t g := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i<2
    · interval_cases i
      · exact ⟨1,0,0,by simp [early],by simp [tri,ev]⟩
      · exact ⟨0,1,0,by simp [early],by simp [tri,ev]⟩
    let j:=i-2
    obtain ⟨a,b,t,h₁,f⟩:=ih j (by omega) (by omega)
    obtain ⟨c,d,u,h₂,e⟩:=ih (j+1) (by omega) (by omega)
    let k:Fin n:=⟨j,by omega⟩
    refine ⟨-a-c,-b-d,Pi.single k 1-t-u,?_,?_⟩
    · intro l hl
      have h : l ≠ k:=by intro r;subst l;change n≤j+2 at hl;omega
      simp [Pi.single_eq_of_ne h,h₁ l hl,h₂ l hl]
    intro g
    have w (m : ℕ) : ev g (Pi.single k 1) m=g (j+m) := by
      change dotProduct (fun l : Fin n => g (l.val+m)) (Pi.single k (1:ℤ))=_
      rw [dotProduct_single,mul_one]
    simp only [tri,en,w,Nat.add_zero]
    rw [show i=j+2 by omega]
    unfold tri at f e
    have v:=f g
    have q:=e g
    linarith only [v,q]

lemma division (w : Z n) : ∃ (a b : ℤ) (t : Z n),early t ∧
    ∀ g : ℕ → ℤ,ev g w 0=a*g 0+b*g 1+tri t g := by
  suffices ∀ S : Finset (Fin n),∃ (a b : ℤ) (t : Z n),early t ∧
      ∀ g : ℕ → ℤ,(∑ i ∈ S,g i.val*w i)=a*g 0+b*g 1+tri t g by
    simpa only [ev,Nat.add_zero] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp [early],by simp [tri,ev]⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,t,h₁,f⟩:=ih
    obtain ⟨c,d,u,h₂,e⟩:=coordinate i.val i.isLt
    refine ⟨a+c*w i,b+d*w i,t+w i • u,?_,?_⟩
    · intro j hj
      simp [h₁ j hj,h₂ j hj]
    intro g
    rw [Finset.sum_insert hi,f g,e g]
    simp only [tri,el,es]
    ring

lemma cut (w : Z n) (a : ℕ) (ha : a≤1)
    (h : (2:ℤ) ∣ ev s w 0-a) (j : (2:ℤ) ∣ ev s w 1-1) :
    ∃ (t : Z n), early t ∧ ∀ (g : ℕ → ℤ) (k : ℤ),k ∣ g 0 → k ∣ g 1 →
      2*k ∣ ev g w 0-g a-tri t g := by
  obtain ⟨x,y,t,ht,f⟩:=division w
  have e:=f s
  have v:=f (fun i=>s (i+1))
  have z : ev (fun i=>s (i+1)) w 0=ev s w 1:=by simp [ev]
  have r : tri t s=2*ev b t 0:=ev2 t 0
  have o : tri t (fun i=>s (i+1))=2*ev b t 1:=by
    rw [←ev2]
    simp [tri,ev,←Nat.add_assoc]
  have s2 : s 2=1:=(DiatomicLift.even 1).trans DiatomicPair.b1
  have s0 : s 0=0:=DiatomicPair.b0
  have s1 : s 1=1:=DiatomicPair.b1
  rw [r,s0,s1] at e
  rw [o,z] at v
  norm_num only [Nat.reduceAdd,s1,s2] at v
  refine ⟨t,ht,?_⟩
  intro g k h₀ h₁
  rw [f]
  interval_cases a
  · rw [show x*g 0+y*g 1+tri t g-g 0-tri t g=(x-1)*g 0+y*g 1 by ring]
    exact dvd_add (mul_dvd_mul (by norm_num at h;omega) h₀)
      (mul_dvd_mul (by norm_num at h;omega) h₁)
  · rw [show x*g 0+y*g 1+tri t g-g 1-tri t g=x*g 0+(y-1)*g 1 by ring]
    exact dvd_add (mul_dvd_mul (by norm_num at h;omega) h₀)
      (mul_dvd_mul (by norm_num at h;omega) h₁)
end Tail
end
end DiatomicCube

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Tail
local notation "K₁" => DiatomicRep.form (DiatomicRep.B 1)

lemma diagonal (x : Z n) (g f : ℕ → ℤ)
    (h : ∀ i,(2:ℤ) ∣ g (2*i)-f i) : (2:ℤ) ∣ form g x x-ev f x 0 := by
  suffices ∀ S : Finset (Fin n),(2:ℤ) ∣
      (∑ i ∈ S,∑ j ∈ S,g (i.val+j.val)*x i*x j)-∑ i ∈ S,f i.val*x i by
    simpa only [form,ev,Nat.add_zero] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have e : (2:ℤ) ∣ g (i.val+i.val)*x i*x i-f i.val*x i := by
      have d : (2:ℤ) ∣ x i*(x i-1) := by
        rcases (show 2∣x i ∨ 2∣x i-1 by omega) with a|a
        · exact dvd_mul_of_dvd_left a _
        · exact dvd_mul_of_dvd_right a _
      rw [←two_mul,show g (2*i.val)*x i*x i-f i.val*x i =
          g (2*i.val)*(x i*(x i-1))+(g (2*i.val)-f i.val)*x i by ring]
      exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_left (h i.val) _)
    have m : (∑ j ∈ S,g (j.val+i.val)*x j*x i)=∑ j ∈ S,g (i.val+j.val)*x i*x j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm];ring
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib]
    rw [m]
    omega

lemma oddDiag (x : Z n) : (2:ℤ) ∣ K₁ x x-ev b x 0-ev s x 1 := by
  have e:=diagonal x (DiatomicRep.B 1) (fun j=>b j+s (j+1))
    (fun i=>by unfold DiatomicRep.B b;rw [DiatomicPair.t_odd,sub_self];exact dvd_zero _)
  simpa only [ev,Nat.add_zero,add_mul,Finset.sum_add_distrib,sub_add_eq_sub_sub] using e

lemma threeDiag (x : Z n) :
    (2:ℤ) ∣ tri x (ev b x)-ev b x 0 ∧
    (2:ℤ) ∣ tri x (fun i=>ev b x (i+1))-ev b x 0-ev b x 1 := by
  have a:=diagonal x (fun i=>b i+b (i+1)+b (i+2)) b DiatomicPair.modEven
  have c:=diagonal x (fun i=>b (i+1)+b (i+2)+b (i+3))
    (fun i=>b i+b (i+1)) DiatomicPair.modOdd
  rw [formDot] at a c
  constructor
  · simpa only [DiatomicSecond.dot,ev,tri,Nat.add_zero,add_mul,Finset.sum_add_distrib,
      Nat.add_assoc] using a
  · simpa only [DiatomicSecond.dot,ev,tri,Nat.add_zero,add_mul,Finset.sum_add_distrib,
      Nat.add_assoc,Nat.reduceAdd,sub_add_eq_sub_sub] using c

lemma evForm (g : ℕ → ℤ) (x y : Z n) (a : ℕ) :
    ev (ev g x) y a=form (fun i=>g (i+a)) x y := by rw [eval];rfl

lemma cutStep (w t : Z n) (a : ℕ)
    (f : ∀ (g : ℕ → ℤ) (k : ℤ),k ∣ g 0 → k ∣ g 1 →
      2*k ∣ ev g w 0-g a-tri t g) :
    (2:ℤ) ∣ K₀ w t-ev b t a-ev b t 0 ∧
    (2:ℤ) ∣ K₁ w t-ev b t (a+1)-ev b t 0-ev b t 1 ∧
    (2:ℤ) ∣ ev b w 0-b a-ev b t 0-ev b t 1-ev b t 2 := by
  have r:=f (ev b t) 1 (one_dvd _) (one_dvd _)
  have s:=f (fun i=>ev b t (i+1)) 1 (one_dvd _) (one_dvd _)
  have u:=f b 1 (one_dvd _) (one_dvd _)
  obtain ⟨v,z⟩:=threeDiag t
  rw [evForm,DiatomicRep.symm] at r
  rw [show ev (fun i=>ev b t (i+1)) w 0=ev (ev b t) w 1 by simp [ev],evForm,
    DiatomicRep.symm] at s
  unfold tri at u
  unfold DiatomicRep.B
  omega
end Tail
end
end DiatomicCube

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Tail
local notation "K₁" => DiatomicRep.form (DiatomicRep.B 1)
variable {d : Frame n} (l : Lift d)

lemma kr1 (d : Frame n) (i : ℕ) (h : i+1<n) : ev b d.r (i+1)=0 := by
  have e:=d.kr (Pi.single (⟨i+1,h⟩ : Fin n) 1)
  unfold DiatomicRep.B at e
  rw [atUnit,atN,dif_pos d.hn,Pi.single_eq_of_ne (by simp [Fin.ext_iff]),mul_zero] at e
  exact e

lemma triP (t : Z n) (ht : early t) :
    tri t (ev b (d.f 2))= -2*K₁ l.w t := by
  have u (i : Fin n) :
      (ev b (d.f 2) i.val+ev b (d.f 2) (i.val+1)+ev b (d.f 2) (i.val+2))*t i=
        (-2)*(ev b l.w (i.val+1)*t i) := by
    by_cases j : i.val+1<n
    · have h:=kr1 d _ j
      rw [l.hw,el,el,el,es,(l.adj b _ i.isLt).1,←(l.adj b _ j).2] at h
      rw [show i.val+1+1=i.val+2 by omega] at h
      linear_combination t i*h
    rw [ht i (by omega)];ring
  unfold tri DiatomicRep.B
  rw [eval]
  simp only [ev,Nat.add_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [←add_mul]
  simpa only [ev,Finset.mul_sum,←Finset.sum_add_distrib,←add_mul] using u i

lemma firstPair (a : ℕ) (t : Z n)
    (f : ∀ (g : ℕ → ℤ) (k : ℤ),k ∣ g 0 → k ∣ g 1 →
      2*k ∣ ev g l.w 0-g a-tri t g)
    (ht : early t) :
    (4:ℤ) ∣ ev s l.w 0-K₀ (d.f 2) l.w-(s a-ev b (d.f 2) a)-
      2*ev b t 0-2*K₁ l.w t := by
  have c (i : ℕ) (hi : i<n) : (2:ℤ) ∣ s i-ev b (d.f 2) i := by
    have y:=d.p (Pi.single (⟨i,hi⟩ : Fin n) 1)
    unfold DiatomicRep.B at y
    rw [atUnit] at y
    change (2:ℤ) ∣ ev b (d.f 2) i-dotProduct (fun j : Fin n=>s (j.val+0))
      (Pi.single (⟨i,hi⟩ : Fin n) (1:ℤ)) at y
    rw [dotProduct_single,mul_one] at y
    change (2:ℤ) ∣ ev b (d.f 2) i-s i at y
    omega
  have m:=d.hn
  have k:=d.hn4
  have v:=f (fun i=>s i-ev b (d.f 2) i) 2 (c 0 (by omega)) (c 1 (by omega))
  have eq (i : ℕ) : ev (fun j=>s j-ev b (d.f 2) j) l.w i =
      ev s l.w i-ev (ev b (d.f 2)) l.w i := by simp only [ev,sub_mul,Finset.sum_sub_distrib]
  rw [eq,evForm,show tri t (fun i=>s i-ev b (d.f 2) i)=tri t s-tri t (ev b (d.f 2)) by
        simp only [tri,ev,sub_mul,Finset.sum_sub_distrib];ring,triP l _ ht,
      show tri t s=2*ev b t 0 from ev2 t 0] at v
  unfold DiatomicRep.B at *
  omega
end Tail
end
end DiatomicCube

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Tail
local notation "K₁" => DiatomicRep.form (DiatomicRep.B 1)
variable {d : Frame n} (l : Lift d)
lemma square (a : ℕ) (ha : a≤1) (h : (2:ℤ) ∣ ev s l.w 0-a) (t : Z n)
    (f : ∀ (g : ℕ → ℤ) (k : ℤ),k ∣ g 0 → k ∣ g 1 →
      2*k ∣ ev g l.w 0-g a-tri t g) :
    (4:ℤ) ∣ X₀ l.w l.w-a-2*K₀ l.w t-2*ev b t a := by
  have s₀ : s 0=0:=DiatomicPair.b0
  have s₁ : s 1=1:=DiatomicPair.b1
  have s₂ : s 2=1:=(DiatomicLift.even 1).trans s₁
  have z:=l.wt.2
  have v:=f (fun i=>ev s l.w i+s (i+a)) 2
    (by interval_cases a <;> norm_num only [Nat.reduceAdd,s₀,s₁,Nat.cast_zero,Nat.cast_one] at h ⊢ <;> omega)
    (by interval_cases a <;> norm_num only [Nat.reduceAdd,s₁,s₂] <;> omega)
  have b₁ : ev (fun i=>ev s l.w i+s (i+a)) l.w 0 = X₀ l.w l.w+ev s l.w a := by
    unfold DiatomicRep.A
    rw [←evForm]
    simp only [ev,Nat.add_zero,add_mul,Finset.sum_add_distrib]
  have b₂ : tri t (fun i=>ev s l.w i+s (i+a))=2*K₀ l.w t+2*ev b t a := by
    unfold DiatomicRep.B
    rw [eval,←ev2 t a]
    change ((∑ i : Fin n,(ev s l.w (i.val+0)+s (i.val+0+a))*t i)+
      (∑ i : Fin n,(ev s l.w (i.val+1)+s (i.val+1+a))*t i)+
      (∑ i : Fin n,(ev s l.w (i.val+2)+s (i.val+2+a))*t i))=
        2*(∑ i : Fin n,ev b l.w (i.val+0)*t i)+
          ((∑ i : Fin n,s (i.val+a)*t i)+(∑ i : Fin n,s (i.val+(a+1))*t i)+
          (∑ i : Fin n,s (i.val+(a+2))*t i))
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_zero,show i.val+1+a=i.val+(a+1) by omega,
      show i.val+2+a=i.val+(a+2) by omega]
    linear_combination t i*ev2 l.w i.val
  rw [b₁,b₂] at v
  interval_cases a <;> norm_num only [Nat.reduceAdd,s₀,s₂,Nat.cast_zero,Nat.cast_one] at v ⊢ <;> omega

lemma zeroP :
    (4:ℤ) ∣ 2*ev b l.p 0-K₀ (d.f 2) l.w+aa d*(X₀ l.w l.w-2*ev b l.w 0) := by
  let a:ℕ:=if d.α then 1 else 0
  have ha : a≤1:=by unfold a;split <;>omega
  have h : (2:ℤ) ∣ ev s l.w 0-a:=by simpa [a,aa,apply_ite Nat.cast] using l.wt.1
  obtain ⟨t,ht,f⟩:=cut l.w a ha h l.wt.2
  obtain ⟨p,q,r⟩:=cutStep _ _ _ f
  have c:=firstPair l _ _ f ht
  have u:=square l _ ha h _ f
  let e:Fin n:=⟨0,d.hn⟩
  have v:=l.pu (Pi.single e 1)
  rw [l.hw,left,ls,d.ex] at v
  have g:=d.p (Pi.single e 1)
  have k:=d.q (Pi.single e 1)
  have unit (i : ℕ) : ev s (Pi.single e 1) i=s i:=by
    change dotProduct (fun j : Fin n=>s (j.val+i)) (Pi.single e (1:ℤ))=_
    rw [dotProduct_single,mul_one];simp [e]
  have s0 : s 0=0:=DiatomicPair.b0
  have s1 : s 1=1:=DiatomicPair.b1
  rw [unit,s0] at g
  rw [unit,s1] at k
  have a₀ : b 0=1:=by simpa [DiatomicPair.b0,DiatomicPair.b1] using DiatomicPair.t_even 0
  have a₁ : b 1=2:=by
    have w : b 1=b 0+s 1:=DiatomicPair.t_odd 0
    rw [w,a₀,s1];decide
  have j : ev b (d.f 2) 1=ev b (d.f 3) 0:=(l.adj b _ d.hn).2
  unfold DiatomicRep.B at g k
  rw [atUnit] at g k
  change (2:ℤ) ∣ ev b (d.f 2) 0-0 at g
  change (2:ℤ) ∣ ev b (d.f 3) 0-1 at k
  have evB (x : Z n) : K₀ x (Pi.single e 1)=ev b x 0:=atUnit b 0 x e
  have evA (x : Z n) : X₀ x (Pi.single e 1)=ev s x 0:=atUnit s 0 x e
  cases y:d.α <;>
    simp only [a,aa,y,Frame.U,Bool.false_eq_true,if_true,if_false,left,
      evA,evB,el,Nat.add_zero,Nat.reduceAdd,Nat.cast_zero,Nat.cast_one,
      zero_mul,one_mul,s0,s1,a₀,a₁] at c u v g k p q r ⊢ <;> omega
end Tail
end
end DiatomicCube

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Tail
local notation "K₁" => DiatomicRep.form (DiatomicRep.B 1)
variable {d : Frame n} (l : Lift d)
def Y := aa d • (d.f 2+l.w)-l.p
lemma skew (i : ℕ) (h : i+1<n) :
    (2:ℤ) ∣ ev b l.q i+ev b (Y l) (i+1) := by
  have u:=l.pu (Pi.single (⟨i+1,h⟩ : Fin n) 1)
  have v:=l.qv (Pi.single (⟨i,by omega⟩ : Fin n) 1)
  unfold DiatomicRep.A DiatomicRep.B at u v
  rw [atUnit,atUnit,atUnit] at u
  rw [atUnit,atUnit,atUnit] at v
  have m:=kr1 d _ h
  rw [l.hw,el,el,el,es] at m
  obtain ⟨p,q⟩:=l.adj b i (by omega)
  cases e:d.α <;> simp only [Y,aa,Frame.U,Frame.V,e,Bool.false_eq_true,if_true,if_false,
    Nat.add_zero,el,en,es,zero_mul,one_mul] at u v ⊢ <;>omega

lemma oddR (d : Frame n) : (2:ℤ) ∣ K₁ d.r d.r-1 := by
  have h:=d.kr (Pi.single (⟨0,d.hn⟩ : Fin n) 1)
  unfold DiatomicRep.B at h
  rw [atUnit,atN,dif_pos d.hn,Pi.single_eq_same,mul_one] at h
  have k:=d.q d.r
  rw [DiatomicRep.symm,d.kr,d.f0 3 (by decide) le_rfl,mul_zero] at k
  have r:=oddDiag d.r
  have f:=d.odd
  change ev b d.r 0=d.L at h
  omega
lemma oddQ : (2:ℤ) ∣ K₀ l.q d.r-1 := by
  have h:=l.qv d.r
  have r:=d.vals.2.2
  rw [DiatomicRep.symm _ d.V,d.kr] at h
  have v : atN d.V 0=0 := by
    have p:=d.f0 2 (by decide) (by decide)
    have q:=d.f0 3 (by decide) le_rfl
    cases e:d.α <;> simp [Frame.V,e,atN,d.hn] at p q ⊢ <;>simp [p,q]
  rw [v,mul_zero] at h
  omega

lemma endPair (q y : Z n) (h : ∀ i,i+1<n → (2:ℤ) ∣ ev b q i+ev b y (i+1))
    (r : Frame n) (a : (2:ℤ) ∣ K₀ q r.r-1) : (2:ℤ) ∣ K₀ q y+K₁ y y := by
  let z:Fin n:=⟨n-1,by have :=r.hn;omega⟩
  let f:=ev b q z.val+ev b y (z.val+1)
  let g:=ev b r.r (z.val+1)
  have F (x : Z n) : (2:ℤ) ∣ K₀ q x+K₁ y x-f*x z := by
    unfold DiatomicRep.B
    rw [eval,eval,←Finset.sum_add_distrib]
    rw [show f*x z=∑ i : Fin n, if i=z then f*x i else 0 by simp,
      ←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    split
    · next e => subst i;simp [f,add_mul]
    · next e =>
        have w : i.val+1<n:=by
          have : i.val ≠ n-1:=fun d=>e (Fin.ext d)
          omega
        rw [sub_zero,Nat.add_zero,←add_mul]
        exact dvd_mul_of_dvd_left (h _ w) _
  have G (x : Z n) : K₁ r.r x=g*x z := by
    unfold DiatomicRep.B
    rw [eval,Finset.sum_eq_single z]
    · intro i _ e
      have : i.val ≠ n-1:=fun d=>e (Fin.ext d)
      rw [kr1 r _ (by omega),zero_mul]
    · simp
  have R:=oddR r
  rw [G] at R
  have B:=F r.r
  rw [DiatomicRep.symm _ y r.r,G] at B
  have v:=F y
  have e : (2:ℤ) ∣ (1+g*y z)*y z := by
    by_cases k : (2:ℤ) ∣ y z
    · exact dvd_mul_of_dvd_right k _
    apply dvd_mul_of_dvd_left
    by_contra u
    have ge : (2:ℤ) ∣ g := by
      by_contra w
      obtain ⟨m,hm⟩ : (2:ℤ)∣g-1:=by omega
      obtain ⟨j,hj⟩ : (2:ℤ)∣y z-1:=by omega
      exact u ⟨1+m+j+2*m*j,by rw [show g=2*m+1 by omega,show y z=2*j+1 by omega];ring⟩
    have h:=dvd_mul_of_dvd_left ge (r.r z)
    omega
  have u:=dvd_mul_of_dvd_right (dvd_sub B a) (y z)
  have t:=dvd_mul_of_dvd_right R (f*y z)
  have s:=dvd_mul_of_dvd_right (dvd_sub e u) g
  have c : (2:ℤ) ∣ f*y z:=by
    have p:=dvd_sub s t
    ring_nf at p
    ring_nf
    simpa only [mul_comm] using p
  omega

lemma boundary :
    (4:ℤ) ∣ 2*K₀ l.q (Y l)-K₀ (d.f 2) l.w+aa d*X₀ l.w l.w-2 := by
  have h:=endPair l.q (Y l) (skew l) d (oddQ l)
  have f:=oddDiag (Y l)
  have a:=zeroP l
  have e:=d.p (Pi.single (⟨0,d.hn⟩ : Fin n) 1)
  have s₀ : ev s (Pi.single (⟨0,d.hn⟩ : Fin n) 1) 0=0 := by
    change dotProduct (fun i:Fin n=>s (i.val+0)) (Pi.single (⟨0,d.hn⟩ : Fin n) (1:ℤ))=0
    rw [dotProduct_single,mul_one];exact DiatomicPair.b0
  unfold DiatomicRep.B at e
  rw [atUnit,s₀] at e
  change (2:ℤ)∣ev b (d.f 2) 0-0 at e
  have u:=d.sy 2 (by decide) (Pi.single (⟨0,d.hn⟩ : Fin n) 1)
  unfold DiatomicRep.A at u
  rw [atUnit] at u
  change (2:ℤ)∣ev s (d.f 2) 1 at u
  have g:=l.moments.2.1
  have w:=l.wt.2
  have t : (2:ℤ) ∣ ev s (Y l) 1-1 ∧
      (2:ℤ) ∣ ev b (Y l) 0-aa d*ev b l.w 0+ev b l.p 0 := by
    cases j:d.α <;>simp only [Y,en,es,el,aa,bb,j,Bool.false_eq_true,if_true,if_false,mul_one,
      one_mul,zero_mul] at g ⊢ <;> omega
  cases j:d.α <;>simp only [aa,j,Bool.false_eq_true,if_true,if_false,one_mul,zero_mul] at t a ⊢ <;>omega
end Tail
end
end DiatomicCube

theorem stern_diatomic_shifted_boundary_pairing {n : ℕ} {d : DiatomicRay.Frame n}
    (l : DiatomicCube.Lift d) :
    let K := @DiatomicRep.form n (DiatomicRep.B 0)
    let A := @DiatomicRep.form n (DiatomicRep.A 0)
    let a : ℤ := if d.α then 1 else 0
    (4:ℤ) ∣ 2*K l.q (a • (d.f 2+l.w)-l.p)-K (d.f 2) l.w+a*A l.w l.w-2 := by
  exact DiatomicCube.Tail.boundary l
