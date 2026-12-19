import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicFourCoordinateTransfer
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_gap_centers

Topic: elementary_number_theory   Node: ab22502dae09

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For every natural k and a, the integer Hankel matrix on half of three consecutive diatomic values has nonzero determinant at shift 2^(a+3) and order 2^(a+2)(4k+3).
-/

namespace DiatomicBase
open DiatomicResponse DiatomicRep LUMoment
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800
set_option linter.unusedSimpArgs false
variable {n : ℕ}

def base (n : ℕ) (w : V) (l : F) : Board (Z n × ℤ) where
  P x := profile 0 x.1 + (x.2:F) • w
  B x y := (form (B 2) x.1 y.1:F) + l*(x.2:F)*(y.2:F)
  ok x := (∀ i, (2:ℤ) ∣ x.1 i) ∧ (2:ℤ) ∣ x.2
  zero := (0,0)
  p0 := by simp [iz]
  b0 _ := by simp [form]

lemma read {x : Z n × ℤ} {u w : V} {l : F} (h : Sol (base n w l) x u) :
    Test 2 0 x.1 u ∧ ip w u=l*(x.2:F) := by
  constructor
  · intro y
    simpa [base] using h (y,0)
  rw [ipcomm]
  simpa [base,iz,form] using (h (0,1)).symm

lemma indep (w : V) (hw : ip w w=1) (r s : F)
    (he : r • E w+s • w=0) : r=0 ∧ s=0 := by
  have hn : w≠0 := by intro h; rw [h,ip0] at hw; exact zero_ne_one hw
  have h1 : E w≠0 := by
    intro h
    have e:=period w
    rw [h,E0,E0] at e
    exact hn e.symm
  have h2 : E w+w≠0 := by
    rw [←rot]
    intro h
    have e:=period w
    rw [h,E0] at e
    exact hn e.symm
  rcases bits r with rfl|rfl <;> rcases bits s with rfl|rfl <;> simp_all

lemma init (hr : DiatomicSecond.regular 2 n) (w : V) (hw : ip w w=1) (l : F) :
    ∃ d, Init (base n w l) w d l := by
  obtain ⟨d,hd⟩:=comm 0 hr
  refine ⟨d,?_⟩
  rintro ⟨⟨x,r⟩,y,s⟩ u h g
  obtain ⟨hx,er⟩:=read h
  obtain ⟨hy,es⟩:=read g
  have e : link (base n w l) ((x,r),(y,s))=rhs w d u r s := by
    change E (profile 0 x+(r:F) • w)+(profile 0 y+(s:F) • w)=_
    rw [ea,Esm,rhs,←hd x y u hx hy]
    abel
  rw [e]
  refine ⟨⟨r,s,er,es,rfl⟩,?_⟩
  intro hz h0
  subst u
  rw [E0] at hy
  have hn : (r:F) • E w+(s:F) • w=0 := by simpa only [rhs,show K 0=0 by rfl,smul_zero,zero_add] using hz
  obtain ⟨a,b⟩:=indep w hw _ _ hn
  exact ⟨⟨clean hr _ hx,DiatomicLift.even_of_zero a⟩,⟨clean hr _ hy,DiatomicLift.even_of_zero b⟩⟩


def pad (x : Z n) : Z (n+1) := Fin.lastCases 0 x
def transform (p : Z (n+1)) (x : Z n × ℤ) := (2:ℤ) • pad x.1 + x.2 • p

lemma covers (p : Z (n+1)) (v : Z (n+1)) :
    ∃ x, transform p x=(2*p (Fin.last n)) • v := by
  refine ⟨(fun i => p (Fin.last n)*v i.castSucc-v (Fin.last n)*p i.castSucc,2*v (Fin.last n)),?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [transform,pad,smul_eq_mul] <;> ring

lemma halves (p : Z (n+1)) (x : Z n × ℤ) (hx : ∀ i, (2:ℤ) ∣ x.1 i) (h : (2:ℤ) ∣ x.2) :
    ∃ y, transform p x = 2 • transform p y := by
  choose g hg using hx
  obtain ⟨r,hr⟩:=h
  refine ⟨(g,r),?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [transform,pad,smul_eq_mul,hr,hg,two_smul] <;> ring

lemma Sc4 (x : ℤ) : Sc (4*x) (x:F) := ⟨x,rfl,rfl⟩
lemma Sc8 {x : ℤ} (h : (8:ℤ) ∣ x) : Sc x 0 := by
  obtain ⟨y,rfl⟩:=h
  exact ⟨2*y,by ring,by rw [Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide,zero_mul]⟩
lemma same (x : ℤ) : ((x:F)*(x:F))=(x:F) := by
  generalize (x:F)=y
  rcases bits y with rfl|rfl <;> simp

lemma formPad (g : ℕ → ℤ) (x y : Z n) : form g (pad x) (pad y)=form g x y := by
  simp only [form,Fin.sum_univ_castSucc,pad,Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.val_castSucc,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]

lemma quad (g : ℕ → ℤ) (p : Z (n+1)) (x y : Z n × ℤ) :
    form g (transform p x) (transform p y)=4*form g x.1 y.1 +
      x.2*(2*form g p (pad y.1)) + y.2*(2*form g p (pad x.1)) +
      x.2*y.2*form g p p := by
  rw [←formPad g x.1 y.1,symm g p (pad x.1)]
  simp only [form,transform,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

def ready (p : Z (n+1)) :=
  ∀ i : Fin (n+1), (4:ℤ) ∣ DiatomicSecond.ev b p (i.val+2)

lemma formE (g : ℕ → ℤ) (h : ℕ) (p y : Z (n+1)) :
    form (fun j => g (j+h)) p y=∑ i, DiatomicSecond.ev g p (i.val+h)*y i := by
  rw [formDot]
  simp only [DiatomicSecond.dot,DiatomicSecond.ev,Nat.add_assoc]

lemma bt (p : Z (n+1)) (hp : ready p) (x : Z (n+1)) :
    (4:ℤ) ∣ form (B 2) p x := by
  unfold B
  rw [formE]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hp i) _

lemma scaledB (p : Z (n+1)) (hp : ready p) :
    ∃ l, ∀ x y, Sc (form (B 2) (transform p x) (transform p y)) ((base n 0 l).B x y) := by
  obtain ⟨z,hz⟩:=bt p hp p
  have e : Sc (form (B 2) p p) (z:F) := ⟨z,hz,rfl⟩
  have f (x : Z n) : Sc (2*form (B 2) p (pad x)) 0 := by
    apply Sc8
    exact (show (2:ℤ)*4 ∣ _ from mul_dvd_mul (dvd_refl _) (bt p hp _))
  refine ⟨z,fun x y => ?_⟩
  rw [quad]
  convert (((Sc4 _).add ((f _).mul x.2)).add ((f _).mul y.2)).add (e.mul (x.2*y.2)) using 1
  simp [base]
  ring

lemma evalRec (p : Z (n+1)) (i : ℕ) :
    DiatomicSecond.ev s p i + DiatomicSecond.ev s p (i+1) + DiatomicSecond.ev s p (i+2) =
    2 * DiatomicSecond.ev b p i := by
  simp only [DiatomicSecond.ev,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [←Nat.add_assoc]
  linear_combination (p j)*DiatomicLift.two (j.val+i)

lemma scalars (p : Z (n+1)) (hp : ready p)
    (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (h2 : (8:ℤ) ∣ form (A 2) p p - 4) (h3 : (4:ℤ) ∣ form (A 3) p p) :
    ∃ w, ip w w=1 ∧ Sc (form (A 2) p p) (ip w w) ∧ Sc (form (A 3) p p) (ip (E w) w) ∧
      ∀ i : ℕ, i ≤ n+1 → Sc (2*DiatomicSecond.ev s p (i+2)) (ip w (atm i)) := by
  obtain ⟨r,hr⟩:=he 2
  obtain ⟨t,ht⟩:=he 3
  obtain ⟨j,hj⟩:=h3
  let w : V:=((r,t),(1+(r:F)+j,(t:F)+j))
  have sq (y : F) : y*y=y := by rcases bits y with rfl|rfl <;> simp
  have a : ip w w=1 := by
    simp only [ip,w,DiatomicResponse.inner,sq]
    grind
  have c : ip (E w) w=(j:F) := by
    simp only [ip,w,DiatomicResponse.inner,E,e]
    have := sq (t:F)
    have := sq (j:F)
    grind
  refine ⟨w,a,?_,by rw [c];exact ⟨j,hj,rfl⟩,?_⟩
  · rw [a]
    obtain ⟨y,hy⟩:=h2
    exact ⟨1+2*y,by omega,by simp [show (2:F)=0 by decide]⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 =>
      rw [atm0]
      refine ⟨r,by rw [show (0:ℕ)+2=2 by rfl, hr]; ring,?_⟩
      simp [ip,DiatomicResponse.inner,w]
    | 1 =>
      rw [nextAt 0,atm0]
      refine ⟨t,by rw [show (1:ℕ)+2=3 by rfl, ht]; ring,?_⟩
      simp [ip,DiatomicResponse.inner,w,E,e]
    | i+2 =>
      have u:=ih i (by omega) (by omega)
      have v:=ih (i+1) (by omega) (by omega)
      have a:=evalRec p (i+2)
      have b0 : Sc (4*DiatomicSecond.ev b p (i+2)) 0 := by
        obtain ⟨q,hq⟩:=hp ⟨i,by omega⟩
        dsimp only at hq
        apply Sc8
        omega
      have tt:=b0.sub (u.add v)
      rw [show 4*DiatomicSecond.ev b p (i+2) - (2*DiatomicSecond.ev s p (i+2) +
        2*DiatomicSecond.ev s p (i+1+2))=2*DiatomicSecond.ev s p (i+2+2) by
          rw [show i+1+2=i+2+1 by omega];omega,zero_add] at tt
      rw [nextAt,nextAt,rot,ipr,add_comm (ip _ _)]
      rw [nextAt] at tt
      exact tt

lemma mixed (p : Z (n+1)) (w : V) (hc : ∀ i : ℕ, i ≤ n+1 →
    Sc (2*DiatomicSecond.ev s p (i+2)) (ip w (atm i))) (x : Z n) :
    Sc (2*form (A 2) p (pad x)) (ip w (profile 0 x)) ∧
    Sc (2*form (A 3) p (pad x)) (ip (E w) (profile 0 x)) := by
  have q (g : Fin n → ℤ) (y : V) (hs : ∀ i, Sc (2*g i) (ip y (atm i.val))) :
      Sc (2*∑ i,g i*x i) (ip y (profile 0 x)) := by
    choose u hu e using (fun i => show ∃ z : ℤ, 2*g i=4*z ∧ (z:F)=ip y (atm i.val) from hs i)
    refine ⟨∑ i, u i*x i,?_,?_⟩
    · simp only [Finset.mul_sum,← mul_assoc,hu]
    rw [iprof,Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Int.cast_mul,e,mul_comm,Nat.add_zero])
  constructor
  · unfold A
    rw [formE,Fin.sum_univ_castSucc]
    simp only [pad,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_castSucc,mul_zero,add_zero]
    exact q (fun i => DiatomicSecond.ev s p (i.val+2)) w fun i => hc _ (by omega)
  unfold A
  rw [formE,Fin.sum_univ_castSucc]
  simp only [pad,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_castSucc,mul_zero,add_zero]
  apply q (fun i => DiatomicSecond.ev s p (i.val+3))
  intro i
  have h:=hc (i.val+1) (by omega)
  rw [nextAt,ipE] at h
  exact h


lemma build (p : Z (n+1)) (hp : ready p)
    (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (h2 : (8:ℤ) ∣ form (A 2) p p - 4) (h3 : (4:ℤ) ∣ form (A 3) p p) :
    ∃ w l, ip w w=1 ∧ Model (base n w l) 2 (n+1) (2*p (Fin.last n)) (transform p) := by
  obtain ⟨w,hw,a,d,hc⟩:=scalars p hp he h2 h3
  obtain ⟨l,hl⟩:=scaledB p hp
  refine ⟨w,l,hw,covers p,fun x h => halves p x h.1 h.2,?_,?_,hl⟩
  · intro x y
    rw [quad]
    convert (((Sc4 (form (A 2) x.1 y.1)).add ((mixed p w hc y.1).1.mul x.2)).add
      ((mixed p w hc x.1).1.mul y.2)).add (a.mul (x.2*y.2)) using 1
    simp only [base,ipadd,ipr,ipm,ipm',Int.cast_mul,(formA 2 0 0 rfl _ _).1]
    rw [ipcomm (profile 0 x.1) w]
    ring
  intro x y
  rw [quad]
  convert (((Sc4 (form (A 3) x.1 y.1)).add ((mixed p w hc y.1).2.mul x.2)).add
      ((mixed p w hc x.1).2.mul y.2)).add (d.mul (x.2*y.2)) using 1
  simp only [base,ea,Esm,ipadd,ipr,ipm,ipm',Int.cast_mul,show 2+1=3 by rfl,(formA 2 0 0 rfl _ _).2]
  rw [ipcomm (E (profile 0 x.1)) w,ipE]
  ring

lemma middle (k a : ℕ) (p : Z (4*k+3)) (ho : ¬(2:ℤ) ∣ p (Fin.last (4*k+2)))
    (hp : ready p) (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (h2 : (8:ℤ) ∣ DiatomicSecond.dot (A 2) p p - 4)
    (h3 : (4:ℤ) ∣ DiatomicSecond.dot (A 3) p p) :
    (hankel b (2^(a+3)) (2^(a+2)*(4*k+3))).det≠0 := by
  obtain ⟨w,l,hw,m⟩:=build p hp he (by rw [formDot];exact h2) (by rw [formDot];exact h3)
  have hr : DiatomicSecond.regular 2 (4*k+2) :=
    DiatomicSecond.regular0 _ _ (by decide) (.inl (by omega))
  obtain ⟨d,h⟩:=init hr w hw l
  have hz : p (Fin.last (4*k+2))≠0 := fun e => ho (e.symm ▸ dvd_zero _)
  rw [show a+3=a+2+1 by omega,pow_succ]
  exact m.nonzero (mul_ne_zero (by decide) hz) _ (sound _ h hw a)

end
end DiatomicBase

theorem stern_diatomic_filtered_gap_centers (k a : ℕ) :
    (LUMoment.hankel (fun j => (DiatomicBinary.half j : ℤ)) (2^(a+3))
      (2^(a+2)*(4*k+3))).det≠0 := by
  obtain ⟨p,ho,hp,he,h2,h3⟩:=stern_diatomic_filtered_scaled_kernel k
  exact DiatomicBase.middle k a p ho hp he h2 h3
