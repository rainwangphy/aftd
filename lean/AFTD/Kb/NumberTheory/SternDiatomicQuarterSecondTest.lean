import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGapCenters
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFourCoordinateTransfer
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_quarter_second_test

Topic: elementary_number_theory   Node: ecbb1eee9793

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A step toward excluding singularity in the first doubling of the three-term filter.

Let s be the diatomic sequence and let b(i) be half the sum of three consecutive terms starting at i. For any natural k put m=4k+3. Suppose p is an integer vector of length m with odd last coordinate. The Hankel matrix on b at shift two of size m sends p to a vector divisible by four, and every row (s(i+j)) for j from zero to m−1 has even pairing with p. Write A and D for the quadratic values at p of the order-m Hankel matrices on s at shifts two and three. If A is four modulo eight and A+D is eight modulo sixteen, then the rational matrix of size 8k+6 with zero-based entry s(i+j+4)+s(i+j+5)+s(i+j+6) has nonzero determinant.
-/

namespace DiatomicBorder
open DiatomicRep DiatomicBase
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {n : ℕ}

abbrev Plane (n : ℕ) := Z n × Z n
def F (x y : Plane n) := form (B 4) (zip x.1 x.2) (zip y.1 y.2)
def C (z w : Z n) := form (A 2) z w + form (A 3) z w
def rise (y : Z n) : Z (n+1) := Fin.cons 0 y
def plus (y : Z n) := pad y + rise y
def lower (y : Z n) : Plane (n+1) := (-plus y,pad y)
def flat (x : Plane n) : Plane (n+1) := (pad x.1,pad x.2)
def join (x : Plane n) := pad x.1 + plus x.2
def raw (p : Z n) (r l : ℤ) : Plane n := (r • p,l • p)

lemma split (x y : Plane n) :
    F x y = C x.1 y.1 + (form (B 2) x.1 y.2 + form (A 3) x.1 y.2) +
      (form (B 2) x.2 y.1 + form (A 3) x.2 y.1 +
       (form (B 2) x.2 y.2 + form (B 2) x.2 y.2 - form (A 2) x.2 y.2)) :=
  (blocks 2 _ _ _ _).2.2
lemma fSymm (x y : Plane n) : F x y=F y x := DiatomicRep.symm _ _ _
lemma fAdd (x y z : Plane n) : F (x+y) z=F x z+F y z := by
  have eq : zip (x+y).1 (x+y).2=zip x.1 x.2+zip y.1 y.2 := by
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
    cases j <;> simp [zip]
  simp only [F,eq,form,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
lemma fMul (x z : Plane n) (r : ℤ) : F (r • x) z=r*F x z := by
  have eq : zip (r • x).1 (r • x).2=r • zip x.1 x.2 := by
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
    cases j <;> simp [zip]
  simp only [F,eq,form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma fPad (x y : Plane n) : F (flat x) (flat y)=F x y := by
  simp only [split,flat,C,formPad]

lemma plusR (g : ℕ → ℤ) (x : Z (n+1)) (v : Z n) :
    form g x (plus v) = form g x (pad v)+form (fun i=>g (i+1)) x (pad v) := by
  have e : form g x (rise v) = form (fun i=>g (i+1)) x (pad v) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f:=fun j => g (i.val+j.val+1)*x i*pad v j)]
    simp [rise,pad,Nat.add_assoc]
  rw [←e]
  simp only [form,plus,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma plusL (g : ℕ → ℤ) (x : Z (n+1)) (v : Z n) :
    form g (plus v) x = form g (pad v) x+form (fun i=>g (i+1)) (pad v) x := by
  rw [DiatomicRep.symm,plusR,DiatomicRep.symm _ x,DiatomicRep.symm _ x]

lemma abc (x y : Z n) : form (A 2) x y + form (A 3) x y + form (A 4) x y =
    2*form (B 2) x y := by
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  unfold A B
  have h:=DiatomicLift.two (i.val+j.val+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  linear_combination (x i*y j)*h

lemma shear (x : Plane (n+1)) (v : Z n) :
    F x (lower v) = -form (B 2) x.1 (pad v)-form (B 2) x.2 (plus v) := by
  have neg (g : ℕ → ℤ) (z w : Z (n+1)) : form g z (-w) = -form g z w := by
    simp [form,Finset.sum_neg_distrib]
  have h2 : (fun i => A 2 (i+1))=A 3 := by funext i; simp [A,Nat.add_assoc]
  have h3 : (fun i => A 3 (i+1))=A 4 := by funext i; simp [A,Nat.add_assoc]
  simp only [split,C,lower,neg,plusR,h2,h3]
  linear_combination -abc x.1 (pad v) - abc x.2 (pad v)

lemma shearFlat (x : Plane n) (v : Z n) :
    F (flat x) (lower v) = -form (B 2) (join x) (pad v) := by
  have e (g : ℕ → ℤ) (z w u : Z (n+1)) :
      form g (z+w) u = form g z u+form g w u := by
    simp only [form,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  rw [shear,join,e,plusL]
  simp only [flat,plusR]
  ring

lemma shearValue (x : Plane n) :
    F x x = C (join x) (join x)-2*form (B 2) (join x) (pad x.2) := by
  let d : Plane (n+1):=(join x,0)
  have e : flat x=d+lower x.2 := by
    ext <;> simp [flat,d,join,lower]
  have a : F d d=C (join x) (join x) := by
    rw [split]
    simp [d,form]
  have b : F d (lower x.2)= -form (B 2) (join x) (pad x.2) := by
    rw [shear]
    simp [d,form]
  rw [←fPad,e,fAdd,←e,fSymm (lower _),shearFlat,fSymm d,e,fAdd,fSymm (lower _),a,b]
  ring

lemma rawEq (p : Z n) (r l : ℤ) :
    F (raw p r l) (raw p r l)=r^2*C p p + 2*r*l*(form (B 2) p p+form (A 3) p p) +
      l^2*(2*form (B 2) p p-form (A 2) p p) := by
  have m (g : ℕ → ℤ) (i j : ℤ) : form g (i • p) (j • p)=i*j*form g p p := by
    simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [split,C,raw,m]
  ring

lemma rawWeak (p : Z (n+1)) (hp : ready p) (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (r l : ℤ) (y : Plane (n+1)) : (2:ℤ) ∣ F (raw p r l) y := by
  have m (g : ℕ → ℤ) (x : Z (n+1)) (i : ℤ) : form g (i • p) x=i*form g p x := by
    simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have a (h : ℕ) (x : Z (n+1)) : (2:ℤ) ∣ form (A h) p x := by
    unfold A
    rw [formE]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (he _) _
  have d (x : Z (n+1)) : (2:ℤ) ∣ form (B 2) p x := dvd_trans (by decide : (2:ℤ) ∣ 4) (bt p hp x)
  simp only [split,C,raw,m]
  repeat' first | apply dvd_add | apply dvd_sub | apply dvd_neg.mpr | apply dvd_mul_of_dvd_right | apply a | apply d

lemma rawStrong (p : Z (n+1)) (hp : ready p) (r l : ℤ) (v : Z n) :
    (4:ℤ) ∣ F (raw p r l) (lower v) := by
  have m (x : Z (n+1)) (i : ℤ) : form (B 2) (i • p) x=i*form (B 2) p x := by
    simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [shear]
  simp only [raw,m]
  exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right (bt p hp _) _))
    (dvd_mul_of_dvd_right (bt p hp _) _)

lemma clear (hr : DiatomicSecond.regular 2 n) (p : Z (n+1))
    (ho : ¬(2:ℤ) ∣ p (Fin.last n)) (hp : ready p) (hc : (4:ℤ) ∣ C p p)
    (z : Z (n+1)) (hz : ∀ v : Z n, (2:ℤ) ∣ form (B 2) z (pad v)) :
    (4:ℤ) ∣ C z z := by
  let r := z (Fin.last n)
  let f := z-r • p
  have ht : (2:ℤ) ∣ f (Fin.last n) := by
    have h : (2:ℤ) ∣ 1-p (Fin.last n) := by omega
    have e : f (Fin.last n)=r*(1-p (Fin.last n)) := by simp [f,r];ring
    rw [e]
    exact dvd_mul_of_dvd_right h _
  have h (v : Z n) : (2:ℤ) ∣ form (B 2) f (pad v) := by
    have e : form (B 2) f (pad v)=form (B 2) z (pad v)-r*form (B 2) p (pad v) := by
      simp only [form,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
        ←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact dvd_sub (hz v) (dvd_mul_of_dvd_right (dvd_trans (by decide : (2:ℤ) ∣ 4) (bt p hp _)) _)
  let g : Z n := fun i => f i.castSucc
  have hg : ∀ i, (2:ℤ) ∣ g i := by
    apply clean (r:=0) hr
    intro v
    rw [DiatomicResponse.ip0]
    apply DiatomicLift.residue_zero
    rw [←formPad]
    have e : (2:ℤ) ∣ form (B 2) f (pad v)-form (B 2) (pad g) (pad v) := by
      rw [form,form,←Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      rw [←Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      rw [←sub_mul,←mul_sub]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [pad,g,ht]
    have := h v
    omega
  have hAll : ∀ i, (2:ℤ) ∣ f i := fun i => Fin.lastCases ht (fun j => hg j) i
  choose w hw using hAll
  have e : z=r • p+2 • w := by
    funext i
    have d:=hw i
    simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at d
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,two_smul]
    omega
  have a (i : ℕ) : form (A i) (r • p) (r • p)=r^2*form (A i) p p := by
    simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have b := dvd_mul_of_dvd_right hc (r^2)
  unfold C at b ⊢
  rw [e,formDot,formDot,DiatomicSecond.expand,DiatomicSecond.expand,←formDot,←formDot (A 3) (r • p) (r • p),a,a]
  rw [mul_add] at b
  omega

lemma vanishPad (hr : DiatomicSecond.regular 2 n) (p : Z (n+1))
    (ho : ¬(2:ℤ) ∣ p (Fin.last n)) (hp : ready p) (hc : (4:ℤ) ∣ C p p)
    (x : Plane n) (hx : ∀ v, (2:ℤ) ∣ F (flat x) (lower v)) :
    (4:ℤ) ∣ F (flat x) (flat x) := by
  have hz (v : Z n) : (2:ℤ) ∣ form (B 2) (join x) (pad v) := by
    simpa only [shearFlat,dvd_neg] using hx v
  have d := clear hr p ho hp hc _ hz
  have e := hz x.2
  rw [fPad,shearValue]
  omega

lemma evenFlat (hd : DiatomicSecond.regular 4 (2*n)) (x : Plane n)
    (hx : ∀ y, (2:ℤ) ∣ F (flat x) (flat y)) :
    ∃ z : Plane n, flat x=(2:ℤ) • flat z := by
  have h : ∀ i, (2:ℤ) ∣ zip x.1 x.2 i := by
    apply clean (r:=0) hd
    intro y
    rw [DiatomicResponse.ip0]
    let u : Plane n := (fun j => y (DiatomicBlocks.perm n (.inl j)),
                        fun j => y (DiatomicBlocks.perm n (.inr j)))
    have e : y=zip u.1 u.2 := by
      funext i
      obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
      cases j <;> simp [zip,u]
    rw [e]
    apply DiatomicLift.residue_zero
    simpa only [fPad,F] using (show (2:ℤ) ∣ F x u by rw [←fPad];exact hx u)
  have hl (i : Fin n) : (2:ℤ) ∣ x.1 i := by simpa [zip] using h (DiatomicBlocks.perm n (.inl i))
  have hr (i : Fin n) : (2:ℤ) ∣ x.2 i := by simpa [zip] using h (DiatomicBlocks.perm n (.inr i))
  choose a ha using hl
  choose b hb using hr
  refine ⟨(a,b),Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [flat,pad,ha]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [flat,pad,hb]

lemma reduce16 (hr : DiatomicSecond.regular 2 n) (hd : DiatomicSecond.regular 4 (2*n))
    (p : Z (n+1)) (ho : ¬(2:ℤ) ∣ p (Fin.last n)) (hp : ready p)
    (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i) (hc : (4:ℤ) ∣ C p p)
    (x : Plane n) (r l : ℤ)
    (hx : ∀ y, F (flat x + raw p r l) y=0) :
    (16:ℤ) ∣ F (raw p r l) (raw p r l) := by
  obtain ⟨z,hz⟩:=evenFlat hd x (by
    intro y
    have e:=hx (flat y)
    rw [fAdd] at e
    have := rawWeak p hp he r l (flat y)
    omega)
  have h : (4:ℤ) ∣ F (flat z) (flat z) := by
    apply vanishPad hr p ho hp hc
    intro v
    have e:=hx (lower v)
    rw [fAdd,hz,fMul] at e
    have :=rawStrong p hp r l v
    omega
  have a:=hx (raw p r l)
  have d:=hx (flat x)
  rw [fAdd] at a d
  rw [fSymm (raw _ _ _) (flat _)] at d
  have e : F (flat x) (flat x)=4*F (flat z) (flat z) := by
    rw [hz,fMul,fSymm,fMul]
    ring
  omega

lemma arithmetic (a d b r l : ℤ) (ha : (8:ℤ) ∣ a-4) (hb : (4:ℤ) ∣ b)
    (hc : (16:ℤ) ∣ a+d-8)
    (h : (16:ℤ) ∣ r^2*(a+d)+2*r*l*(b+d)+l^2*(2*b-a)) :
    (2:ℤ) ∣ r ∧ (2:ℤ) ∣ l := by
  have h2 : (8:ℤ) ∣ l^2*4 := by
    have h₁ := dvd_mul_of_dvd_right (show (8:ℤ) ∣ a+d by omega) (r^2)
    have h₂ := dvd_mul_of_dvd_right (show (8:ℤ) ∣ 2*(b+d) by omega) (r*l)
    have h₃ := dvd_mul_of_dvd_right (show (8:ℤ) ∣ 2*b-a-4 by omega) (l^2)
    rw [show r*l*(2*(b+d))=2*r*l*(b+d) by ring] at h₂
    rw [mul_sub (l^2) _ 4] at h₃
    omega
  have sq (x : ℤ) (h : (2:ℤ) ∣ x^2) : (2:ℤ) ∣ x := (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow h
  have hl := sq l (by omega)
  obtain ⟨t,rfl⟩:=hl
  have h₁ := dvd_mul_of_dvd_right hc (r^2)
  have h₂ := dvd_mul_of_dvd_right (show (16:ℤ) ∣ 4*(b+d) by omega) (r*t)
  have h₃ := dvd_mul_of_dvd_right (show (16:ℤ) ∣ 4*(2*b-a) by omega) (t^2)
  rw [mul_sub (r^2) _ 8] at h₁
  rw [show r*t*(4*(b+d))=2*r*(2*t)*(b+d) by ring] at h₂
  rw [show t^2*(4*(2*b-a))=(2*t)^2*(2*b-a) by ring] at h₃
  exact ⟨sq r (by omega),dvd_mul_right _ _⟩

lemma main (hr : DiatomicSecond.regular 2 n) (hd : DiatomicSecond.regular 4 (2*n))
    (p : Z (n+1)) (ho : ¬(2:ℤ) ∣ p (Fin.last n)) (hp : ready p)
    (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (ha : (8:ℤ) ∣ form (A 2) p p-4) (hc : (16:ℤ) ∣ C p p-8) :
    (LUMoment.hankel b 4 (2*(n+1))).det≠0 := by
  intro hz
  obtain ⟨z,⟨j,hj⟩,hz⟩:=DiatomicLift.primitive_kernel hz
  let w : Plane (n+1) := (fun i => z (DiatomicBlocks.perm _ (.inl i)),
                           fun i => z (DiatomicBlocks.perm _ (.inr i)))
  have ez : z=zip w.1 w.2 := by
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm (n+1)).surjective i
    cases j <;> simp [zip,w]
  have h (y : Plane (n+1)) : F w y=0 := by
    rw [F,←ez,formDot]
    apply Finset.sum_eq_zero
    intro i _
    have hi:=congrFun hz i
    change (∑ l, b (i.val+l.val+4)*z l)=0 at hi
    have e : DiatomicSecond.ev (B 4) z i.val=0 := by
      rw [←hi]
      apply Finset.sum_congr rfl
      intro l _
      rw [B,Nat.add_comm l.val]
    rw [e,zero_mul]
  let t:=p (Fin.last n)
  let r:=w.1 (Fin.last n)
  let l:=w.2 (Fin.last n)
  let x : Plane n := (fun i => t*w.1 i.castSucc-r*p i.castSucc,
                       fun i => t*w.2 i.castSucc-l*p i.castSucc)
  have e : flat x+raw p r l=t • w := by
    refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_)) <;>
      refine Fin.lastCases ?_ (fun a => ?_) i <;>
      simp [flat,x,pad,raw,smul_eq_mul,t,r,l,mul_comm]
  have h0 (y : Plane (n+1)) : F (flat x+raw p r l) y=0 := by rw [e,fMul,h,mul_zero]
  have d := reduce16 hr hd p ho hp he (by omega) x r l h0
  rw [rawEq] at d
  obtain ⟨er,el⟩:=arithmetic _ _ _ _ _ ha (bt p hp p) hc d
  obtain ⟨y,hy⟩:=evenFlat hd x (by
    intro u
    have a:=h0 (flat u)
    rw [fAdd] at a
    have :=rawWeak p hp he r l (flat u)
    omega)
  rw [hy] at e
  have h1 (i : Fin (n+1)) : (2:ℤ) ∣ t*w.1 i := by
    have a:=congrFun (congrArg Prod.fst e) i
    change 2 * (flat y).1 i + r*p i = t*w.1 i at a
    rw [←a]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left er _)
  have h2 (i : Fin (n+1)) : (2:ℤ) ∣ t*w.2 i := by
    have a:=congrFun (congrArg Prod.snd e) i
    change 2 * (flat y).2 i + l*p i = t*w.2 i at a
    rw [←a]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left el _)
  have h3 : (2:ℤ) ∣ t*z j := by
    obtain ⟨u,rfl⟩:=(DiatomicBlocks.perm (n+1)).surjective j
    cases u with
    | inl i => exact h1 i
    | inr i => exact h2 i
  exact hj (((by norm_num : Prime (2:ℤ)).dvd_mul.mp h3).resolve_left ho)

end
end DiatomicBorder

theorem stern_diatomic_quarter_second_test (k : ℕ) (p : Fin (4*k+3) → ℤ)
    (ho : ¬ (2:ℤ) ∣ p (Fin.last (4*k+2)))
    (hp : ∀ i : Fin (4*k+3), (4:ℤ) ∣ DiatomicSecond.ev DiatomicLift.t p (i.val+2))
    (he : ∀ i : ℕ, (2:ℤ) ∣ DiatomicSecond.ev DiatomicLift.s p i)
    (ha : (8:ℤ) ∣ DiatomicSecond.dot (fun i => DiatomicLift.s (i+2)) p p - 4)
    (hc : (16:ℤ) ∣ DiatomicSecond.dot (fun i => DiatomicLift.s (i+2)) p p +
      DiatomicSecond.dot (fun i => DiatomicLift.s (i+3)) p p - 8) :
    (Matrix.of (fun i j : Fin (8*k+6) =>
      (sternDiatomic (i.val+j.val+4) : ℚ) + sternDiatomic (i.val+j.val+5) +
        sternDiatomic (i.val+j.val+6))).det ≠ 0 := by
  have hr : DiatomicSecond.regular 2 (4*k+2) :=
    DiatomicSecond.regular0 _ _ (by decide) (.inl (by omega))
  have hd : DiatomicSecond.regular 4 (2*(4*k+2)) :=
    DiatomicBinary.regularG 1 (k+1) (by omega) _ _ (by decide) (.inl (by omega))
  rw [show 8*k+6=2*(4*k+2+1) by omega]
  exact DiatomicHalf.transfer _ _ (DiatomicBorder.main hr hd p ho hp he
    (by rw [DiatomicRep.formDot];exact ha)
    (by rw [DiatomicBorder.C,DiatomicRep.formDot,DiatomicRep.formDot];exact hc))
