import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicThreeBitRule
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBorderDiscriminant
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondBit
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondTest
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGapCenters
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Bit

/-!
# stern_diatomic_filtered_digit_value

Topic: elementary_number_theory   Node: f84aa6a2cd62

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A step toward excluding singularity in the first doubling of the three-term filter.

Let t(i) be the integer cast of the natural number obtained by dividing by two the sum of the three consecutive values s(i)+s(i+1)+s(i+2) of the diatomic sequence. Here division on natural numbers takes the floor. Let k,a,j be natural numbers such that k+1=2^a(2j+1). Let F be the determinant of the square integer matrix of size 8k+6 with entry t(i+l+4), and G the determinant of the square integer matrix of size 4k+3 with entry t(i+l+2), with rows i and columns l starting at zero. Then F+G² is congruent to 32(j+floor(j/2)+floor(j/4)+k)−16 modulo 64.
-/

namespace DiatomicValue
open DiatomicRep DiatomicBase DiatomicBorder LUMoment Matrix
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
variable {n : ℕ}
abbrev K (n : ℕ) := hankel b 2 n
abbrev test (p : Z (n+1)) (i : ℕ) := DiatomicSecond.ev b p (i+2)

lemma regular (k : ℕ) : ¬ (2:ℤ) ∣ (K (4*k+2)).det := by
  have e : (Int.castRingHom (ZMod 2)).mapMatrix (K (4*k+2)) =
      hankel DiatomicBinary.b 2 (4*k+2) := by
    ext i j
    simp [K,hankel,b,DiatomicLift.t,DiatomicBinary.b]
  change ¬ ((2:ℕ):ℤ) ∣ (K (4*k+2)).det
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod 2)) (K (4*k+2)).det ≠ 0
  rw [RingHom.map_det,e]
  exact DiatomicSecond.regular0 _ _ (by decide) (.inl (by omega))

lemma oddPow {x : ℤ} (hx : ¬ 2 ∣ x) (n : ℕ) : ¬ 2 ∣ x^n := by
  exact fun h => hx (Int.prime_two.dvd_of_dvd_pow h)

lemma parProd {x y : ℤ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) : ¬ 2 ∣ x*y :=
  fun h => (Int.prime_two.dvd_mul.mp h).elim hx hy

lemma oddSq {x : ℤ} (hx : ¬ 2 ∣ x) : (4:ℤ) ∣ x^2-1 := by
  have h : x=2*(x/2)+1 := by omega
  conv_rhs => rw [h];ring_nf
  omega

lemma correct (g : Fin n → ℤ) (hg : ∀ i, (4:ℤ) ∣ g i) :
    ∃ z : Z (n+1), z (Fin.last n)=0 ∧
      ∀ i : Fin n, test ((4:ℤ) • z) i.val= -(K n).det*g i := by
  choose y hy using hg
  let w:=(K n).adjugate *ᵥ y
  refine ⟨pad (-w),by simp [pad],?_⟩
  intro i
  have e : K n *ᵥ w=(K n).det • y := by
    unfold w
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have h:=congrFun e i
  simp only [K,mulVec,dotProduct,hankel,Pi.smul_apply,smul_eq_mul] at h
  rw [test,DiatomicSecond.ev,Fin.sum_univ_castSucc,hy]
  simp only [Pi.smul_apply,smul_eq_mul,pad,Fin.lastCases_castSucc,Fin.lastCases_last,
    mul_zero,add_zero,Pi.neg_apply,Fin.val_castSucc,show ∀ j : ℕ,j+(i.val+2)=i.val+j+2 by intro;omega]
  simp only [mul_neg,←mul_assoc,Finset.sum_neg_distrib]
  simp only [show ∀ x y : ℤ,x*4*y=4*(x*y) by intros;ring,←Finset.mul_sum]
  rw [h]
  unfold K
  ring

lemma evLin (x y : Z (n+1)) (a : ℤ) (i : ℕ) :
    test (a • x+y) i=a*test x i+test y i := by
  simp only [test,DiatomicSecond.ev,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evS (x : Z (n+1)) (a : ℤ) (i : ℕ) :
    test (a • x) i=a*test x i := by
  simpa [test,DiatomicSecond.ev] using evLin x 0 a i

def full (p w : Z (n+1)) :=
  (∀ i : Fin n, test p i.val=0) ∧ (∀ i : Fin n, test w i.val+test p (i.val+1)=0)

lemma lift (x : Z (n+1)) (hx : ready x) :
    ∃ z w : Z (n+1), z (Fin.last n)=0 ∧
      full ((K n).det^2 • x+(4:ℤ) • z) ((4:ℤ) • w) := by
  obtain ⟨r,hr,e⟩:=correct (fun i : Fin n=>test x i.val) (fun i=>hx i.castSucc)
  let y:=(K n).det • x+(4:ℤ) • r
  have hy : ∀ i : Fin n,test y i.val=0 := by
    intro i
    unfold y; rw [evLin,e];ring
  have h (i : Fin n) : (4:ℤ) ∣ test y (i.val+1) := by
    unfold y
    rw [evLin,evS]
    exact dvd_add (dvd_mul_of_dvd_right (hx i.succ) _) (dvd_mul_right _ _)
  obtain ⟨w,_,f⟩:=correct (fun i : Fin n => test y (i.val+1)) h
  refine ⟨(K n).det • r,w,by simp [hr],?_⟩
  have ey : (K n).det^2 • x+(4:ℤ) • (K n).det • r=(K n).det • y := by
    rw [sq,mul_smul,smul_comm (4:ℤ),show y=(K n).det • x+(4:ℤ) • r from rfl,smul_add]
  rw [ey]
  constructor
  · intro i;rw [evS,hy,mul_zero]
  intro i
  rw [f,evS];ring

lemma dotLast (p w : Z (n+1)) (hp : full p w) :
    p (Fin.last n)^2*(K (n+1)).det=(K n).det*form (B 2) p p := by
  have e : (K (n+1)) *ᵥ p=fun i => test p i.val := by
    funext i
    simp only [mulVec,dotProduct,K,hankel,test,DiatomicSecond.ev,
      show ∀ j : ℕ,j+(i.val+2)=i.val+j+2 by intro;omega]
  have g:=congrArg (fun t=>((K (n+1)).adjugate *ᵥ t) (Fin.last n)) e
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    mulVec,dotProduct,Fin.sum_univ_castSucc] at g
  have co : (K (n+1)).adjugate (Fin.last n) (Fin.last n)=(K n).det := by
    rw [adjugate_fin_succ_eq_det_submatrix,Fin.val_last,←two_mul,pow_mul]
    simp only [neg_sq,one_pow,one_mul,Fin.succAbove_last]
    rfl
  simp only [co,Fin.val_castSucc,hp.1,mul_zero,Finset.sum_const_zero,zero_add] at g
  have e' : form (B 2) p p=test p (Fin.last n).val*p (Fin.last n) := by
    unfold B
    rw [formE,Fin.sum_univ_castSucc]
    change (∑ i : Fin n,test p i.val*p i.castSucc)+_=_
    simp only [hp.1,zero_mul,Finset.sum_const_zero,zero_add]
  rw [e']
  linear_combination p (Fin.last n)*g

lemma detBoth (n : ℕ) (he : Even n) (p w : Z (n+1)) (hp : full p w) :
    p (Fin.last n)^4*((hankel b 4 (2*(n+1))).det+(K (n+1)).det^2) =
    (K n).det^2*((DiatomicCompression.small 2 p w).det+(form (B 2) p p)^2) := by
  have e:=stern_diatomic_filtered_border_discriminant 2 n 0 p w
    (fun i=>by change (0:ℤ) ∣ test p i.val; rw [hp.1]) (fun i=>by
      change (0:ℤ) ∣ test w i.val+test p (i.val+1)
      rw [hp.2])
  rw [Nat.cast_zero,zero_dvd_iff,sub_eq_zero,he.neg_one_pow,one_mul] at e
  rw [mul_add,mul_add ((K n).det^2)]
  congr 1
  have h:=congrArg (fun z : ℤ=>z^2) (dotLast p w hp)
  simpa only [mul_pow,←pow_mul] using h

lemma tri (p w : Z (n+1)) (hp : ready p)
    (he : ∀ i,(2:ℤ) ∣ DiatomicSecond.ev DiatomicLift.s p i)
    (ha : (8:ℤ) ∣ form (A 2) p p-4) (hr : (8:ℤ) ∣ C p p) :
    (64:ℤ) ∣ (DiatomicCompression.small 2 p ((4:ℤ) • w)).det + form (B 2) p p^2 -
      (4*(C p p+2*form (B 2) p p)-16) := by
  let a : Plane (n+1) := (p,0)
  let q : Plane (n+1) := raw p (-1) 1
  let z : Plane (n+1) := (w,0)
  let t := (4:ℤ) • z+q
  let S := DiatomicCompression.small 2 p ((4:ℤ) • w)
  have e0 : DiatomicCompression.vectors p ((4:ℤ) • w) 0=a := rfl
  have e1 : DiatomicCompression.vectors p ((4:ℤ) • w) 1=t := by
    change ((4:ℤ) • w-p,p)=t
    simp [t,z,q,raw,sub_eq_add_neg]
  have det : S.det = F a a*F t t-F a t^2 := by
    rw [det_fin_two]
    simp only [S,DiatomicCompression.small,Matrix.of_apply,e0,e1]
    change F a a*F t t-F a t*F t a=_
    rw [fSymm t a,sq]
  have aa : F a a=C p p := by
    simp only [a,split,C]
    simp [form]
  have aq : F a q=form (B 2) p p-form (A 2) p p := by
    have l (g : ℕ → ℤ) : form g p (-p) = -form g p p := by simp [form,Finset.sum_neg_distrib]
    have z0 (g : ℕ → ℤ) (y : Z (n+1)) : form g 0 y=0 := by simp [form]
    simp only [a,q,raw,split,C,neg_smul,one_smul,l,z0]
    ring
  have az : (2:ℤ) ∣ F a z := by simpa [raw,a] using rawWeak p hp he 1 0 z
  have at' : (8:ℤ) ∣ F a t-(form (B 2) p p+4) := by
    unfold t
    rw [fSymm,fAdd,fMul,fSymm z,fSymm q,aq]
    omega
  have qq : F q q= form (A 2) p p-C p p := by
    rw [show q=raw p (-1) 1 from rfl,rawEq,C]
    ring
  have tt : (8:ℤ) ∣ F t t-4 := by
    have add (x : Plane (n+1)) : F x t=4*F z x+F q x := by
      rw [fSymm];unfold t;rw [fAdd,fMul]
    rw [add,add,add,fSymm z q,qq]
    omega
  have h4:=bt p hp p
  rw [det,aa]
  obtain ⟨i,hi⟩:=hr
  obtain ⟨j,hj⟩:=tt
  obtain ⟨l,hl⟩:=at'
  obtain ⟨r,hh⟩:=h4
  rw [hi,show F t t=8*j+4 by omega,show F a t=8*l+(4*r+4) by omega,hh]
  ring_nf
  omega

lemma carry (x z : Z (n+1)) (hx : ready x)
    (he : ∀ i,(2:ℤ) ∣ DiatomicSecond.ev DiatomicLift.s x i)
    (ha : (8:ℤ) ∣ form (A 2) x x-4) (d : ℤ) (hd : ¬ 2 ∣ d) :
    let p := d • x + (4:ℤ) • z
    ready p ∧ (∀ i,(2:ℤ) ∣ DiatomicSecond.ev DiatomicLift.s p i) ∧
      (8:ℤ) ∣ form (A 2) p p-4 := by
  have lin (g : ℕ → ℤ) (i : ℕ) :
      DiatomicSecond.ev g (d • x+(4:ℤ) • z) i =
      d*DiatomicSecond.ev g x i+4*DiatomicSecond.ev g z i := by
    simp only [DiatomicSecond.ev,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  refine ⟨fun i=>?_,fun i=>?_,?_⟩
  · rw [lin]
    exact dvd_add (dvd_mul_of_dvd_right (hx i) _) (dvd_mul_right _ _)
  · rw [lin]
    exact dvd_add (dvd_mul_of_dvd_right (he i) _) (by omega)
  have l (v : Z (n+1)) : form (A 2) (d • x+(4:ℤ) • z) v =
      d*form (A 2) x v+4*form (A 2) z v := by
    simp only [form,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,add_mul,Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [l,DiatomicRep.symm _ x,l,DiatomicRep.symm _ z (d • x+(4:ℤ) • z),l,DiatomicRep.symm _ z x]
  obtain ⟨i,hi⟩:=ha
  rw [show form (A 2) x x=8*i+4 by omega]
  have e:=oddSq hd
  ring_nf
  omega

lemma reduce (a d x y t : ℤ) (ha : ¬ 2 ∣ a) (hd : ¬ 2 ∣ d)
    (h : a^4*x=d^2*y) (e : (64:ℤ) ∣ y-(32*t-16)) : (64:ℤ) ∣ x-(32*t-16) := by
  have f : (4:ℤ) ∣ d^2-a^4 := by
    have t:=oddSq (oddPow ha 2)
    rw [←pow_mul,show (2:ℕ)*2=4 from rfl] at t
    have s:=oddSq hd
    omega
  have aux : (64:ℤ) ∣ a^4*(x-(32*t-16)) := by
    rw [mul_sub,h,show d^2*y-a^4*(32*t-16)=d^2*(y-(32*t-16))+(d^2-a^4)*(16*(2*t-1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right e _) (mul_dvd_mul f (dvd_mul_right 16 _))
  have co : IsCoprime (2:ℤ) (a^4) := Int.prime_two.coprime_iff_not_dvd.mpr (oddPow ha 4)
  exact (show IsCoprime (64:ℤ) (a^4) from co.pow_left (m:=6)).dvd_of_dvd_mul_left aux

lemma final (k : ℕ) (u v : List ℕ) (h : DiatomicPair.Pair k u v)
    (t : ℤ) (e : (16:ℤ) ∣ DiatomicQuarter.residue v + DiatomicPhase.bit u v-8*t) :
    (64:ℤ) ∣ (hankel b 4 (8*k+6)).det + (K (4*k+3)).det^2 - (32*t-16) := by
  have hD:=regular k
  obtain ⟨x,ho,hx,he,ha,_⟩:=stern_diatomic_filtered_scaled_kernel k
  obtain ⟨z,w,hz,hf⟩:=lift x hx
  let p := (K (4*k+2)).det^2 • x+(4:ℤ) • z
  have op : ¬(2:ℤ) ∣ p (Fin.last (4*k+2)) := by
    simpa [p,hz] using parProd (oddPow hD 2) ho
  have hz' : (8:ℤ) ∣ form (A 2) x x-4 := by rw [formDot];exact ha
  obtain ⟨hp,hep,hap⟩:=carry x z hx he hz' _ (oddPow hD 2)
  have u1 : (16:ℤ) ∣ DiatomicQuarter.residue v-2*form (B 2) p p := by
    rw [formDot]
    exact DiatomicQuarter.paramExact h rfl p ⟨_,op⟩ hp
  have u2 : (16:ℤ) ∣ DiatomicPhase.bit u v-C p p := by
    rw [C,formDot,formDot]
    exact DiatomicPhase.bitTail h rfl p ⟨_,op⟩ hp
  have h8 : (8:ℤ) ∣ C p p := by have:=DiatomicQuarter.always h;omega
  have t1:=tri p w hp hep hap h8
  rw [show 8*k+6=2*(4*k+2+1) by omega]
  exact reduce _ _ _ _ _ op hD (detBoth _ ⟨2*k+1,by omega⟩ p _ hf) (by omega)

end
end DiatomicValue

theorem stern_diatomic_filtered_digit_value (k a j : ℕ) (e : k+1=2^a*(2*j+1)) :
    (64:ℤ) ∣ (Matrix.of (fun i l : Fin (8*k+6) => (((sternDiatomic (i.val+l.val+4)+
        sternDiatomic (i.val+l.val+5)+sternDiatomic (i.val+l.val+6))/2 : ℕ) : ℤ))).det +
      (Matrix.of (fun i l : Fin (4*k+3) => (((sternDiatomic (i.val+l.val+2)+
        sternDiatomic (i.val+l.val+3)+sternDiatomic (i.val+l.val+4))/2 : ℕ) : ℤ))).det^2 -
      (32*((j:ℤ)+↑(j/2)+↑(j/4)+k)-16) := by
  obtain ⟨u,v,p,t⟩:=DiatomicDigits.attain k
  have h:=DiatomicDigits.result t
  rw [DiatomicDigits.trailing _ _ _ e] at h
  exact DiatomicValue.final k u v p _ (by omega)
