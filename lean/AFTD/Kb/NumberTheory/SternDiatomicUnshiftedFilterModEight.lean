import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicFilteredEvenDiscriminant
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support

/-!
# stern_diatomic_unshifted_filter_mod_eight

Topic: elementary_number_theory   Node: de4d4281438e

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

At every positive multiple of sixteen, the unshifted integer Hankel determinant on the floor of half the sum of three consecutive diatomic values is five modulo eight.
-/

namespace DiatomicEight
open Matrix DiatomicRep DiatomicRay LUMoment
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3400
variable {n : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def van (x : Z n) := ∀ i, (2:ℤ) ∣ x i

lemma oddIf (M : Sq n) (h : ∀ x, van (M *ᵥ x) → van x) : ¬(2:ℤ) ∣ M.det := by
  intro e
  have z : ((Int.castRingHom (ZMod 2)).mapMatrix M).det=0 := by
    rw [←RingHom.map_det]
    exact DiatomicLift.residue_zero e
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr z
  let x : Z n:=fun i=>v i |>.val
  have t : van (M *ᵥ x) := by
    intro i
    apply DiatomicLift.even_of_zero
    simpa [mulVec,dotProduct,x] using congrFun he i
  apply hv
  funext i
  simpa [x] using DiatomicLift.residue_zero (h x t i)

lemma replace (M : Sq n) (i : Fin n) (y x : Z n) :
    M.updateCol i y *ᵥ x=M *ᵥ (x-Pi.single i (x i)) + x i • y := by
  let u:=x-Pi.single i (x i)
  have hu : u i=0 := by simp [u]
  have he : M.updateCol i y *ᵥ u=M *ᵥ u := by
    funext j
    simp only [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    by_cases e:k=i
    · subst k;rw [hu,mul_zero,mul_zero]
    simp [Matrix.updateCol,Function.update,e]
  calc
    _ = M.updateCol i y *ᵥ (u+Pi.single i (x i)) := by simp [u]
    _ = _ := by
      rw [mulVec_add,he,mulVec_single]
      congr 1
      funext k
      simp [Matrix.updateCol,mul_comm]

lemma detBit (M : Sq n) (s : M.IsSymm) (p : Z n) (i : Fin n)
    (pi : ¬ (2:ℤ) ∣ p i) (hp : van (M *ᵥ p))
    (h : ∀ x, van (M *ᵥ x) → van x ∨ van (x-p))
    (q : (4:ℤ) ∣ dotProduct p (M *ᵥ p)-2) : (4:ℤ) ∣ M.det-2 := by
  unfold van at hp
  choose y hy using hp
  have t : M *ᵥ p = (2:ℤ) • y := funext hy
  rw [t,dotProduct_smul,smul_eq_mul] at q
  have py : ¬ (2:ℤ) ∣ dotProduct p y := by omega
  have a : ¬ (2:ℤ) ∣ (M.updateCol i y).det := by
    apply oddIf
    intro x hx
    rw [replace] at hx
    let u:=x-Pi.single i (x i)
    have g : (2:ℤ) ∣ dotProduct p (M *ᵥ u + x i • y) :=
      Finset.dvd_sum fun j _=>dvd_mul_of_dvd_right (hx j) _
    have w : dotProduct p (M *ᵥ u) = dotProduct u (M *ᵥ p) := by
      rw [dotProduct_mulVec,←mulVec_transpose,s.eq,dotProduct_comm]
    rw [dotProduct_add,w,t,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at g
    have e : (2:ℤ) ∣ x i:= (Int.prime_two.dvd_mul.mp
      (show (2:ℤ) ∣ x i * dotProduct p y by omega)).resolve_right py
    have a : van (M *ᵥ u) := by
      intro j
      have v:=hx j
      change (2:ℤ) ∣ (M *ᵥ u) j + x i * y j at v
      have:=dvd_mul_of_dvd_left e (y j)
      omega
    rcases h u a with f|f
    · intro j
      by_cases hj:j=i
      · subst j;exact e
      simpa [u,Pi.single_apply,hj] using f j
    have v:=f i
    simp [u] at v
    exact (pi v).elim
  have e : (2:ℤ)*(M.updateCol i y).det = p i * M.det := by
    rw [←det_updateCol_smul,←t]
    rw [show M *ᵥ p=(fun k=>∑ j,p j • M k j) by funext k;simp [mulVec,dotProduct,mul_comm],det_updateCol_sum,smul_eq_mul]
  have g : (4:ℤ) ∣ p i*(M.det-2) := by rw [mul_sub,←e];omega
  exact ((Int.prime_two.coprime_iff_not_dvd.mpr pi).pow_left (m:=2)).dvd_of_dvd_mul_left g

end
end DiatomicEight

namespace DiatomicEight
open Matrix DiatomicRep DiatomicPair DiatomicRay LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3700
set_option linter.unusedSimpArgs false
variable {m k : ℕ} {u v : List ℕ}

def twice (i : ℕ) := b i+b (i+1)+b (i+2)
def U (m : ℕ) := hankel twice 0 m
def side (m : ℕ) : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j=>b (i.val+j.val)
def J : Sq 2 := !![-1,1;1,0]
def changeU (m : ℕ) := U m-(2:ℤ) • ((side m)ᵀ * J * side m)
lemma symU : (U m).IsSymm := by ext i j;simp [U,hankel,Nat.add_comm]
lemma symJ : J.IsSymm := by ext i j;fin_cases i <;> fin_cases j <;> rfl
lemma symC : (changeU m).IsSymm := by
  unfold Matrix.IsSymm changeU
  rw [transpose_sub,transpose_smul,transpose_mul,transpose_mul,transpose_transpose,
    symJ.eq,symU.eq,Matrix.mul_assoc]

lemma row (z : Z m) (i : Fin m) : (U m *ᵥ z) i =
    ev b z i.val+ev b z (i.val+1)+ev b z (i.val+2) := by
  rw [U,applyRow]
  simp only [twice,ev,← Nat.add_assoc,add_mul,Finset.sum_add_distrib]

lemma cEv (p : Pair k u v) (e : m=4*k+3)
    (n d i : ℕ) (hn : 4*(k+1)+d ≤ n+3) :
    ev b (DiatomicSecond.col n v d) i = T v (i+d) := by
  rw [ev,colEval p.2.1.1 hn (fun t=> b (t+i)),T]
  congr 1
  funext l
  rw [show l+d+i=l+(i+d) by omega]

lemma rowP (p : Pair k u v) (e : m=4*k+3) (n d i : ℕ)
    (hn : 4*(k+1)+d ≤ n+3) (hd : 2≤d) (hi : i+d ≤ m+3) :
    (2:ℤ) ∣ ev b (DiatomicSecond.col n v d) i-s (i+(d-2)) := by
  rw [cEv p e _ _ _ hn]
  have a:=p.2.1.2.2 (i+d) (by omega) (by omega)
  have t:=DiatomicLift.period (i+(d-2)) 1
  rw [show i+(d-2)+3*1=i+d+1 by omega] at t
  unfold s
  omega

lemma firstP (p : Pair k u v) (e : m=4*k+3) :
    van (U m *ᵥ DiatomicSecond.col m v 2) := by
  intro i
  rw [row]
  have f (a : ℕ) (ha : a≤2) :=
    rowP p e m 2 (i.val+a) (by omega) le_rfl (by omega)
  have a:=f 0 (by decide)
  have c:=f 1 (by decide)
  have d:=f 2 (by decide)
  have g : (2:ℤ) ∣ s i.val + s (i.val+1) + s (i.val+2) := ⟨b i.val,DiatomicLift.two _⟩
  norm_num only [Nat.reduceSub,Nat.add_zero] at a c d
  omega

lemma lastP (p : Pair k u v) (e : m=4*k+3) (n d : ℕ) (j : Fin n)
    (hj : j.val=4*k+d) : DiatomicSecond.col n v d j=1 := by
  rw [DiatomicSecond.col,p.2.1.1]
  · simp [hj,show 4*(k+1)-4=4*k by omega]
  intro i hi
  simp [show i+d≠j.val by omega]

lemma atEnd (p : Pair k u v) (e : m=4*k+3) :
    DiatomicSecond.col (m+1) v 2 (Fin.last m)=0 := by
  rw [DiatomicSecond.col,DiatomicPair.support p.2.1.1 _ (fun _=>0)]
  · simp [S]
  intro i hi
  simp [show i+2≠m by omega]

lemma propagate (x : Z m) (h : van (U m *ᵥ x)) (c d : ℤ)
    (hc : c=ev b x 1-ev b x 0) (hd : d=ev b x 0) (i : ℕ) (hi : i ≤ m) :
    (2:ℤ) ∣ ev b x i-(c*s i+d*s (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases g : 2 ≤ i
    · let j:=i-2
      have e:=ih j (by omega) (by omega)
      have f:=ih (j+1) (by omega) (by omega)
      have r:=h ⟨j,by omega⟩
      rw [row] at r
      have a (k : ℕ) (l : ℤ) : (2:ℤ) ∣ l*s k+l*s (k+1)+l*s (k+2) := by
        rw [←mul_add,←mul_add]
        exact dvd_mul_of_dvd_right (show (2:ℤ) ∣ s k+s (k+1)+s (k+2) from
          ⟨b k,DiatomicLift.two _⟩) l
      have t:=a j c
      have u:=a (j+1) d
      rw [show i=j+2 by omega]
      norm_num only [Nat.add_assoc,Nat.reduceAdd] at r e f t u ⊢
      omega
    have s2 : s 2=1:=(DiatomicLift.even 1).trans b1
    interval_cases i <;> norm_num [s2,show s 0=0 from b0,show s 1=1 from b1] <;> omega

lemma onlyP (p : Pair k u v) (e : m=4*k+3) (x : Z m) (hx : van (U m *ᵥ x)) :
    van x ∨ van (x-DiatomicSecond.col m v 2) := by
  let z : Z (m+1):=Fin.lastCases 0 x
  let c:=ev b x 1-ev b x 0
  let d:=ev b x 0
  let P:=DiatomicSecond.col (m+1) v 2
  let Q:=DiatomicSecond.col (m+1) v 3
  have g : ∀ i, (2:ℤ) ∣ (z-c • P-d • Q) i := by
    apply DiatomicSecond.divVec _ 0 (DiatomicSecond.regular0 0 _ (by decide) (.inr (by omega)))
    intro i
    have hz : ev b z i.val=ev b x i.val := by
      simp [ev,z,Fin.sum_univ_castSucc]
    have t:=propagate x hx c d rfl rfl i.val (by omega)
    have f:=dvd_mul_of_dvd_right (rowP p e (m+1) 2 i.val (by omega) le_rfl (by omega)) c
    have a:=dvd_mul_of_dvd_right (rowP p e (m+1) 3 i.val (by omega) (by omega) (by omega)) d
    norm_num only [Nat.reduceSub,Nat.add_zero,mul_sub] at f a
    change (2:ℤ) ∣ ev b (z-c • P-d • Q) i.val
    rw [show ev b (z-c • P-d • Q) i.val=ev b z i.val-c*ev b P i.val-d*ev b Q i.val by
      simp only [ev,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum,←Finset.sum_sub_distrib]
      congr 1;funext j;ring, hz]
    unfold P Q
    omega
  have ed : (2:ℤ) ∣ d := by
    have h:=g (Fin.last m)
    simpa [z,P,Q,atEnd p e,lastP p e (m+1) 3 (Fin.last m) (by simp [e])] using h
  have l (i : Fin m) : (2:ℤ) ∣ x i-c*DiatomicSecond.col m v 2 i := by
    have h:=g i.castSucc
    have u : P i.castSucc = DiatomicSecond.col m v 2 i := rfl
    simp only [Pi.sub_apply,z,Fin.lastCases_castSucc,Pi.smul_apply,smul_eq_mul,u] at h
    have:=dvd_mul_of_dvd_left ed (Q i.castSucc)
    omega
  rcases (show 2 ∣ c ∨ 2 ∣ c-1 by omega) with h|h
  · left;intro i
    have:=l i
    have:=dvd_mul_of_dvd_left h (DiatomicSecond.col m v 2 i)
    omega
  right;intro i
  rw [Pi.sub_apply]
  have:=l i
  have g:=dvd_mul_of_dvd_left h (DiatomicSecond.col m v 2 i)
  rw [sub_mul,one_mul] at g
  omega

end
end DiatomicEight

namespace DiatomicEight
open Matrix DiatomicRep DiatomicPair DiatomicRay LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3700
set_option linter.unusedSimpArgs false
variable {m k : ℕ} {u v : List ℕ}

lemma value (p : Pair k u v) (e : m=4*k+3) :
    let z:=DiatomicSecond.col m v 2
    dotProduct z (U m *ᵥ z)=T2 v 4+T2 v 5+T2 v 6 := by
  intro z
  rw [dotProduct_comm,dotProduct]
  simp only [row]
  rw [colEval p.2.1.1 (by omega) (fun i=>ev b z i+ev b z (i+1)+ev b z (i+2))]
  have t := cEv p e m 2
  simp only [z,show ∀ i, ev b (DiatomicSecond.col m v 2) i=T v (i+2) from
    fun i=>t i (by omega),T,T2,L,←S_add]
  congr 1
  funext i
  congr 1
  funext l
  rw [show l+(i+2+2)=i+l+4 by omega,show l+(i+2+1+2)=i+l+5 by omega,
    show l+(i+2+2+2)=i+l+6 by omega]

lemma side0 (p : Pair k u v) (e : m=4*k+3) :
    (2:ℤ) ∣ (side m *ᵥ DiatomicSecond.col m v 2) 0 := by
  have t:=rowP p e m 2 0 (by omega) le_rfl (by omega)
  norm_num only [Nat.reduceSub,Nat.reduceAdd,show s 0=0 from b0,sub_zero] at t
  simpa [ev,side,mulVec,dotProduct] using t

lemma evenForm (x : Z 2) (hx : (2:ℤ) ∣ x 0) : (2:ℤ) ∣ dotProduct x (J *ᵥ x) := by
  rw [dotProduct,Fin.sum_univ_two]
  apply dvd_add (dvd_mul_of_dvd_left hx _)
  apply dvd_mul_of_dvd_right
  simpa [J,mulVec,dotProduct,Fin.sum_univ_two] using hx

lemma twoDets (j : ℕ) (h : m=8*j+7) :
    (4:ℤ) ∣ (U m).det-2 ∧ (4:ℤ) ∣ (changeU m).det-2 := by
  obtain ⟨u,v,hp,_,ht⟩:=stern_diatomic_filtered_two_lifts j
  have p:=hp.oddPair
  have e : m=4*(2*j+1)+3 := by omega
  let z:=DiatomicSecond.col m (E v) 2
  let i : Fin m:=⟨m-1,by omega⟩
  have zi : ¬ (2:ℤ) ∣ z i := by
    unfold z
    rw [lastP p e _ _ i (by unfold i;dsimp;omega)]
    decide
  have q : (4:ℤ) ∣ dotProduct z (U m *ᵥ z)-2 := by
    have r:=value p e
    have a : (4:ℤ) ∣ T2 (E v) 4:=diagT v 2
    have b:=DiatomicRay.cross v ht
    have c : (4:ℤ) ∣ T2 (E v) 6:=diagT v 3
    change dotProduct z (U m *ᵥ z)=_ at r
    rw [r]
    omega
  have f (x : Z m) : van (changeU m *ᵥ x) ↔ van (U m *ᵥ x) := by
    unfold van changeU
    rw [sub_mulVec,smul_mulVec]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> intro g l <;> have r:=g l <;> omega
  have q' : (4:ℤ) ∣ dotProduct z (changeU m *ᵥ z)-2 := by
    have t:=evenForm _ (side0 p e)
    change (2:ℤ) ∣ dotProduct (side m *ᵥ z) (J *ᵥ (side m *ᵥ z)) at t
    have g : dotProduct z (((side m)ᵀ * J * side m) *ᵥ z)=
        dotProduct (side m *ᵥ z) (J *ᵥ (side m *ᵥ z)) := by
      rw [Matrix.mul_assoc,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    rw [changeU,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,g]
    omega
  exact ⟨detBit _ symU z i zi (firstP p e) (onlyP p e) q,
    detBit _ symC z i zi ((f z).mpr (firstP p e)) (fun x a=>onlyP p e x ((f x).mp a)) q'⟩

end
end DiatomicEight


namespace DiatomicEight
open Matrix DiatomicRep DiatomicRay LUMoment DiatomicDisc
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3700
set_option linter.unusedSimpArgs false
variable {m n : ℕ}

def H : Sq 2 := !![0,1;1,1]
def bordered (m : ℕ) := fromBlocks H ((2:ℤ) • side m) ((2:ℤ) • (side m)ᵀ) ((2:ℤ) • U m)

lemma detB (m : ℕ) : (bordered m).det= -(2^m*(changeU m).det) := by
  letI : Invertible H := ⟨J,by ext i j;fin_cases i <;> fin_cases j <;>
    norm_num [H,J,mul_apply,Fin.sum_univ_two,one_apply],by
      ext i j;fin_cases i <;> fin_cases j <;> norm_num [H,J,mul_apply,Fin.sum_univ_two,one_apply]⟩
  rw [bordered,det_fromBlocks₁₁,show ⅟H=J from rfl,show H.det= -1 by
    norm_num [H,det_fin_two]]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,det_smul,Fintype.card_fin]
  simp [changeU]

abbrev cast := Int.castRingHom ℂ
lemma fullT (i : ℕ) : tD i=cast (2*b i) := by
  rw [←DiatomicLift.two]
  simp [tD,sD,cast,DiatomicLift.s]
lemma fullU (i : ℕ) : uD i=cast (2*DiatomicEight.twice i) := by
  simp only [uD,fullT,DiatomicEight.twice,mul_add,map_add]
lemma totalT (n : ℕ) :
    (hankel tD 0 n).det=cast (2^n*(full n).det) := by
  have e : hankel tD 0 n=cast.mapMatrix ((2:ℤ) • full n) := by
    ext i j
    change tD _=cast (2*b _)
    exact fullT _
  rw [e,←RingHom.map_det,det_smul,Fintype.card_fin]
lemma totalU (n : ℕ) :
    (hankel uD 0 n).det=cast (2^n*(U n).det) := by
  have e : hankel uD 0 n=cast.mapMatrix ((2:ℤ) • U n) := by
    ext i j
    change uD _=cast (2*DiatomicEight.twice _)
    exact fullU _
  rw [e,←RingHom.map_det,det_smul,Fintype.card_fin]
lemma totalB (m : ℕ) :
    (hankel sD 0 (m+2)).det=cast (-(2^m*(changeU m).det)) := by
  have e : border (corner 0) (bar 0 m) (base 0 m)=cast.mapMatrix (bordered m) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have a : sD 0=0:=by simp [sD,sternDiatomic]
        have b : sD 1=1:=by simp [sD,sternDiatomic]
        have c : sD 2=1:=(evS 1).trans b
        change sD (i.val+j.val+0)=cast (H i j)
        fin_cases i <;> fin_cases j <;> norm_num [H,a,b,c]
      | inr j =>
        change tD (i.val+j.val+0)=cast (2*side m i j)
        simp [fullT,side]
    | inr i =>
      cases j with
      | inl j =>
        change tD (j.val+i.val+0)=cast (2*side m j i)
        simp [fullT,side]
      | inr j =>
        change uD (i.val+j.val+0)=cast (2*U m i j)
        simp [U,hankel,fullU]
  rw [detBorder,e,←RingHom.map_det,detB]

lemma split (m : ℕ) (he : Even (m+1)) :
    (full (2*(m+1))).det=(full (m+1)).det^2+(changeU m).det*(U m).det := by
  have a:=conclude 0 m
  rw [he.neg_one_pow,one_mul,show 2*0=0 by rfl,totalT,totalT,totalB,totalU] at a
  have t : (2:ℤ)^(2*(m+1))*(full (2*(m+1))).det =
      ((2:ℤ)^(m+1)*(full (m+1)).det)^2 -
        4*(-(2^m*(changeU m).det))*(2^m*(U m).det) := by
    apply (Int.cast_injective (α:=ℂ))
    change cast _=cast _
    rw [map_sub,map_pow,map_mul cast (4*_ : ℤ) _,map_mul cast (4:ℤ) _,map_ofNat]
    exact a
  rw [show (2:ℤ)^(2*(m+1))=(2^(m+1))^2 by rw [←pow_mul,Nat.mul_comm]] at t
  rw [pow_succ] at t
  apply mul_left_cancel₀ (show ((2:ℤ)^m*2)^2≠0 by positivity)
  linear_combination t

lemma oddSquare {x : ℤ} (h : ¬2 ∣ x) : (8:ℤ) ∣ x^2-1 := by
  have e : x=2*(x/2)+1:=by omega
  have t:=DiatomicRay.parSq (x/2)
  rw [show x^2-1=4*((x/2)^2+x/2) by
    conv_lhs => lhs;lhs;rw [e]
    ring]
  exact mul_dvd_mul (dvd_refl (4:ℤ)) t

lemma end8 (j : ℕ) : (8:ℤ) ∣ (full (16*j+16)).det-5 := by
  rw [show 16*j+16=2*((8*j+7)+1) by omega,split _ ⟨4*j+4,by omega⟩]
  obtain ⟨a,b⟩:=twoDets j rfl
  have u:=oddSquare (oddD (n:=(8*j+7)+1) (by omega))
  obtain ⟨r,hr⟩:=a
  obtain ⟨s,hs⟩:=b
  rw [show (U (8*j+7)).det=2+4*r by omega,show (changeU (8*j+7)).det=2+4*s by omega]
  ring_nf
  omega

end
end DiatomicEight

theorem stern_diatomic_unshifted_filter_mod_eight (j : ℕ) :
    (8:ℤ) ∣ (Matrix.of (fun i l : Fin (16*j+16) =>
      (((sternDiatomic (i.val+l.val)+sternDiatomic (i.val+l.val+1)+
        sternDiatomic (i.val+l.val+2))/2 : ℕ) : ℤ))).det - 5 := by
  exact DiatomicEight.end8 j
