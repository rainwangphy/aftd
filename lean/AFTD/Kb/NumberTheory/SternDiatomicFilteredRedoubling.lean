import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SymmetricDetModFourCharacteristic
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation

/-!
# stern_diatomic_filtered_redoubling

Topic: elementary_number_theory   Node: 3769aacac23b

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1. First step of a proposed scaling congruence for the three-term filter at shift four. Experiments 69339 and 69344.

Let t(i) be the integer cast of the natural number obtained by dividing by two the sum of s(i)+s(i+1)+s(i+2), where s is the diatomic sequence. Write D(n) for the integer determinant of the n by n matrix with entry t(i+l+4) at row i and column l starting at zero. For every natural number j, the integer D(32j+30) minus three times D(16j+14) is divisible by 128.
-/

namespace DiatomicRay
open DiatomicRep Matrix LUMoment
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option linter.unusedSimpArgs false
variable {n : ℕ} {L : ℤ}

lemma cancel {x y : ℤ} (ho : ¬ 2 ∣ x) (b : ℕ) (h : (2:ℤ)^b ∣ x*y) : (2:ℤ)^b ∣ y :=
  ((Int.prime_two.coprime_iff_not_dvd.mpr ho).pow_left (m:=b)).dvd_of_dvd_mul_left h

def sol (L : ℤ) (i : Fin n) : Z n := (full n).adjugate *ᵥ Pi.single i L

lemma solv (i : Fin n) (z : Z n) : K₀ z (sol L i)=(full n).det*L*z i := by
  rw [kk,sol,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,dotProduct_single,
    smul_eq_mul]
  ring

lemma lift (i : Fin n) (x : Z n) (h : approx x L i.val) :
    ∃ t, sol L i=(full n).det • x + (4:ℤ) • t := by
  have a (j : Fin n) : (4:ℤ) ∣ ((Pi.single i L) - full n *ᵥ x : Z n) j := by
    have g:=h (Pi.single j 1)
    rw [DiatomicRep.symm,kk,single_dotProduct,one_mul,atN,dif_pos i.isLt] at g
    simp only [Pi.sub_apply,Pi.single_apply,eq_comm] at g ⊢
    split_ifs at * <;> first | omega | simp_all
  choose y hy using a
  have t : (Pi.single i L)-full n *ᵥ x=(4:ℤ) • y := funext hy
  have f:=congrArg (fun v=> (full n).adjugate *ᵥ v) t
  rw [mulVec_sub,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at f
  exact ⟨_,by rw [add_comm];exact sub_eq_iff_eq_add.mp f⟩

def joint (L : ℤ) (x y : Z n) (i j : Fin n) := L*(x j+y i)-K₀ x y
lemma identity (i j : Fin n) (x y z t : Z n)
    (hx : sol L i=(full n).det • x+(4:ℤ) • z)
    (hy : sol L j=(full n).det • y+(4:ℤ) • t) :
    (full n).det * ((full n).det*joint L x y i j-L^2*(full n).adjugate i j) =
      -16*K₀ z t := by
  let D:=(full n).det
  have a:=solv (L:=L) j x
  have b:=solv (L:=L) i y
  rw [hy,right,rs,rs] at a
  rw [DiatomicRep.symm,hx,left,ls,ls] at b
  have c : K₀ (sol L i) (sol L j)=D*L^2*(full n).adjugate i j := by
    rw [DiatomicRep.symm,solv,sol,mulVec_single]
    change D*L*((full n).adjugate i j*L)=_
    ring
  rw [hx,hy,left,ls,ls,right,right,rs,rs,rs,rs] at c
  simp only [joint,D] at a b c ⊢
  linear_combination c-(full n).det*a-(full n).det*b

lemma near (i j : Fin n) (x y : Z n) (hx : approx x L i.val) (hy : approx y L j.val)
    (ho : ¬2 ∣ (full n).det) :
    (16:ℤ) ∣ (full n).det*joint L x y i j-L^2*(full n).adjugate i j := by
  obtain ⟨z,hz⟩:=lift i x hx
  obtain ⟨t,ht⟩:=lift j y hy
  apply cancel ho 4
  rw [identity i j x y z t hz ht]
  exact ⟨-K₀ z t,by norm_num⟩

lemma nearLast (j : Fin n) (y c : Z n) (hy : approx y L j.val) (hc : char c) (h0 : c j=0)
    (ho : ¬2 ∣ (full n).det) :
    (32:ℤ) ∣ (full n).det*(joint L y y j j+4*K₀ c y)-L^2*(full n).adjugate j j := by
  obtain ⟨t,ht⟩:=lift j y hy
  have a:=solv (L:=L) j c
  rw [h0,mul_zero,ht,right,rs,rs] at a
  have e:=identity j j y y t t ht ht
  have g : (2:ℤ) ∣ K₀ t t+(full n).det*K₀ c t := by
    have r:=dvd_mul_of_dvd_right (show (2:ℤ) ∣ (full n).det+1 by omega) (K₀ c t)
    have f:=hc t
    rw [mul_add,mul_one,mul_comm (K₀ c t)] at r
    omega
  apply cancel ho 5
  rw [show (full n).det*((full n).det*(joint L y y j j+4*K₀ c y)-L^2*(full n).adjugate j j)=
      -16*(K₀ t t+(full n).det*K₀ c t) by
        linear_combination e+4*(full n).det*a]
  exact mul_dvd_mul (show (16:ℤ) ∣ -16 by decide) g

lemma minorErr {a b c x y z : ℤ} (ha : (4:ℤ) ∣ a) (hb : (8:ℤ) ∣ b) (hc : (8:ℤ) ∣ c)
    (ex : (16:ℤ) ∣ x-a) (ey : (16:ℤ) ∣ y-b) (ez : (32:ℤ) ∣ z-c) :
    (128:ℤ) ∣ (x*z-y^2)-(a*c-b^2) := by
  have gx : (4:ℤ) ∣ x := by omega
  have gy : (8:ℤ) ∣ y+b := by omega
  rw [show x*z-y^2-(a*c-b^2)=x*(z-c)+(x-a)*c-(y-b)*(y+b) by ring]
  exact dvd_sub (dvd_add (mul_dvd_mul gx ez) (mul_dvd_mul ex hc)) (mul_dvd_mul ey gy)

def gap (m : ℕ) := (hankel b 4 m).det

lemma correctMinor (m : ℕ) (h : n=m+2) (x y w : Z n) (hx : approx x L 0) (hy : approx y L 1)
    (hc : char w) (h1 : atN w 1=0) (hn : n%4=0)
    (ha : (4:ℤ) ∣ fst L x) (hb : (8:ℤ) ∣ off L x y) (hz : (8:ℤ) ∣ snd L y w) :
    (128:ℤ) ∣ L^4*gap m-(full n).det*(fst L x*snd L y w-off L x y^2) := by
  subst n
  let i : Fin (m+2):=⟨0,by omega⟩
  let j : Fin (m+2):=⟨1,by omega⟩
  have ho:=oddD hn
  have eq:=adjugate_two_corner_principal_minor m (full (m+2))
    (fun h=>ho (h ▸ dvd_zero _))
  have e : (full (m+2)).submatrix (fun a : Fin m=>a.succ.succ) (fun a : Fin m=>a.succ.succ) =
      hankel b 4 m := by
    ext k l
    simp only [submatrix_apply,full,hankel,Fin.val_succ]
    rw [show k.val+1+1+(l.val+1+1)+0=k.val+l.val+4 by omega]
  rw [e] at eq
  let D:=(full (m+2)).det
  let C:=(full (m+2)).adjugate
  have E : C i i*C j j-C i j^2=D*gap m := by
    have g:C j i=C i j := (isSym _).adjugate.apply i j
    change C i i*C j j-C i j*C j i=D*gap m at eq
    rw [g] at eq
    rwa [sq]
  have A:=near i i x x hx hx ho
  have B:=near i j x y hx hy ho
  have Z:=nearLast j y w hy hc (by simpa [atN,j] using h1) ho
  have eA : joint L x x i i=fst L x := by simp [joint,fst,atN,i];ring
  have eB : joint L x y i j=off L x y := by simp [joint,off,atN,i,j]
  have eZ : joint L y y j j+4*K₀ w y=snd L y w := by simp [joint,snd,atN,j];ring
  rw [eA] at A
  rw [eB] at B
  rw [eZ] at Z
  have H:=minorErr (dvd_mul_of_dvd_right ha D) (dvd_mul_of_dvd_right hb D)
    (dvd_mul_of_dvd_right hz D) (dvd_sub_comm.mp A) (dvd_sub_comm.mp B) (dvd_sub_comm.mp Z)
  apply cancel ho 7
  change (128:ℤ) ∣ D*(L^4*gap m-D*(fst L x*snd L y w-off L x y^2))
  rw [show D*(L^4*gap m-D*(fst L x*snd L y w-off L x y^2))=
      (L^2*C i i*(L^2*C j j)-(L^2*C i j)^2)-(D*fst L x*(D*snd L y w)-(D*off L x y)^2)
      by linear_combination -L^4*E]
  exact H

end
end DiatomicRay

namespace DiatomicRay
open DiatomicRep Matrix LUMoment
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200
set_option linter.unusedSimpArgs false
variable {n : ℕ} {L : ℤ}

lemma unit4 (hn : n%4=0) (w : Z n) (hc : char w) (h : (4:ℤ) ∣ K₀ w w) :
    (4:ℤ) ∣ (full n).det-1 := by
  have t:=symmetric_det_mod_four_characteristic n (full n) (isSym n) (oddD hn) w
    (fun z=>by rw [←kk,←kk]; exact hc z)
  rw [←kk] at t
  omega

lemma reduce (m : ℕ) (h : n=m+2) (x y w : Z n) (hx : approx x L 0) (hy : approx y L 1)
    (hc : char w) (h1 : atN w 1=0) (hn : n%4=0) (hu : (4:ℤ) ∣ K₀ w w)
    (a b c : ℤ) (ha : (4:ℤ) ∣ a) (hb : (8:ℤ) ∣ b) (hz : (8:ℤ) ∣ c)
    (ea : (16:ℤ) ∣ fst L x-a) (eb : (16:ℤ) ∣ off L x y-b) (ec : (32:ℤ) ∣ snd L y w-c) :
    (128:ℤ) ∣ L^4*gap m-(a*c-b^2) := by
  have f:=correctMinor m h x y w hx hy hc h1 hn (by omega) (by omega) (by omega)
  have r:=minorErr ha hb hz ea eb ec
  have q : (32:ℤ) ∣ a*c-b^2 := by
    exact dvd_sub (mul_dvd_mul ha hz) (by rw [sq];exact mul_dvd_mul (show (4:ℤ) ∣ b by omega) hb)
  have t : (128:ℤ) ∣ ((full n).det-1)*(a*c-b^2) := mul_dvd_mul (unit4 hn w hc hu) q
  have u:=dvd_mul_of_dvd_right r (full n).det
  rw [mul_sub] at u
  rw [sub_mul,one_mul] at t
  omega

lemma parSq (x : ℤ) : (2:ℤ) ∣ x^2+x := by
  rw [show x^2+x=x*(x+1) by ring]
  rcases (show 2 ∣ x ∨ 2 ∣ x+1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right h _
lemma lastBit (t u v : ℤ)
    (ht : (8:ℤ) ∣ t-4) (hu : (8:ℤ) ∣ u-4) (hv : (8:ℤ) ∣ v-4) :
    (128:ℤ) ∣ ((4*t-18*u-3*v)*(-2*t-3*u-v)-(10*u+4*v)^2) -
      3*((-2*t-3*u)*(-u-v+16)-(t+2*u+v)^2) := by
  obtain ⟨i,hi⟩:=ht
  obtain ⟨j,hj⟩:=hu
  obtain ⟨k,hk⟩:=hv
  have x:=parSq i
  have y:=parSq j
  rw [show t=4+8*i by omega,show u=4+8*j by omega,show v=4+8*k by omega]
  ring_nf
  omega

lemma finish (d : Frame n) (m l : ℕ) (h : 2*n=m+2) (g : 2*(2*n)=l+2) :
    (128:ℤ) ∣ gap l-3*gap m := by
  obtain ⟨t,u,v⟩:=d.vals
  have hn:=d.hn4
  obtain ⟨_,_,_,_,h1,_,_,_,_,h2⟩:=d.atx
  have a:=reduce m h _ _ _ d.apx d.apy d.ch2 h1 (by omega) d.norm2
    (-2*K₀ d.r d.r-3*X₀ d.r d.r) (K₀ d.r d.r+2*X₀ d.r d.r+Y₀ d.r d.r)
    (-X₀ d.r d.r-Y₀ d.r d.r+16) (by omega) (by omega) (by omega) d.fst2 d.off2 d.snd2
  have b:=reduce l g _ _ _ d.apxx4 d.apyy4 d.ch4 h2 (by omega) d.norm4
    (4*K₀ d.r d.r-18*X₀ d.r d.r-3*Y₀ d.r d.r) (10*X₀ d.r d.r+4*Y₀ d.r d.r)
    (-2*K₀ d.r d.r-3*X₀ d.r d.r-Y₀ d.r d.r) (by omega) (by omega) (by omega) d.fst4 d.off4 d.snd4
  have c:=lastBit _ _ _ t u v
  have o : ¬ (2:ℤ) ∣ d.L^4 := fun e => d.odd (Int.prime_two.dvd_of_dvd_pow e)
  apply cancel o 7
  rw [mul_sub,mul_left_comm (d.L^4) (3:ℤ)]
  norm_num only [Nat.reducePow,Int.reducePow]
  omega

end
end DiatomicRay

theorem stern_diatomic_filtered_redoubling (j : ℕ) :
    (128:ℤ) ∣ (Matrix.of (fun i l : Fin (32*j+30) =>
      (((sternDiatomic (i.val+l.val+4)+
        sternDiatomic (i.val+l.val+5)+sternDiatomic (i.val+l.val+6))/2 : ℕ) : ℤ))).det -
      3*(Matrix.of (fun i l : Fin (16*j+14) =>
        (((sternDiatomic (i.val+l.val+4)+
        sternDiatomic (i.val+l.val+5)+sternDiatomic (i.val+l.val+6))/2 : ℕ) : ℤ))).det := by
  obtain ⟨d⟩:=DiatomicRay.frame j
  exact DiatomicRay.finish d (16*j+14) (32*j+30) (by omega) (by omega)
