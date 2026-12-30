import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInternalLiftFrame
import AFTD.Kb.NumberTheory.SternDiatomicInternalLiftColumns
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFourCoordinateTransfer
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_internal_corner_moments

Topic: elementary_number_theory   Node: 60ed891d03ff

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Moving an internal bit at unrestricted orders on the half-grid.

After one right transition, three moment expressions give twice three integers A,B,C. A is four modulo eight, B is divisible by four, C by eight, and AC minus B squared equals modulo 128 the half-filter shift-four over shift-zero ratio at orders 8k+6 and 8k+8.
-/

namespace DiatomicSlot.Corner
open DiatomicPair DiatomicLift DiatomicOrigin
open DiatomicSecond (ev col)
open DiatomicRay (atN approx char K T2 full gap)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)

variable {n h j d b : ℕ} {u v w : List ℕ}

def valA (h d : ℕ) (v w : List ℕ) := DiatomicRay.fst 1 (X (4*h) d v w)
def valB (h d : ℕ) (v w : List ℕ) := DiatomicRay.off 1 (X (4*h) d v w) (Y (4*h) d v w)
def valC (h d : ℕ) (v w : List ℕ) := DiatomicRay.snd 1 (Y (4*h) d v w) (C (4*h) v)

def ratio (h : ℕ) : ZMod 128 :=
  let b := fun j : ℕ => (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod 128)
  let H := fun i n : ℕ => (Matrix.of (fun k j : Fin n => b (k.val+j.val+i))).det
  let n := 4*h
  H 4 (n-2)*Ring.inverse (H 0 n)

lemma unit128 {D : ℤ} (ho : ¬ 2 ∣ D) : IsUnit (D : ZMod 128) := by
  have c : IsCoprime D (128:ℤ) :=
    (Int.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right (n:=7)
  obtain ⟨a,b,e⟩ := c
  have f:=congrArg (fun t : ℤ => (t:ZMod 128)) e
  push_cast at f
  rw [show (128:ZMod 128)=0 by decide,mul_zero,add_zero] at f
  exact ⟨⟨_,(a:ZMod 128),by rw [mul_comm];exact f,f⟩,rfl⟩

lemma ratioRaw (h : ℕ) :
    ratio h = (gap (4*h-2) : ZMod 128)*Ring.inverse ((full (4*h)).det:ZMod 128) := by
  have e (a m : ℕ) :
      (Matrix.of (fun i j : Fin m => (DiatomicBinary.half (i.val+j.val+a):ZMod 128))).det =
      ((LUMoment.hankel DiatomicRep.b a m).det:ZMod 128) := by
    change _=(Int.castRingHom (ZMod 128)) _
    rw [RingHom.map_det]
    congr 1
  exact congrArg₂ (· * ·) (e 4 (4*h-2)) (congrArg Ring.inverse (e 0 (4*h)))

lemma minorDiff {a b c x y z : ℤ} (ha : (4:ℤ) ∣ a) (hb : (4:ℤ) ∣ b) (hc : (8:ℤ) ∣ c)
    (ex : (16:ℤ) ∣ x-a) (ey : (16:ℤ) ∣ y-b) (ez : (32:ℤ) ∣ z-c) :
    (128:ℤ) ∣ (x*z-y^2)-(a*c-b^2) := by
  have gx : (4:ℤ) ∣ x := by omega
  have gy : (8:ℤ) ∣ y+b := by omega
  rw [show x*z-y^2-(a*c-b^2)=x*(z-c)+(x-a)*c-(y-b)*(y+b) by ring]
  exact dvd_sub (dvd_add (mul_dvd_mul gx ez) (mul_dvd_mul ex hc)) (mul_dvd_mul ey gy)

lemma minor (m : ℕ) (hn : n=m+2) (x y c : Fin n → ℤ) (hx : approx x 1 0)
    (hy : approx y 1 1) (hc : char c) (h1 : atN c 1=0) (hn4 : n%4=0)
    (ha : (4:ℤ) ∣ DiatomicRay.fst 1 x) (hb : (4:ℤ) ∣ DiatomicRay.off 1 x y)
    (hz : (8:ℤ) ∣ DiatomicRay.snd 1 y c) :
    (128:ℤ) ∣ gap m-(full n).det*(DiatomicRay.fst 1 x*DiatomicRay.snd 1 y c-
      DiatomicRay.off 1 x y^2) := by
  subst n
  let i : Fin (m+2):=⟨0,by omega⟩
  let j : Fin (m+2):=⟨1,by omega⟩
  let g:=(full (m+2)).det
  let a:=(full (m+2)).adjugate
  have ho:=DiatomicRay.oddD hn4
  have eq:=adjugate_two_corner_principal_minor m (full (m+2))
    (fun h=>ho (h ▸ dvd_zero _))
  have e : (full (m+2)).submatrix (fun r : Fin m=>r.succ.succ) (fun r : Fin m=>r.succ.succ) =
      LUMoment.hankel DiatomicRep.b 4 m := by
    ext k l
    simp only [Matrix.submatrix_apply,full,LUMoment.hankel,Fin.val_succ]
    rw [show k.val+1+1+(l.val+1+1)+0=k.val+l.val+4 by omega]
  rw [e] at eq
  have E : a i i*a j j-a i j^2=g*gap m := by
    have gs:a j i=a i j := (DiatomicRay.isSym _).adjugate.apply i j
    change a i i*a j j-a i j*a j i=g*gap m at eq
    rw [gs] at eq
    rwa [sq]
  have A:=DiatomicRay.near i i x x hx hx ho
  have B:=DiatomicRay.near i j x y hx hy ho
  have Z:=DiatomicRay.nearLast j y c hy hc (by simpa [atN,j] using h1) ho
  have eA : DiatomicRay.joint 1 x x i i=DiatomicRay.fst 1 x := by
    simp [DiatomicRay.joint,DiatomicRay.fst,atN,i];ring
  have eB : DiatomicRay.joint 1 x y i j=DiatomicRay.off 1 x y := by
    simp [DiatomicRay.joint,DiatomicRay.off,atN,i,j]
  have eZ : DiatomicRay.joint 1 y y j j+4*K₀ c y=DiatomicRay.snd 1 y c := by
    simp [DiatomicRay.joint,DiatomicRay.snd,atN,j];ring
  simp only [eA,eB,eZ,one_pow,one_mul] at A B Z
  have H:=minorDiff (dvd_mul_of_dvd_right ha g) (dvd_mul_of_dvd_right hb g)
    (dvd_mul_of_dvd_right hz g) (dvd_sub_comm.mp A) (dvd_sub_comm.mp B) (dvd_sub_comm.mp Z)
  apply DiatomicRay.cancel ho 7
  change (128:ℤ) ∣ g*(gap m-g*(DiatomicRay.fst 1 x*DiatomicRay.snd 1 y c-
    DiatomicRay.off 1 x y^2))
  rw [show g*(gap m-g*(DiatomicRay.fst 1 x*DiatomicRay.snd 1 y c-DiatomicRay.off 1 x y^2))=
      (a i i*a j j-a i j^2)-(g*DiatomicRay.fst 1 x*(g*DiatomicRay.snd 1 y c)-
      (g*DiatomicRay.off 1 x y)^2) by linear_combination -E]
  exact H

lemma projected (hh : 2 ≤ h) (hd : d < 2) (hv : Bound h v) (hw : Bound h w)
    (hu : Core h 0 b d v) (ht : Wing h 0 b w)
    (v2 : (2:ℤ) ∣ T v 2) (v3 : (2:ℤ) ∣ T v 3-1)
    (ha : (4:ℤ) ∣ valA h d v w) (hb : (4:ℤ) ∣ valB h d v w) (hc : (8:ℤ) ∣ valC h d v w) :
    ratio h = (↑(valA h d v w * valC h d v w - valB h d v w ^2) : ZMod 128) := by
  obtain ⟨hx,hy,hc0,h1⟩:=solve hh hd hv hw hu ht v2 v3
  let g:=valA h d v w*valC h d v w-valB h d v w^2
  have e : (128:ℤ) ∣ gap (4*h-2)-(full (4*h)).det*g :=
    minor _ (by omega) _ _ _ hx hy hc0 h1 (by omega) ha hb hc
  have e0 : ((gap (4*h-2)-(full (4*h)).det*g : ℤ):ZMod 128)=0 :=
    (CharP.intCast_eq_zero_iff (ZMod 128) 128 _).mpr e
  simp only [Int.cast_sub,Int.cast_mul] at e0
  rw [ratioRaw,sub_eq_zero.mp e0,mul_comm _ (g:ZMod 128),mul_assoc,
    Ring.mul_inverse_cancel _ (unit128 (DiatomicRay.oddD (by omega))),mul_one]

lemma firstLow (f : DiatomicRay.Frame n) (x : Fin n → ℤ) (hx : approx x 1 0) :
    (8:ℤ) ∣ DiatomicRay.fst 1 x - 4 := by
  let i : Fin n := ⟨0,f.hn⟩
  have ht : approx f.r f.L 0 := by intro z;rw [f.kr,sub_self];exact dvd_zero _
  have ho:=DiatomicRay.oddD f.hn4
  have a:=DiatomicRay.near i i x x hx hx ho
  have b:=DiatomicRay.near i i f.r f.r ht ht ho
  have ex : DiatomicRay.joint 1 x x i i=DiatomicRay.fst 1 x := by
    simp [DiatomicRay.joint,DiatomicRay.fst,atN,i,f.hn];ring
  have er : DiatomicRay.joint f.L f.r f.r i i=K₀ f.r f.r := by
    simp only [DiatomicRay.joint,f.kr,atN,dif_pos f.hn,i]
    ring
  rw [ex,one_pow,one_mul] at a
  rw [er] at b
  have c:=dvd_mul_of_dvd_right a (f.L^2)
  rw [mul_sub] at c
  have t : (16:ℤ) ∣ (full n).det*(f.L^2*DiatomicRay.fst 1 x-K₀ f.r f.r) := by
    rw [mul_sub,mul_left_comm (full n).det]
    omega
  have m:=DiatomicRay.cancel ho 4 t
  have l:=f.odd
  have r:=f.vals.1
  have u:=dvd_mul_of_dvd_right (show (2:ℤ) ∣ f.L-1 by omega) (f.L+1)
  rw [show (f.L+1)*(f.L-1)=f.L^2-1 by ring] at u
  apply DiatomicRay.cancel (show ¬ 2 ∣ f.L^2 from fun h=>l (Int.prime_two.dvd_of_dvd_pow h)) 3
  norm_num only [Int.reducePow] at m ⊢
  rw [mul_sub,mul_comm (f.L^2) 4]
  omega

end
end DiatomicSlot.Corner

namespace DiatomicSlot.Corner
open DiatomicPair DiatomicLift DiatomicOrigin
open DiatomicSecond (ev col)
open DiatomicRay (atN approx char K T2 full gap left right ls rs)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)

variable {n h j d b : ℕ} {u v w : List ℕ}

def bin (x : Fin n → ℤ) (j : ℕ) := ∀ z, (2:ℤ) ∣ K₀ x z-atN z j

lemma separate {x z : Fin n → ℤ} (hn : n%4=0) (hx : approx x 1 j) (hz : bin z j) :
    ∃ y, x=z+(2:ℤ) • y := by
  have e : ∀ i, (2:ℤ) ∣ (x-z) i := by
    refine DiatomicBase.clean (r:=0) (DiatomicSecond.regular0 0 n (by decide) (.inr hn)) _ ?_
    intro y
    rw [DiatomicResponse.ip0]
    apply DiatomicLift.residue_zero
    have a:=hx y
    have b:=hz y
    rw [show x-z=x+(-1:ℤ) • z by simp [sub_eq_add_neg],left,ls]
    omega
  choose y hy using e
  refine ⟨y,?_⟩
  funext i
  have e:=hy i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
  omega

lemma lowFromBinary (hn : n%4=0) {x y c f g l : Fin n → ℤ}
    (hx : approx x 1 0) (hy : approx y 1 1) (hc1 : atN c 1=0)
    (hf : bin f 0) (hg : bin g 1) (hl : char l)
    (hf1 : atN f 1=0) (hg0 : atN g 0=0) (hg1 : atN g 1=0) (hl1 : atN l 1=0)
    (kb : (4:ℤ) ∣ K₀ f g) (kc : (8:ℤ) ∣ K₀ g g-2*K₀ l g) :
    (4:ℤ) ∣ DiatomicRay.off 1 x y ∧ (8:ℤ) ∣ DiatomicRay.snd 1 y c := by
  obtain ⟨a,ha⟩:=separate hn hx hf
  obtain ⟨b,hb⟩:=separate hn hy hg
  have loc (p q : Fin n → ℤ) : atN (p+(2:ℤ) • q) 1=atN p 1+2*atN q 1 := by
    unfold atN
    split <;> simp
  constructor
  · have h:=hx y
    have k:=hx g
    have e:=hg a
    rw [ha,left,ls,DiatomicRep.symm _ a,hg0] at k
    have tx : atN x 1=2*atN a 1 := by rw [ha,loc,hf1,zero_add]
    rw [DiatomicRay.off]
    omega
  have ac:=hy c
  have al:=hy l
  have eg:=hg b
  have eb:=hl b
  rw [DiatomicRep.symm,hc1] at ac
  rw [DiatomicRep.symm,hb,right,rs,hl1] at al
  have ty : atN y 1=2*atN b 1 := by rw [hb,loc,hg1,zero_add]
  have ky : K₀ y y=K₀ g g+4*K₀ g b+4*K₀ b b := by
    rw [hb,left,ls,right,right,rs,rs,DiatomicRep.symm _ b g]
    ring
  rw [DiatomicRay.snd,ky]
  omega

lemma binOfRows (f : Fin n → ℤ) (hj : j<n)
    (hr : ∀ i, i<n → (2:ℤ) ∣ ev t f i - (if i=j then 1 else 0)) :
    bin f j := by
  intro z
  have hz : (∑ i : Fin n, (if i.val=j then (1:ℤ) else 0) * z i) = atN z j := by
    rw [atN,dif_pos hj,Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
    · simp
    · intro i _ hi
      rw [if_neg (show i.val ≠ j from fun e => hi (Fin.ext e)),zero_mul]
    · simp
  rw [DiatomicRep.formDot, DiatomicSecond.dot,← hz, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (hr _ i.isLt) _

def fcol (n : ℕ) (p : List ℕ) := col n p 1 + col n p 2 + col n p 3
def gcol (n : ℕ) (p : List ℕ) := col n p 0 + col n p 1 + col n p 2

lemma parityPair (p : Pair j u v) (i : ℕ) (hi : i ≤ 8*j+8) :
    (2:ℤ) ∣ D (E v) i - (if i=1 then 1 else 0) := by
  have q:=p.oddPair.2.1
  have a:=q.2.1
  by_cases h0 : i=0
  · subst i
    have e:=Te0 v 0
    have g:=p.2.1.2.1
    have t:=q.2.2 2 (by omega) (by omega)
    simp only [D,Nat.reduceAdd,Nat.reduceMul,b3,if_neg (by decide : (0:ℕ)≠1)] at e t ⊢
    omega
  by_cases h1 : i=1
  · subst i
    have t:=q.2.2 2 (by omega) (by omega)
    have g:=q.2.2 3 (by omega) (by omega)
    have u4 : s 4=1:=(even 2).trans ((even 1).trans b1)
    simp only [D,Nat.reduceAdd,b3,u4,if_true] at g t ⊢
    omega
  have r:=q.2.2 i (by omega) (by omega)
  have s1:=q.2.2 (i+1) (by omega) (by omega)
  have s2:=q.2.2 (i+2) (by omega) (by omega)
  have e:=DiatomicLift.two (i+1)
  simp only [D,Nat.add_assoc,Nat.reduceAdd,if_neg h1] at s1 s2 e ⊢
  omega

lemma pairData (p : Pair j u v) (hn : n=8*j+8) :
    bin (fcol n (E v)) 0 ∧ bin (gcol n (E v)) 1 ∧ char (C n (E v)) ∧
    atN (fcol n (E v)) 1=0 ∧ atN (gcol n (E v)) 0=0 ∧ atN (gcol n (E v)) 1=0 := by
  have eq : n=4*(2*j+1)+4:=by omega
  have evc (l i : ℕ) (hl : l≤3) : ev t (col n (E v) l) i=T (E v) (i+l) := by
    rw [DiatomicRay.evCol p.oddPair eq hl]
    simp only [T,Nat.add_assoc,Nat.add_comm l i]
  have zero (i : Fin n) (hi : i.val≤1) (l : ℕ) : col n (E v) l i=0 := by
    rw [col,S_E]
    simp [show ∀ k, 2*k+2+l≠i.val by intro;omega,
      show ∀ k, 2*k+3+l≠i.val by intro;omega,show ∀ k, 2*k+4+l≠i.val by intro;omega,S]
  refine ⟨binOfRows _ (by omega) ?_,binOfRows _ (by omega) ?_,?_,?_,?_,?_⟩
  · intro i hi
    have e:=parityPair p (i+1) (by omega)
    rw [fcol,evAdd,evAdd,evc _ _ (by decide),evc _ _ (by decide),evc _ _ (by decide)]
    simpa only [D,Nat.add_assoc,Nat.reduceAdd,show (i+1=1) ↔ i=0 by omega] using e
  · intro i hi
    rw [gcol,evAdd,evAdd,evc _ _ (by decide),evc _ _ (by decide),evc _ _ (by decide),Nat.add_zero]
    exact parityPair p i (by omega)
  · intro z
    have a:=DiatomicRay.par z
    have b:=DiatomicRay.pairCol p.oddPair eq 2 le_rfl (by decide) z
    have c:=DiatomicRay.pairCol p.oddPair eq 3 (by decide) le_rfl z
    have e:=DiatomicRay.ev2 z 0
    rw [C,left]
    norm_num only [Nat.reduceSub,Nat.reduceAdd] at b c e
    omega
  · simp [fcol,atN,show 1<n by omega,zero ⟨1,by omega⟩ (le_refl 1)]
  · simp [gcol,atN,show 0<n by omega,zero ⟨0,by omega⟩ (by decide : (0:ℕ)≤1)]
  · simp [gcol,atN,show 1<n by omega,zero ⟨1,by omega⟩ (le_refl 1)]

end
end DiatomicSlot.Corner

namespace DiatomicSlot.Corner
open DiatomicPair DiatomicLift DiatomicOrigin
open DiatomicSecond (ev col)
open DiatomicRay (atN approx char K T2 full gap left right ls rs)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)

variable {n h j d b : ℕ} {u v w : List ℕ}

def goodNorm (v : List ℕ) := (4:ℤ) ∣ T2 v 2+T2 v 4+T2 v 6

lemma evenNorm (v : List ℕ) : goodNorm (E v) :=
  dvd_add (dvd_add (DiatomicRay.diagT v 1) (DiatomicRay.diagT v 2)) (DiatomicRay.diagT v 3)

lemma oddNorm (h : balanced u v) : goodNorm (O u v) := by
  let g (i : ℕ) := t (i+1)+t (i+2)
  have e : T2 (O u v) 2+T2 (O u v) 4+T2 (O u v) 6=2*L g (u++v) (u++v) := by
    have f (i j : ℕ) :
        t (2*i+2*j+2)+t (2*i+2*j+4)+t (2*i+2*j+6)=2*g (i+j) := by
      rw [show 2*i+2*j+2=2*(i+j+1) by omega,
        show 2*i+2*j+4=2*(i+j+2) by omega,show 2*i+2*j+6=2*(i+j+3) by omega,
        t_even,t_even,t_even]
      unfold g
      have a:=DiatomicLift.two (i+j+1)
      have b:=DiatomicLift.two (i+j+2)
      simp only [Nat.add_assoc,Nat.reduceAdd] at a b ⊢
      omega
    unfold T2 L O
    simp only [S_map,← S_add,← S_mul,DiatomicRep.b,f]
  have e1 : (2:ℤ) ∣ L g (u++v) (u++v) := by
    have a:=DiatomicPair.diag (u++v) g
    have q (i : ℕ) : g (2*i)=t i+2*s (i+1)+s (i+2) := by
      unfold g
      rw [t_odd,show 2*i+2=2*(i+1) by omega,t_even]
      rw [show i+1+1=i+2 by omega]
      ring
    have e2 : S (u++v) (fun i=>g (2*i))=T u 0+T v 0+2*(DiatomicPair.Y u 1+
        DiatomicPair.Y v 1)+(DiatomicPair.Y u 2+DiatomicPair.Y v 2) := by
      simp only [q,S_add,S_mul,S_app,T,DiatomicPair.Y,Nat.add_zero]
    have p:=h.1 2
    rw [show s 2=1 from (even 1).trans b1] at p
    have r:=h.2
    omega
  unfold goodNorm
  rw [e]
  exact mul_dvd_mul (dvd_refl 2) e1

lemma normPair (j : ℕ) : ∃ u v, Pair j u v ∧ goodNorm v := by
  obtain ⟨u,v,p⟩:=DiatomicPair.exists_pair (j/2)
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with e|e
  · exact ⟨_,_,e.symm ▸ p.evenPair,oddNorm p.2.2⟩
  · exact ⟨_,_,e.symm ▸ p.oddPair,evenNorm v⟩

lemma normMoments (e : goodNorm v) :
    (4:ℤ) ∣ T2 (E v) 1 + 2*T2 (E v) 2 + 3*T2 (E v) 3 + 2*T2 (E v) 4 + T2 (E v) 5 ∧
    (8:ℤ) ∣ T2 (E v) 0 + 2*T2 (E v) 1 + T2 (E v) 2 - 2*T2 (E v) 3 - 3*T2 (E v) 4 -
      2*T2 (E v) 5 := by
  have a:=DiatomicRay.twice v 2
  have b:=DiatomicRay.twice v 4
  have c:=DiatomicRay.twice v 6
  have d0:=DiatomicRay.diagEq v 0
  have d1:=DiatomicRay.twice (E v) 1
  have d2:=DiatomicRay.diagEq v 1
  have d3:=DiatomicRay.twice (E v) 3
  have d4:=DiatomicRay.diagEq v 2
  have d5:=DiatomicRay.twice (E v) 5
  simp only [ee,Nat.reduceAdd,Nat.reduceMul,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15] at a b c d0 d1 d2 d3 d4 d5
  let m:=DiatomicOrigin.M v v
  let k:=T2 (E v)
  obtain ⟨z,hz⟩:=e
  have y : m 2+m 3+2*m 4+m 5+2*m 6+m 7+m 8 = 8*z := by
    unfold m
    linear_combination a+b+c+2*hz
  constructor
  · have p : 2*k 1-2*k 3+2*k 5=8*(z+m 3+m 4+m 6+m 7) := by
      unfold m k
      unfold m at y
      linear_combination y - d1 + d3 - d5
    have a2:=DiatomicRay.diagT v 1
    have a4:=DiatomicRay.diagT v 2
    norm_num only [Nat.reduceMul] at a2 a4
    unfold k at p
    omega
  · refine ⟨T2 v 2+2*m 3+2*m 4-4*m 5-6*m 6-2*m 7-z,?_⟩
    unfold m at y ⊢
    linear_combination d0 - d1 + d2 + d3 - 3*d4 + d5 - y + 4*a

lemma pairNorm (p : Pair j u v) (hn : n=8*j+8) (e : goodNorm v) :
    (4:ℤ) ∣ K₀ (fcol n (E v)) (gcol n (E v)) ∧
    (8:ℤ) ∣ K₀ (gcol n (E v)) (gcol n (E v))-2*K₀ (C n (E v)) (gcol n (E v)) := by
  have k:=DiatomicRay.evalK p.oddPair (n:=n) (by omega)
  obtain ⟨s,t⟩:=normMoments e
  simp only [fcol,gcol,C,left,right,k 0 0 (by decide) (by decide),k 0 1 (by decide) (by decide),
    k 0 2 (by decide) (by decide),k 1 0 (by decide) (by decide),k 1 1 (by decide) (by decide),
    k 1 2 (by decide) (by decide),k 2 0 (by decide) (by decide),k 2 1 (by decide) (by decide),
    k 2 2 (by decide) (by decide),k 3 0 (by decide) (by decide),k 3 1 (by decide) (by decide),
    k 3 2 (by decide) (by decide),Nat.reduceAdd]
  omega

lemma value (hh : 2 ≤ h) (hd : d < 2) (hv : Bound h v) (hw : Bound h w)
    (hu : Core h 0 b d v) (ht : Wing h 0 b w)
    (v2 : (2:ℤ) ∣ T v 2) (v3 : (2:ℤ) ∣ T v 3-1) (he : 2 ∣ h) :
    (4:ℤ) ∣ valA h d v w - 4 ∧ (8:ℤ) ∣ valA h d v w - 4 ∧ (4:ℤ) ∣ valB h d v w ∧
    (8:ℤ) ∣ valC h d v w ∧
    ratio h = (↑(valA h d v w * valC h d v w - valB h d v w ^2) : ZMod 128) := by
  obtain ⟨hx,hy,_,hc1⟩:=solve hh hd hv hw hu ht v2 v3
  let j:=h/2-1
  have hn : 4*h=8*j+8:=by unfold j;omega
  obtain ⟨f⟩ : Nonempty (DiatomicRay.Frame (4*h)) := hn.symm ▸ DiatomicRay.frame j
  have a : (8:ℤ) ∣ valA h d v w - 4:=firstLow f _ hx
  obtain ⟨u,v',p,e⟩:=normPair j
  obtain ⟨hf,hg,hl,hf1,hg0,hg1⟩:=pairData p hn
  obtain ⟨kb,kc⟩:=pairNorm p hn e
  obtain ⟨q,r⟩:=lowFromBinary (by omega) hx hy hc1 hf hg hl hf1 hg0 hg1 (atC _ _) kb kc
  exact ⟨by omega,a,q,r,projected hh hd hv hw hu ht v2 v3 (by omega) q r⟩

end
end DiatomicSlot.Corner

namespace DiatomicSlot.Read
open DiatomicPair DiatomicLift
open DiatomicSecond (col ev)
open DiatomicRay (atN)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
local notation "M" => DiatomicOrigin.M

def loc (p : List ℕ) (i : ℕ) := DiatomicPair.S p (fun j => if j=i then 1 else 0)

def ra (d : ℕ) (u v : List ℕ) : ℤ :=
  (-4) * M u u 2 +
  (-4 - 8*(d:ℤ)) * M u u 3 +
  (-4 - 8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 4 +
  (-8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 5 +
  (-4*(d:ℤ)^2) * M u u 6 +
  (-4) * M u v 2 +
  (-12*(d:ℤ)) * M u v 3 +
  (4 - 8*(d:ℤ) - 8*(d:ℤ)^2) * M u v 4 +
  (8 - 4*(d:ℤ) - 8*(d:ℤ)^2) * M u v 5 +
  (4 + 8*(d:ℤ) - 8*(d:ℤ)^2) * M u v 6 +
  (4*(d:ℤ)) * M u v 7 +
  (-1) * M v v 2 +
  (1 - 4*(d:ℤ)) * M v v 3 +
  (2 - 4*(d:ℤ)^2) * M v v 4 +
  (1 + 4*(d:ℤ) - 4*(d:ℤ)^2) * M v v 5 +
  (-2 + 8*(d:ℤ) - 4*(d:ℤ)^2) * M v v 6 +
  (-3 + 4*(d:ℤ)) * M v v 7 +
  (-1) * M v v 8

def rb (d : ℕ) (u v : List ℕ) : ℤ :=
  (-4) * M u u 1 +
  (-4 - 8*(d:ℤ)) * M u u 2 +
  (-4 - 8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 3 +
  (-8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 4 +
  (-4*(d:ℤ)^2) * M u u 5 +
  (-4) * M u v 1 +
  (-4 - 16*(d:ℤ)) * M u v 2 +
  (-4 - 20*(d:ℤ) - 12*(d:ℤ)^2) * M u v 3 +
  (-4 - 24*(d:ℤ) - 16*(d:ℤ)^2) * M u v 4 +
  (-4 - 12*(d:ℤ) - 20*(d:ℤ)^2) * M u v 5 +
  (-4 - 8*(d:ℤ) - 8*(d:ℤ)^2) * M u v 6 +
  (-4*(d:ℤ) - 4*(d:ℤ)^2) * M u v 7 +
  (-1) * M v v 1 +
  (-1 - 6*(d:ℤ)) * M v v 2 +
  (-6*(d:ℤ) - 8*(d:ℤ)^2) * M v v 3 +
  (1 - 4*(d:ℤ) - 12*(d:ℤ)^2) * M v v 4 +
  (4 + 2*(d:ℤ) - 16*(d:ℤ)^2) * M v v 5 +
  (5 + 4*(d:ℤ) - 8*(d:ℤ)^2) * M v v 6 +
  (5 + 2*(d:ℤ) - 4*(d:ℤ)^2) * M v v 7 +
  (2 + 2*(d:ℤ)) * M v v 8 +
  (8) * loc u 0 +
  (4) * loc v 0

def rc (d : ℕ) (u v : List ℕ) : ℤ :=
  (-4) * M u u 0 +
  (-4 - 8*(d:ℤ)) * M u u 1 +
  (-4 - 8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 2 +
  (-8*(d:ℤ) - 4*(d:ℤ)^2) * M u u 3 +
  (-4*(d:ℤ)^2) * M u u 4 +
  (-4) * M u v 0 +
  (-8 - 20*(d:ℤ)) * M u v 1 +
  (-4 - 32*(d:ℤ) - 16*(d:ℤ)^2) * M u v 2 +
  (-36*(d:ℤ) - 24*(d:ℤ)^2) * M u v 3 +
  (4 - 16*(d:ℤ) - 32*(d:ℤ)^2) * M u v 4 +
  (-4*(d:ℤ) - 16*(d:ℤ)^2) * M u v 5 +
  (-8*(d:ℤ)^2) * M u v 6 +
  (-1) * M v v 0 +
  (-3 - 8*(d:ℤ)) * M v v 1 +
  (-2 - 20*(d:ℤ) - 16*(d:ℤ)^2) * M v v 2 +
  (1 - 20*(d:ℤ) - 32*(d:ℤ)^2) * M v v 3 +
  (6 - 12*(d:ℤ) - 52*(d:ℤ)^2) * M v v 4 +
  (13 + 4*(d:ℤ) - 44*(d:ℤ)^2) * M v v 5 +
  (15 + 4*(d:ℤ) - 32*(d:ℤ)^2) * M v v 6 +
  (12 + 4*(d:ℤ) - 12*(d:ℤ)^2) * M v v 7 +
  (4 - 4*(d:ℤ)^2) * M v v 8 +
  (8*(d:ℤ)) * loc u 0 +
  (8) * loc u 1 +
  (4 + 16*(d:ℤ)) * loc v 0 +
  (4) * loc v 1

variable {n h : ℕ} {u v : List ℕ}

def k2 (x y : Fin n → ℤ) := 2 * DiatomicRay.K x y
lemma k2l (x y z : Fin n → ℤ) : k2 (x+y) z = k2 x z + k2 y z := by
  simp only [k2,DiatomicRay.K,DiatomicRay.left,mul_add]
lemma k2r (x y z : Fin n → ℤ) : k2 x (y+z) = k2 x y + k2 x z := by
  simp only [k2,DiatomicRay.K,DiatomicRay.right,mul_add]
lemma k2ls (x y : Fin n → ℤ) (a : ℤ) : k2 (a • x) y = a*k2 x y := by
  simp only [k2,DiatomicRay.K,DiatomicRay.ls]; ring
lemma k2rs (x y : Fin n → ℤ) (a : ℤ) : k2 x (a • y) = a*k2 x y := by
  simp only [k2,DiatomicRay.K,DiatomicRay.rs]; ring

lemma mflip (v u : List ℕ) (i : ℕ) : M v u i = M u v i := DiatomicPair.symmetric _ _ _

lemma k2col {r l : ℕ} (hu : Bound h u) (hv : Bound h v) (hr : r ≤ 3) (hl : l ≤ 3) :
    k2 (col (4*h) u r) (col (4*h) v l) =
      M u v (r+l) + M u v (r+l+1) + M u v (r+l+2) := by
  unfold k2 DiatomicRay.K DiatomicRep.B
  rw [DiatomicRay.eval,Corner.colEval hv hl (fun i => ev t (col (4*h) u r) (i+0))]
  simp only [DiatomicRep.b,Nat.add_zero,Corner.evT hu hr,T,DiatomicOrigin.M,L,← S_add,← S_mul]
  rw [S_swap u v]
  congr 1
  funext j
  congr 1
  funext i
  rw [show i+(j+l+r)=i+j+(r+l) by omega]
  simp only [← Nat.add_assoc,two]

lemma splitCol (n i : ℕ) (u v : List ℕ) :
    col n (u++v) i = col n u i + col n v i := by
  ext k
  simp only [col,S_app,Pi.add_apply]

lemma getCol (hh : 0<h) (p : List ℕ) {i j : ℕ} (hj : j≤1) :
    atN (col (4*h) p i) j = if i≤j then loc p (j-i) else 0 := by
  rw [atN,dif_pos (show j < 4*h by omega)]
  induction p with
  | nil => simp [col,loc]
  | cons k p ih =>
    simp only [col,loc,S_cons] at ih ⊢
    rw [ih]
    split_ifs <;> omega

lemma xx (n d : ℕ) (u v : List ℕ) :
    Corner.X n d v (u++v) =
      (2:ℤ) • col n u 1 + (2*(d:ℤ)) • col n u 2 +
      col n v 1 + (2*(d:ℤ)-1) • col n v 2 + (-1:ℤ) • col n v 3 := by
  ext i
  simp only [Corner.X,splitCol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma yy (n d : ℕ) (u v : List ℕ) :
    Corner.Y n d v (u++v) =
      (2:ℤ) • col n u 0 + (2*(d:ℤ)) • col n u 1 +
      col n v 0 + (1+4*(d:ℤ)) • col n v 1 +
      (1+2*(d:ℤ)) • col n v 2 + (2+2*(d:ℤ)) • col n v 3 := by
  ext i
  simp only [Corner.Y,splitCol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma twoA (x : Fin n → ℤ) :
    2*DiatomicRay.fst 1 x = 4*atN x 0 - k2 x x := by
  simp only [DiatomicRay.fst,k2,DiatomicRay.K]; ring
lemma twoB (x y : Fin n → ℤ) :
    2*DiatomicRay.off 1 x y = 2*(atN x 1+atN y 0) - k2 x y := by
  simp only [DiatomicRay.off,k2,DiatomicRay.K]; ring
lemma twoC (x y : Fin n → ℤ) :
    2*DiatomicRay.snd 1 x y = 4*atN x 1 - k2 x x + 4*k2 y x := by
  simp only [DiatomicRay.snd,k2,DiatomicRay.K]; ring

lemma valA (hh : 0<h) (hu : Bound h u) (hv : Bound h v) (d : ℕ) :
    ra d u v = 2*DiatomicRay.fst 1 (Corner.X (4*h) d v (u++v)) := by
  rw [twoA,xx]
  simp (disch:=decide) only [ra,k2l,k2r,k2ls,k2rs,k2col hu hu,k2col hv hu,k2col hu hv,
    k2col hv hv,mflip v u,DiatomicRay.getAdd,DiatomicRay.getMul,getCol hh,
    Nat.reduceAdd,if_pos,if_neg,Nat.reduceSub]
  ring

lemma valB (hh : 0<h) (hu : Bound h u) (hv : Bound h v) (d : ℕ) :
    rb d u v = 2*DiatomicRay.off 1 (Corner.X (4*h) d v (u++v)) (Corner.Y (4*h) d v (u++v)) := by
  rw [twoB,xx,yy]
  simp (disch:=decide) only [rb,k2l,k2r,k2ls,k2rs,k2col hu hu,k2col hv hu,k2col hu hv,
    k2col hv hv,mflip v u,DiatomicRay.getAdd,DiatomicRay.getMul,getCol hh,
    Nat.reduceAdd,if_pos,if_neg,Nat.reduceSub]
  ring

lemma valC (hh : 0<h) (hu : Bound h u) (hv : Bound h v) (d : ℕ) :
    rc d u v = 2*DiatomicRay.snd 1 (Corner.Y (4*h) d v (u++v)) (Corner.C (4*h) v) := by
  rw [twoC,yy,Corner.C]
  simp (disch:=decide) only [rc,k2l,k2r,k2ls,k2rs,k2col hu hu,k2col hv hu,k2col hu hv,
    k2col hv hv,mflip v u,DiatomicRay.getAdd,DiatomicRay.getMul,getCol hh,
    Nat.reduceAdd,if_pos,if_neg,Nat.reduceSub]
  ring

lemma vals (hh : 0<h) (hu : Bound h u) (hv : Bound h v) (d : ℕ) :
    ra d u v = 2*DiatomicRay.fst 1 (Corner.X (4*h) d v (u++v)) ∧
    rb d u v = 2*DiatomicRay.off 1 (Corner.X (4*h) d v (u++v)) (Corner.Y (4*h) d v (u++v)) ∧
    rc d u v = 2*DiatomicRay.snd 1 (Corner.Y (4*h) d v (u++v)) (Corner.C (4*h) v) :=
  ⟨valA hh hu hv d,valB hh hu hv d,valC hh hu hv d⟩

end DiatomicSlot.Read

namespace DiatomicSlot.Pack
open DiatomicPair DiatomicLift
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

def coordA (z : Bits) (p : Triple) :=
  Read.ra z.right.e (p.right z).u (p.right z).v
def coordB (z : Bits) (p : Triple) :=
  Read.rb z.right.e (p.right z).u (p.right z).v
def coordC (z : Bits) (p : Triple) :=
  Read.rc z.right.e (p.right z).u (p.right z).v

def Report (k : ℕ) (z : Bits) (p : Triple) := ∃ a b c : ℤ,
    coordA z p = 2*a ∧ coordB z p = 2*b ∧ coordC z p = 2*c ∧
    8 ∣ a-4 ∧ 4 ∣ b ∧ 8 ∣ c ∧
    Corner.ratio (2*k+1+1) = ((a*c-b^2:ℤ) : ZMod 128)

lemma report {k : ℕ} {z : Bits} {p : Triple} (h : Frame k z p) : Report k z p := by
  have g := h.right
  have hu := g.bu.inc (Nat.le_succ _)
  have hw := hu.add g.bv
  have hw' := Low.wing g.pos g.ok.1 g.u.lo g.v.lo
  have h2 := g.v.t2
  have h3 := g.v.lo.per 3 (by omega) (by omega)
  have hs : s (3+1) = 1 := (even 2).trans ((even 1).trans b1)
  rw [hs] at h3
  obtain ⟨_,a,b,c,r⟩ := Corner.value (by omega) g.ok.2.2.2.1 g.bv hw g.v.toCore hw'
    (by omega) h3 (by omega)
  obtain ⟨x,y,w⟩ := Read.vals (by omega) hu g.bv z.right.e
  exact ⟨_,_,_,x,y,w,a,b,c,r⟩

end DiatomicSlot.Pack

theorem stern_diatomic_internal_corner_moments {k : ℕ} {z : DiatomicSlot.Bits} {p : DiatomicSlot.Triple} (h : DiatomicSlot.Frame k z p) :
    DiatomicSlot.Pack.Report k z p := by exact DiatomicSlot.Pack.report h
