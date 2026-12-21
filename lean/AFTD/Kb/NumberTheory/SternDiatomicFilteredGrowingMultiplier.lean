import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSixteenMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthDifference
import AFTD.Kb.NumberTheory.DyadicStepFromThreeBounds
import AFTD.Kb.NumberTheory.DyadicFourthDifferenceOfCorner
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondDifference
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_growing_multiplier

Topic: elementary_number_theory   Node: bbab1a5a935f

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For every m,t,r,a in ℕ assume t+8 ≤ 2^(r+1) and (t+9)*(r+1) ≤ a. Set M=2^(t+8). Use the function sternDiatomic from the knowledge base. For j in ℕ compute the natural number (sternDiatomic j + sternDiatomic (j+1) + sternDiatomic (j+2)) / 2 by floor division in ℕ. Then cast this natural number to the ring ZMod M and call it b(j). For h,k in ℕ let H(h,k) be the determinant in that ring of the matrix with entries b(i+j+h) for i,j in Fin k using natural indices. For u in ℕ let n=4*(2^(u+1)*(m+1)) and define R(u) = H(4,n−2) * Ring.inverse(H(0,n)), a product in ZMod M with n−2 taken in ℕ. Then R(a+2^(t+1)) = (1+2^(t+2))*R(a) in ZMod M.
-/

namespace DiatomicRatioScale
open DiatomicState DiatomicBatch DiatomicCube.Scheme
open DiatomicRay (gap oddD)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3400
abbrev A (p : ℕ) := DiatomicState.Z p
def cut (p q : ℕ) (h : q≤p) : A p →+* A q :=
  ZMod.castHom (pow_dvd_pow (2:ℕ) (Nat.succ_le_succ h)) _
lemma recover {p q d : ℕ} (f : A p →+* A q) (hd : d≤q+1) {x : A p}
    (e : (2:A q)^d ∣ f x) : (2:A p)^d ∣ x := by
  obtain ⟨z,hz⟩:=e
  let y:=x-(2:A p)^d*z.val
  have k : f y=0 := by
    rw [show y=x-(2:A p)^d*z.val from rfl,map_sub,map_mul,map_pow,map_ofNat,map_natCast,
      ZMod.natCast_zmod_val,hz,sub_self]
  have b : (y.val:A q)=0:=by rw [←map_natCast f,ZMod.natCast_zmod_val,k]
  have n : 2^d ∣ y.val := (pow_dvd_pow _ hd).trans ((ZMod.natCast_eq_zero_iff _ _).mp b)
  have a:=Nat.cast_dvd_cast (α:=A p) n
  rw [Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] at a
  simpa only [y,sub_add_cancel] using dvd_add a (dvd_mul_right ((2:A p)^d) (z.val:A p))
lemma down {p q d : ℕ} (f : A p →+* A q) {x : A p} (e : (2:A p)^d ∣ x) :
    (2:A q)^d ∣ f x := by
  obtain ⟨z,rfl⟩:=e
  rw [map_mul,map_pow,map_ofNat]
  exact dvd_mul_right _ _
lemma upgrade (z : (p : ℕ) → A p)
    (h : ∀ (p q : ℕ) (hp : q≤p), cut p q hp (z p)=z q)
    (p q d : ℕ) (hd : d≤q+1) (hz : (2:A q)^d ∣ z q) :
    (2:A p)^d ∣ z p := by
  rcases le_total q p with hq|hp
  · apply recover (cut p q hq) hd
    rwa [h]
  · rw [←h q p hp]
    exact down _ hz
def ray (m a p : ℕ) := Q p (order m (a+1))
lemma reduceRay (m a p q : ℕ) (h : q≤p) : cut p q h (ray m a p)=ray m a q := by
  let f:=cut p q h
  let n:=order m (a+1)
  let M (r t : ℕ) (i : ℕ) := Matrix.of fun u v : Fin t =>
    (DiatomicBinary.half (u.val+v.val+i):A r)
  have top (t i : ℕ) : f (M p t i).det=(M q t i).det := by
    rw [RingHom.map_det]
    congr 1
    ext j k
    simp [M,RingHom.mapMatrix_apply]
  have bot : f (K p n).det=(K q n).det := by simpa [M,K] using top n 0
  have inv : f (Ring.inverse (K p n).det)=Ring.inverse (K q n).det := by
    apply (regOrd q m (a+1)).mul_left_inj.mp
    change f _ * (K q n).det = _ * (K q n).det
    rw [Ring.inverse_mul_cancel _ (regOrd q m (a+1)),←bot,←map_mul,
      Ring.inverse_mul_cancel _ (regOrd p m (a+1)),map_one]
  exact (map_mul f _ _).trans (congrArg₂ (· * ·) (top (n-2) 4) inv)

lemma raw (n p : ℕ) :
    Q p n=(gap (n-2) : A p)*Ring.inverse ((DiatomicRay.full n).det:A p) := by
  unfold Q
  have h (j k : ℕ) :
      (Matrix.of (fun u v : Fin k => (DiatomicBinary.half (u.val+v.val+j):A p))).det =
      ((LUMoment.hankel DiatomicRep.b j k).det:A p) := by
    change _=(Int.castRingHom (A p)) _
    rw [RingHom.map_det]
    congr 1
    ext u v
    simp [RingHom.mapMatrix_apply,LUMoment.hankel,DiatomicRep.b]
  have e : (K p n).det=((DiatomicRay.full n).det:A p) := by
    simpa [K,DiatomicRay.full] using h 0 n
  rw [e,h]
  rfl
lemma cmpFive (m a : ℕ) (ha : 2≤a) :
    (2:A 8)^8 ∣ ray m (a+2) 8 - 5*ray m a 8 := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le' ha
  let v:=2^r*(m+1)
  have vpos : 0<v:=by unfold v;positivity
  let n:=32*v
  have d : (256:ℤ) ∣ gap (4*n-2)*(DiatomicRay.full n).det-5*gap (n-2)*(DiatomicRay.full (4*n)).det := by
    have t:=crossStarter (v-1)
    rw [Nat.sub_add_cancel vpos] at t
    exact t
  have e : (2:A 8)^8 ∣ (gap (4*n-2):A 8)*(DiatomicRay.full n).det-
      5*(gap (n-2):A 8)*(DiatomicRay.full (4*n)).det := by
    have t:=Int.cast_dvd_cast (α:=A 8) _ _ d
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at t
    exact t
  rw [ray,ray,show order m (r+2+2+1)=4*n by unfold n v order;rw [show r+2+2+1=r+5 by omega,pow_add];ring,
    show order m (r+2+1)=n by unfold n v order;rw [show r+2+1=r+3 by omega,pow_add];ring,
    raw,raw]
  have f:=Ring.mul_inverse_cancel _ (unit9 (oddD (n:=n) (by unfold n;omega)))
  have g:=Ring.mul_inverse_cancel _ (unit9 (oddD (n:=4*n) (by unfold n;omega)))
  convert dvd_mul_of_dvd_left e (Ring.inverse ((DiatomicRay.full n).det:A 8) *
    Ring.inverse ((DiatomicRay.full (4*n)).det:A 8)) using 1
  linear_combination -(gap (4*n-2):A 8)*Ring.inverse ((DiatomicRay.full (4*n)).det:A 8)*f +
    5*(gap (n-2):A 8)*Ring.inverse ((DiatomicRay.full n).det:A 8)*g
end
end DiatomicRatioScale
namespace DiatomicRatioScale
open DiatomicState DiatomicBatch DiatomicCube.Scheme
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

def rays (m p : ℕ) : ℕ → A p := fun a=>ray m a p
def fd (m k a p : ℕ) := (fwdDiff (2:ℕ))^[k] (rays m p) a
lemma stepFD (m k a p : ℕ) : fd m (k+1) a p = fd m k (a+2) p-fd m k a p := by
  simp only [fd,Function.iterate_succ_apply',fwdDiff]
lemma reduceFD (m k a p q : ℕ) (h : q≤p) : cut p q h (fd m k a p)=fd m k a q := by
  induction k generalizing a with
  | zero => exact reduceRay m a p q h
  | succ k ih => rw [stepFD,stepFD,map_sub,ih,ih]
lemma cmpCurve (m a : ℕ) (ha : 3≤a) : (2:A 8)^9 ∣ fd m 2 a 8 := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le' ha
  let v:=2^r*(m+1)
  have vpos : 0<v:=by unfold v;positivity
  have c:=doneNine (v-1)
  rw [Nat.sub_add_cancel vpos] at c
  rw [stepFD,stepFD,stepFD]
  change _ ∣ ray m (r+3+2+2) 8 - ray m (r+3+2) 8 - (ray m (r+3+2) 8 - ray m (r+3) 8)
  simp only [ray,raw,show order m (r+3+2+2+1)=16*(64*v) by
    unfold order v;rw [show r+3+2+2+1=r+8 by omega,pow_add];ring,
    show order m (r+3+2+1)=4*(64*v) by unfold order v;rw [show r+3+2+1=r+6 by omega,pow_add];ring,
    show order m (r+3+1)=64*v by unfold order v;rw [show r+3+1=r+4 by omega,pow_add];ring]
  unfold normGap at c
  rw [show (2:A 8)^9=0 by decide,zero_dvd_iff]
  linear_combination c

lemma mixed (m p r a k : ℕ) (hp : p+1≤2^(r+1)) (ha : r+1+k*(r+1)≤a) :
    (2:A p)^k ∣ fd m k a p := by
  let l:=List.replicate k (1:ℕ)
  have hsum : l.sum=k:=by simp [l,List.sum_replicate]
  have e := stern_diatomic_filtered_mixed_differences m p r a l hp (by
    intro s hs
    have g : s=1:=(List.mem_replicate.mp hs).2
    omega) (by rwa [hsum])
  change (2:A p)^l.sum ∣ (l.foldr (fun s y u=>y (u+2^s)-y u) (rays m p)) a at e
  have eq (j : ℕ) :
      (List.replicate j (1:ℕ)).foldr (fun s (y : ℕ → A p) u=>y (u+2^s)-y u) (rays m p) =
      (fwdDiff (2:ℕ))^[j] (rays m p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ,List.foldr_cons,ih,Function.iterate_succ_apply']
      rfl
  rw [hsum,eq] at e
  exact e

lemma longer (m p b i : ℕ) (h : ∀ a, i≤a → (2:A p)^b ∣ fd m b a p)
    (k : ℕ) (hk : b≤k) : ∀ a, i≤a → (2:A p)^b ∣ fd m k a p := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    intro a ha
    rw [stepFD]
    exact dvd_sub (ih _ (by omega)) (ih _ ha)

lemma uniform (m t r a : ℕ) (hp : t+8≤2^(r+1)) (ha : (t+9)*(r+1)≤a)
    (h4 : ∀ b, a≤b → (2:A 10)^11 ∣ fd m 4 b 10) :
    ray m (a+2^(t+1)) (t+7)=(1+2^(t+2))*ray m a (t+7) := by
  have ag : 9≤a:=by nlinarith
  let p:=t+7
  have u : (256:A p) ∣ rays m p (a+2) - 5*rays m p a := by
    have v:=upgrade (fun q=>ray m (a+2) q-5*ray m a q)
      (fun q s h=>by rw [map_sub,map_mul,map_ofNat,reduceRay,reduceRay]) p 8 8 (by decide)
      (cmpFive m a (by omega))
    norm_num only [show (2:A p)^8=256 by norm_num] at v
    exact v
  have y : ∀ j, a≤j → (512:A p) ∣ fd m 2 j p := by
    intro j hj
    have z:=upgrade _ (reduceFD m 2 j) p 8 9 (by decide) (cmpCurve m j (by omega))
    rwa [show (512:A p)=2^9 by norm_num]
  have z : ∀ j, a≤j → (2048:A p) ∣ fd m 4 j p := by
    intro j hj
    have w:=upgrade _ (reduceFD m 4 j) p 10 11 (by decide) (h4 j hj)
    rwa [show (2048:A p)=2^11 by norm_num]
  have g:=dyadic_step_from_three_bounds (rays m p) a t u y z (by
    intro k _ _
    let b:=min k (t+8)
    apply longer m p b a _ k (min_le_left ..) a le_rfl
    intro j hj
    apply mixed m p r j b hp
    have b1 : b≤t+8:=min_le_right ..
    nlinarith)
  have nil : (2:A p)^(t+8)=0:=by
    change (2:ZMod (2^(t+8)))^(t+8)=0
    exact_mod_cast (ZMod.natCast_self (2^(t+8)))
  rw [nil,zero_dvd_iff,sub_eq_zero] at g
  exact g
end
end DiatomicRatioScale
namespace DiatomicRatioScale
open DiatomicRay DiatomicRep DiatomicCube DiatomicCube.Scheme DiatomicBatch Matrix
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
variable {n : ℕ}
lemma unit5 {L : ℤ} (ho : ¬2 ∣ L) : IsUnit (L:ZMod 32) := by
  simpa using (unit9 ho).map (ZMod.castHom (by decide : 32 ∣ 512) (ZMod 32))

lemma scaled (i j : Fin n) (L g : ℤ) (ho : ¬2 ∣ (full n).det)
    (h : (32:ℤ) ∣ (full n).det*g - L^2*(full n).adjugate i j) :
    (L:ZMod 32)^2*(DiatomicState.K 4 n)⁻¹ i j = g := by
  let f:=Int.castRingHom (ZMod 32)
  have t : f.mapMatrix (full n)=DiatomicState.K 4 n := by
    ext u v
    simp [full,f,DiatomicState.K,RingHom.mapMatrix_apply,LUMoment.hankel,DiatomicRep.b]
  have u : f ((full n).adjugate i j)=(DiatomicState.K 4 n).adjugate i j := by
    rw [←t,←RingHom.map_adjugate];rfl
  have c : f (full n).det=(DiatomicState.K 4 n).det := by rw [RingHom.map_det,t]
  have e:= (CharP.intCast_eq_zero_iff (ZMod 32) 32 _).mpr h
  change f _=0 at e
  rw [map_sub,map_mul,map_mul,map_pow,c,u,sub_eq_zero] at e
  have r : IsUnit (DiatomicState.K 4 n).det:=c ▸ (show IsUnit (f (full n).det) from unit5 ho)
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
  change _ * (f L ^2 * _) = _
  rw [←e,←mul_assoc,Ring.inverse_mul_cancel _ r,one_mul]
  rfl

def atCorner (p n : ℕ) (hn : 2≤n) (i j : Fin 2) :=
  (DiatomicState.K p n)⁻¹ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

lemma consFive {d : Frame n} (l : Lift d) (i : ℕ) (hn : 2 ≤ size n i) (h4 : size n i%4=0)
    (x y : Tree i) (sx : solve i x 1 0=true) (sy : solve i y 0 1=true) :
    let v:=(l.base.L:ZMod 32)^2
    let k:=atCorner 4 (size n i) hn
    v*k 0 0 = (face l.base i x x 0 0:ℤ) ∧
    v*k 0 1 = (face l.base i x y 0 1:ℤ) ∧
    v*k 1 1 = (cc l.base d.α i y:ℤ) := by
  let a : Fin (size n i):=⟨0,by omega⟩
  let b : Fin (size n i):=⟨1,by omega⟩
  let X:=pack l.base i x
  let Y:=pack l.base i y
  have hx : good X l.base.L 0:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sx z
  have hy : good Y l.base.L 1:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sy z
  have ho:=oddD h4
  have A:=near64 a a X X hx hx ho
  have B:=near64 a b X Y hx hy ho
  have C:=near128 b Y _ hy (chiOk l i) ho
  have g0 : 0<size n i:=by omega
  have g1 : 1<size n i:=by omega
  have eA : joint l.base.L X X a a=jentry l.base.L X X 0 0 := by simp [joint,jentry,atN,a,g0];ring
  have eB : joint l.base.L X Y a b=jentry l.base.L X Y 0 1 := by simp [joint,jentry,atN,a,b,g0,g1];ring
  have eC (w : Z (size n i)) : joint l.base.L Y w b b=jentry l.base.L Y w 1 1 :=
    by simp [joint,jentry,atN,b,g1];ring
  rw [eC] at C
  rw [eA] at A
  rw [eB] at B
  refine ⟨scaled a a _ _ ho ((show (32:ℤ) ∣ 64 by decide).trans A),
          scaled a b _ _ ho ((show (32:ℤ) ∣ 64 by decide).trans B),?_⟩
  simp only [cc,face,packT]
  apply scaled b b _ _ ho
  apply (show (32:ℤ) ∣ 128 by decide).trans
  exact C
end
end DiatomicRatioScale

namespace DiatomicRatioScale
open DiatomicRay DiatomicRep DiatomicCube DiatomicCube.Scheme DiatomicBatch
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

lemma triple (d : ℕ) (L : ZMod 32) (x y z : ℤ) (u v w : ZMod 32)
    (h : IsUnit L) (hx : (2:ℤ)^d ∣ x) (hy : (16:ℤ) ∣ y-x) (hz : (32:ℤ) ∣ z-2*y+x)
    (e : L*u=x) (f : L*v=y) (g : L*w=z) :
    (2:ZMod 32)^d ∣ u ∧ (2:ZMod 32)^4 ∣ v-u ∧ (2:ZMod 32)^5 ∣ w-v-(v-u) := by
  have a:=Int.cast_dvd_cast (α:=ZMod 32) _ _ hx
  have b:=Int.cast_dvd_cast (α:=ZMod 32) _ _ hy
  have c:=Int.cast_dvd_cast (α:=ZMod 32) _ _ hz
  push_cast at a b c
  refine ⟨h.dvd_mul_left.mp ?_,h.dvd_mul_left.mp ?_,h.dvd_mul_left.mp ?_⟩
  · rwa [e]
  · rwa [mul_sub,f,e,show (2:ZMod 32)^4=16 by decide]
  · rw [mul_sub,mul_sub,mul_sub,g,f,e,show (2:ZMod 32)^5=32 by decide]
    convert c using 1
    ring

def piece (m : ℕ) (i j : Fin 2) (p a : ℕ) := corner p m a i j
def valD (m : ℕ) (i j : Fin 2) (k a p : ℕ) :=
  (fwdDiff (2:ℕ))^[k] (piece m i j p) a
def baseForm (m a d : ℕ) (i j : Fin 2) :=
  (2:ZMod 32)^d ∣ valD m i j 0 a 4 ∧ (2:ZMod 32)^4 ∣ valD m i j 1 a 4 ∧
  (2:ZMod 32)^5 ∣ valD m i j 2 a 4
lemma lows (m a : ℕ) (ha : 3≤a) :
    baseForm m a 2 0 0 ∧ baseForm m a 3 0 1 ∧ baseForm m a 3 1 1 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le' ha
  let k:=2^s*(m+1)-1
  have hk : k+1=2^s*(m+1):=Nat.sub_add_cancel (show 0<2^s*(m+1) by positivity)
  obtain ⟨d,hd⟩:=alignedFrame k
  obtain ⟨l⟩:=lifted d hd
  let b:=l.base
  obtain ⟨ht,hv,hs⟩:=l.kExtra
  obtain ⟨sa,sc⟩:=l.sumD
  obtain ⟨hx,hp,ha,hy,hq,hb,hz,hr,hc⟩:=jump b d.α l.law (l.gram l.low l.high) ht hv hs sa sc
  have f:=consFive l 3 (by simp only [size];omega) (by simp only [size];omega) x3 y3 validx3 validy3
  have g:=consFive l 5 (by simp only [size];omega) (by simp only [size];omega) x5 y5 validx5 validy5
  have h:=consFive l 7 (by simp only [size];omega) (by simp only [size];omega) x7 y7 validx7 validy7
  have e (r : ℕ) : order m (s+r+1)=4*(2^s*2^(r+1))*(m+1) := by
    unfold order;rw [add_assoc,pow_add];ring
  have t : 8*k+8=8*(2^s*(m+1)) := by omega
  simp only [show size (8*k+8) 3=order m (s+3+1) by rw [e];simp only [size,t];ring] at f
  simp only [show size (8*k+8) 5=order m (s+5+1) by rw [e];simp only [size,t];ring] at g
  simp only [show size (8*k+8) 7=order m (s+7+1) by rw [e];simp only [size,t];ring] at h
  have u:=(unit5 (L:=l.base.L) d.odd).pow 2
  exact ⟨triple 2 _ _ _ _ _ _ _ u hx hy ((show (32:ℤ) ∣ 64 by decide).trans hz) f.1 g.1 h.1,
    triple 3 _ _ _ _ _ _ _ u hp hq hr f.2.1 g.2.1 h.2.1,
    triple 3 _ _ _ _ _ _ _ u ha hb ((show (32:ℤ) ∣ 128 by decide).trans hc) f.2.2 g.2.2 h.2.2⟩
end
end DiatomicRatioScale
namespace DiatomicRatioScale
open DiatomicState DiatomicBatch Matrix
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

lemma reduceVal (m : ℕ) (i j : Fin 2) (k a p q : ℕ) (h : q≤p) :
    cut p q h (valD m i j k a p)=valD m i j k a q := by
  induction k generalizing a with
  | zero =>
    let n:=order m (a+1)
    let f:=cut p q h
    have e : f.mapMatrix (K p n)=K q n := by
      ext u v
      simp [K,RingHom.mapMatrix_apply]
    have g : (K q n)⁻¹=f.mapMatrix (K p n)⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [←e,←map_mul,Matrix.nonsing_inv_mul _ (regOrd p m (a+1)),map_one]
    change f ((K p n)⁻¹ _ _)=(K q n)⁻¹ _ _
    rw [g];rfl
  | succ k ih =>
    have e (b s : ℕ) : valD m i j (k+1) b s=valD m i j k (b+2) s-valD m i j k b s := by
      simp only [valD,Function.iterate_succ_apply',fwdDiff]
    rw [e,e,map_sub,ih,ih]
lemma topMinor (m a p : ℕ) : ray m a p=piece m 0 0 p a * piece m 1 1 p a - piece m 0 1 p a ^ 2 := by
  have s : (K p (order m (a+1))).IsSymm := by
    ext i j
    simp [K,add_comm]
  rw [ray,ratio,sq]
  exact congrArg (fun z=>piece m 0 0 p a * piece m 1 1 p a-piece m 0 1 p a*z)
    (s.inv.apply _ _)

lemma shifted {R : Type} [CommRing R] (f : ℕ → R) (k a b : ℕ) :
    (fwdDiff (2:ℕ))^[k] (fun t=>f (a+t)) b=(fwdDiff (2:ℕ))^[k] f (a+b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',fwdDiff,ih,add_assoc]

lemma topBounds (m a : ℕ) (ha : 8≤a)
    (h4 : ∀ b, a≤b → (2:A 8)^8 ∣ valD m 0 0 4 b 8 ∧ (2:A 8)^7 ∣ valD m 0 1 4 b 8 ∧
      (2:A 8)^9 ∣ valD m 1 1 4 b 8) :
    (2:A 10)^11 ∣ fd m 4 a 10 := by
  let f (i j : Fin 2) (t : ℕ) := piece m i j 10 (a+t)
  have take (i j : Fin 2) (b k d p : ℕ) (hd : d≤p+1)
      (e : (2:A p)^d ∣ valD m i j k (a+b) p) :
      (2:A 10)^d ∣ (fwdDiff (2:ℕ))^[k] (f i j) b := by
    rw [show f i j=fun t=>piece m i j 10 (a+t) from rfl,shifted]
    exact upgrade _ (reduceVal m i j k (a+b)) 10 p d hd e
  have small (b : ℕ) := lows m (a+b) (by omega)
  have z:=dyadic_fourth_difference_of_corner (f 0 0) (f 0 1) (f 1 1) (by
    intro b
    obtain ⟨x,y,z⟩:=small b
    exact ⟨take 0 0 b 0 2 4 (by decide) x.1,take 0 1 b 0 3 4 (by decide) y.1,
           take 1 1 b 0 3 4 (by decide) z.1⟩) (by
    intro b
    obtain ⟨x,y,z⟩:=small b
    exact ⟨take 0 0 b 1 4 4 (by decide) x.2.1,take 0 1 b 1 4 4 (by decide) y.2.1,
           take 1 1 b 1 4 4 (by decide) z.2.1⟩) (by
    intro b
    obtain ⟨x,y,z⟩:=small b
    exact ⟨take 0 0 b 2 5 4 (by decide) x.2.2,take 0 1 b 2 5 4 (by decide) y.2.2,
           take 1 1 b 2 5 4 (by decide) z.2.2⟩) (by
    intro b
    obtain ⟨x,y,z⟩:=h4 (a+b) (by omega)
    exact ⟨take 0 0 b 4 8 8 (by decide) x,take 0 1 b 4 7 8 (by decide) y,
           take 1 1 b 4 9 8 (by decide) z⟩) 0
  have eq : (fun b=> f 0 0 b * f 1 1 b - f 0 1 b ^ 2)=fun b=>rays m 10 (a+b) :=
    funext (fun b=>(topMinor m (a+b) 10).symm)
  rw [eq,shifted,add_zero] at z
  exact z
end
end DiatomicRatioScale

theorem stern_diatomic_filtered_growing_multiplier (m t r a : ℕ)
    (hp : t+8≤2^(r+1)) (ha : (t+9)*(r+1)≤a) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod (2^(t+8)))
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun u : ℕ =>
      let n:=4*(2^(u+1)*(m+1))
      H 4 (n-2)*Ring.inverse (H 0 n)
    R (a+2^(t+1)) = (1+2^(t+2))*R a := by
  intro b H R
  apply DiatomicRatioScale.uniform m t r a hp ha
  intro u hu
  apply DiatomicRatioScale.topBounds m u (by nlinarith)
  intro v hv
  exact stern_diatomic_inverse_corner_fourth_difference m v (by nlinarith)
