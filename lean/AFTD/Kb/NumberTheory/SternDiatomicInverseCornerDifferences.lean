import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryPeriodicProductCorner
import AFTD.Kb.NumberTheory.BinaryPeriodicWordOperator
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicAdjugateWordDivisibility
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Physics.SpaceAddApply
import AFTD.Kb.Physics.SpaceSmulApply
import AFTD.Kb.Tcs.V
import AFTD.Kb.Physics.Space
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_inverse_corner_differences

Topic: elementary_number_theory   Node: 05567e0382a9

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Iterations of the parity split for the inverse corner of the half-filter.

Take q,d positive with 2^d≥q. At exponent u take order N=8(m+1)·2^u. Work in the integers modulo 2^q. The half-filter is the floor of half the sum of three consecutive diatomic values. For a list of positive exponents s with sum S, apply successive forward differences with steps 2^s in u. From u≥(S+1)d the result is divisible by 2^S for each of the four entries of the leading two by two block of the inverse unshifted half-filter Hankel matrix of order N.
-/

namespace DiatomicBatch
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
variable {p n m a : ℕ}
def order (m a : ℕ) := 4*(2^a*(m+1))
lemma regOrd (p m a : ℕ) : Reg p (order m a) := reg _ ⟨_,by exact Nat.succ_le_of_lt (by positivity : 0<2^a*(m+1)),rfl⟩
lemma nextOrd (m a : ℕ) : order m (a+1) = 2*order m a := by unfold order;rw [pow_succ];ring
def base (n : ℕ) := Matrix.of (fun i j : Fin n => (DiatomicBinary.half (i.val+j.val):ℤ))
def factor (n : ℕ) (b : Bool) :=
  Matrix.of (fun i j : Fin n => (sternDiatomic (i.val+j.val+(if b then 1 else 0)):ℤ)) * (base n).adjugate
def seqM (p n : ℕ) (w : List Bool) :=
  (w.map fun b => (K p n)⁻¹ * A p n b.toNat).prod
lemma transSeq (p n : ℕ) (w : List Bool) : (seqM p n w)ᵀ =
    Ring.inverse (K p n).det ^ w.length •
      (Int.castRingHom (Z p)).mapMatrix (w.reverse.map (factor n)).prod := by
  have a (b : Bool) : (A p n b.toNat)ᵀ=A p n b.toNat := by ext i j;simp [A,add_comm i.val j.val]
  have k : (K p n)ᵀ=K p n := by ext i j;simp [K,add_comm i.val j.val]
  have e : (Int.castRingHom (Z p)).mapMatrix (base n)=K p n := by
    ext i j
    simp [base,K,RingHom.mapMatrix_apply]
  have f (b : Bool) : (Int.castRingHom (Z p)).mapMatrix (factor n b) =
      A p n b.toNat*(K p n).adjugate := by
    rw [factor,map_mul,RingHom.map_adjugate,e]
    congr 1
    cases b <;> ext i j <;> simp [A,RingHom.mapMatrix_apply]
  induction w with
  | nil => simp [seqM]
  | cons b w ih =>
    change ((K p n)⁻¹ * A p n b.toNat * seqM p n w)ᵀ = _
    rw [transpose_mul,ih,transpose_mul,a,transpose_nonsing_inv,k,Matrix.inv_def,
      List.reverse_cons,List.map_append,List.prod_append,map_mul,List.map_singleton,List.prod_singleton,
      f,List.length_cons,pow_succ (Ring.inverse (K p n).det) w.length,mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
lemma seqRun (w : List Bool) (x : V p n) :
    run w.reverse x=seqM p n w *ᵥ x := by
  induction w with
  | nil => simp [run,seqM]
  | cons b w ih =>
    rw [List.reverse_cons,run_append,ih]
    simp only [run,step,solve,mulVec_mulVec,seqM,List.map_cons,List.prod_cons,Matrix.mul_assoc]
lemma firstDiv (p : ℕ) (w : List Bool) (hw : w.length≤2^a)
    (i : Fin (order m a)) (hi : i.val=0) (j : Fin (order m a)) :
    (2:Z p)^w.length ∣ seqM p (order m a) w i j := by
  have d : (2:ℤ)^w.length ∣ (w.reverse.map (factor (order m a))).prod j i := by
    simpa only [List.length_reverse,order,factor,base,DiatomicBinary.half] using!
      (stern_diatomic_adjugate_word_divisibility a m w.reverse (by simpa) j i).2 hi
  obtain ⟨z,hz⟩:=d
  change _ ∣ (seqM p (order m a) w)ᵀ j i
  rw [transSeq,Matrix.smul_apply,smul_eq_mul]
  apply dvd_mul_of_dvd_right
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,hz,map_mul,map_pow,map_ofNat]
  exact dvd_mul_right _ _
lemma obsDiv (w : List Bool) (hp : p+1≤2^a) (i : Fin (order m a)) (hi : i.val=0)
    (x : V p (order m a)) : (2:Z p)^w.length ∣ run w.reverse x i := by
  have t (v : List Bool) (hv : v.length≤2^a) (y : V p (order m a)) :
      (2:Z p)^v.length ∣ run v.reverse y i := by
    rw [seqRun,Matrix.mulVec,dotProduct]
    exact Finset.dvd_sum (fun j _=>dvd_mul_of_dvd_left (firstDiv p v hv i hi j) _)
  by_cases h : w.length≤2^a
  · exact t w h x
  have g := t (w.take (p+1)) (by simp only [List.length_take];omega) (run (w.drop (p+1)).reverse x)
  rw [List.length_take,min_eq_left (by omega),←run_append,←List.reverse_append,List.take_append_drop,
    show (2:Z p)^(p+1)=0 by exact_mod_cast (ZMod.natCast_self (2^(p+1))),zero_dvd_iff] at g
  rw [g]
  exact dvd_zero _
def zeroI (m a : ℕ) : Fin (order m a) := ⟨0,by unfold order;positivity⟩
def moment (p m a : ℕ) (w : List Bool) : Z p :=
  run w.reverse (solve (unitV p (zeroI m a))) (zeroI m a)
def corner (p m a : ℕ) (i j : Fin 2) : Z p :=
  let k (t : Fin 2) : Fin (order m (a+1)) := ⟨t.val,by
    have h : 0<2^(a+1)*(m+1):=by positivity
    unfold order;omega⟩
  (K p (order m (a+1)))⁻¹ (k i) (k j)
def Valid (F : (ℕ → Z p) → Z p) :=
  ∃ (ι : Type) (_ : Finite ι) (u : ι → ℕ) (L : Weight p ι), ∀ x, F x=L (fun t=>x (u t))
def Seen (F : (ℕ → Z p) → Z p) (m a e : ℕ) (f : Bits) :=
  ∀ w : List Bool, Bit (e+w.length) (F (fun b=>moment p m (a+b) w)) (f w)
variable {F : (ℕ → Z p) → Z p} {e : ℕ} {f : Bits}
lemma move (v : Valid F) (h : Seen F m a e f) :
    Seen F m (a+1) e (BinaryMoment.step f) := by
  obtain ⟨ι,inst,u,L,eq⟩:=v
  let N:=fun t=>order m (a+u t)
  let i : Index N:=fun t=>zeroI m (a+u t)
  have g : See L i e (first p i) f := by
    intro w
    have b:=h w
    rw [eq] at b
    exact b
  have k : ∀ t, Reg p (2*N t) := by
    intro t;unfold N;rw [←nextOrd];exact regOrd ..
  have z:=stern_diatomic_moment_doubling L i (fun t=>regOrd ..) k g
  have evmoment (b : ℕ) (w : List Bool) : moment p m (a+1+b) w=
      run w.reverse (solve (unitV p (ev (zeroI m (a+b))))) (ev (zeroI m (a+b))) := by
    rw [show a+1+b=a+b+1 by omega]
    let atN := fun (n : ℕ) (hn : 0<n) => run w.reverse (solve (unitV p (⟨0,hn⟩ : Fin n))) ⟨0,hn⟩
    change atN (order m (a+b+1)) (by unfold order;positivity)=_
    simp only [nextOrd]
    rfl
  intro w
  rw [eq]
  simp only [evmoment]
  exact z w

lemma collect (v : Valid F) (h : Seen F m a e f) (i j : Fin 2) :
    (2:Z p)^e ∣ F (fun b=>corner p m (a+b) i j) := by
  obtain ⟨ι,inst,u,L,eq⟩:=v
  let N:=fun t=>order m (a+u t)
  let z : Index N:=fun t=>zeroI m (a+u t)
  have g : See L z e (first p z) f := by
    intro w
    have b:=h w
    rw [eq] at b
    exact b
  have k : ∀ t, Reg p (2*N t) := by
    intro t;unfold N;rw [←nextOrd];exact regOrd ..
  obtain ⟨x,y⟩:=doubleSeed (fun t=>regOrd ..) k g
  have d {w : Space p N} {f : Bits} (s : See L z e w f) : (2:Z p)^e ∣ L (fun t=>w t (z t)) := by
    obtain ⟨u,hu,_⟩:=s []
    exact ⟨u,hu⟩
  have r {n : ℕ} (i j : Fin n) : (K p n)⁻¹ i j=solve (unitV p j) i := by
    have q : unitV p j=Pi.single j 1 := by funext t;simp [unitV,Pi.single_apply]
    simp [solve,q,mulVec_single_one]
  rw [eq]
  let atN := fun (n : ℕ) (hn : 2≤n) (i j : Fin 2) =>
    (K p n)⁻¹ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  have cf (b : ℕ) (i j : Fin 2) :
      corner p m b i j=atN (2*order m b) (by
        have h : 0<order m b:=by unfold order;positivity
        omega) i j := by
    have h : 0<2^(b+1)*(m+1):=by positivity
    change atN (order m (b+1)) (by unfold order;omega) i j=_
    simp only [nextOrd]
  simp only [cf,atN,r]
  fin_cases i <;> fin_cases j
  · exact d x.1
  · exact d y.1
  · exact d x.2
  · exact d y.2
end
end DiatomicBatch

namespace DiatomicBatch
open DiatomicState Function
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
variable {p m a c e t : ℕ} {f g : Bits} {F : (ℕ → Z p) → Z p}
def diff (s : ℕ) (F : (ℕ → Z p) → Z p) (x : ℕ → Z p) := F (fun b=>x (2^s+b))-F x
lemma dv (v : Valid F) (s : ℕ) : Valid (diff s F) := by
  obtain ⟨ι,inst,u,L,eq⟩:=v
  let M : Weight p (Bool × ι) := {
    toFun:=fun x=>L (fun i=>x (true,i))-L (fun i=>x (false,i))
    map_add':=by
      intro x y
      have h (b : Bool) : (fun i=>(x+y) (b,i))=(fun i=>x (b,i))+(fun i=>y (b,i)):=rfl
      rw [h,h,map_add,map_add];abel
    map_smul':=by
      intro r x
      have h (b : Bool) : (fun i=>(r • x) (b,i))=r • (fun i=>x (b,i)):=rfl
      rw [h,h,map_smul,map_smul,RingHom.id_apply,smul_sub] }
  refine ⟨Bool × ι,inferInstance,fun i=>if i.1 then 2^s+u i.2 else u i.2,M,fun x=>?_⟩
  rw [diff,eq,eq]
  rfl
lemma travel (v : Valid F) (h : Seen F m a e f) (t : ℕ) :
    Seen F m (a+t) e (BinaryMoment.step^[t] f) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
    exact move v ih
lemma period (r s : ℕ) (f : Bits) (w : List Bool) (hw : w.length≤2^(r+1)) :
    BinaryMoment.step^[r+1+2^(s+1)] f w=BinaryMoment.step^[r+1] f w := by
  have a (l : ℕ) : BinaryMoment.step^[r+1+2*l] f w=BinaryMoment.step^[r+1] f w := by
    induction l with
    | zero => simp
    | succ l ih =>
      have d:=binary_periodic_word_operator r (BinaryMoment.step^[2*l] f) w hw
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at d
      rw [show r+1+2*(l+1)=r+1+2+2*l by omega,d,ih]
  rw [pow_succ']
  exact a _

lemma promote {x : List Bool → Z p}
    (g : ∀ w, Bit (e+w.length) (x w) (f w)) (h : ∀ w : List Bool, w.length≤p → f w=0) :
    ∃ t : Bits, ∀ w : List Bool, Bit (e+1+w.length) (x w) (t w) := by
  have d (w : List Bool) : Bit (e+w.length) (x w) 0 := by
    by_cases u : w.length≤p
    · rw [←h w u];exact g w
    · exact (g w).any (by omega)
  choose t ht using fun w=>(d w).promote
  refine ⟨t,fun w=>?_⟩
  rw [show e+1+w.length=e+w.length+1 by omega]
  exact ht w

lemma increase (v : Valid F) (h : Seen F m a e f) (r : ℕ) (hp : p+1≤2^(r+1)) (s : ℕ) :
    ∃ g, Seen (diff (s+1) F) m (a+(s+1)*(r+1)) (e+(s+1)) g := by
  induction s with
  | zero =>
    simp only [zero_add,one_mul]
    have u:=travel v h (r+1)
    have y:=travel v h (r+1+2^(0+1))
    unfold Seen
    refine promote (f:=BinaryMoment.step^[r+1+2^(0+1)] f + BinaryMoment.step^[r+1] f) ?_ ?_
    · intro w
      rw [diff]
      have z:=(y w).minus (u w)
      simp only [Nat.add_assoc] at z ⊢
      exact z
    · intro w hw
      rw [Pi.add_apply,period r 0 f w (by omega)]
      exact BinaryCorner.twice _
  | succ s ih =>
    obtain ⟨g,d⟩:=ih
    have u:=travel (dv v _) d (r+1)
    have y:=travel (dv v _) d (r+1+2^(s+1))
    let i:=a+(s+1)*(r+1)+(r+1)
    rw [Nat.succ_mul,←Nat.add_assoc a,←Nat.add_assoc e]
    unfold Seen
    refine promote (f:=BinaryMoment.step^[r+1+2^(s+1)] g + BinaryMoment.step^[r+1] g) ?_ ?_
    · intro w
      have z:=(y w).plus (u w)
      unfold diff at z ⊢
      have j : ∀ b, a+(s+1)*(r+1)+(r+1+2^(s+1))+(2^(s+1)+b)=i+(2^(s+1+1)+b) := by
        intro b;unfold i;rw [pow_succ _ (s+1)];omega
      have k : ∀ b, a+(s+1)*(r+1)+(r+1+2^(s+1))+b=i+(2^(s+1)+b) := by
        intro b;unfold i;omega
      simp only [j,k] at z
      unfold i at z
      rw [sub_add_sub_cancel] at z
      exact z
    · intro w hw
      rw [Pi.add_apply,period r s g w (by omega)]
      exact BinaryCorner.twice _

def form (p : ℕ) (l : List ℕ) : (ℕ → Z p) → Z p := l.foldr diff (fun x=>x 0)
lemma formValid (p : ℕ) (l : List ℕ) : Valid (form p l) := by
  induction l with
  | nil => exact ⟨Unit,inferInstance,fun _=>0,LinearMap.proj (),fun x=>rfl⟩
  | cons s l ih => exact dv ih s
lemma allForm (p m a r : ℕ) (hp : p+1≤2^(r+1)) (ha : r+1≤a) (l : List ℕ)
    (hl : ∀ s ∈ l, 0<s) :
    ∃ g, Seen (form p l) m (a+l.sum*(r+1)) l.sum g := by
  induction l with
  | nil =>
    have hb : p+1≤2^a := hp.trans (Nat.pow_le_pow_right (by decide) ha)
    choose t ht using fun w=>obsDiv w hb (zeroI m a) rfl (solve (unitV p (zeroI m a)))
    simp only [List.sum_nil,zero_mul,Nat.add_zero]
    refine ⟨fun w=>low p (t w),fun w=>⟨t w,?_,rfl⟩⟩
    rw [zero_add]
    exact ht w
  | cons s l ih =>
    obtain ⟨g,d⟩:=ih (fun i hi=>hl i (by simp [hi]))
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hl s (by simp)))
    rw [List.sum_cons,add_comm (k+1),add_mul,←Nat.add_assoc]
    exact increase (formValid p l) d r hp k

lemma shiftFold (l : List ℕ) (x : ℕ → Z p) (a : ℕ) :
    form p l (fun b=>x (a+b))=(l.foldr (fun s y i=>y (i+2^s)-y i) x) a := by
  induction l generalizing a with
  | nil => rfl
  | cons s l ih =>
    change form p l (fun b=>x (a+(2^s+b))) - form p l (fun b=>x (a+b)) = _
    rw [show (fun b=>x (a+(2^s+b)))=(fun b=>x (a+2^s+b)) by funext b;rw [Nat.add_assoc],ih,ih]
    rfl
end
end DiatomicBatch

theorem stern_diatomic_inverse_corner_differences (m p r a : ℕ) (l : List ℕ)
    (hp : p+1≤2^(r+1)) (hl : ∀ s ∈ l, 0<s)
    (ha : r+1+l.sum*(r+1)≤a) (i j : Fin 2) :
    let C := fun b : ℕ =>
      let n:=4*(2^(b+1)*(m+1))
      let B:=Matrix.of (fun u v : Fin n =>
        (((sternDiatomic (u.val+v.val)+sternDiatomic (u.val+v.val+1)+
          sternDiatomic (u.val+v.val+2))/2 : ℕ):ZMod (2^(p+1))))
      let k:=fun t : Fin 2 => (⟨t.val,by
        have h : 0<2^(b+1)*(m+1):=by positivity
        unfold n;omega⟩ : Fin n)
      B⁻¹ (k i) (k j)
    (2:ZMod (2^(p+1)))^l.sum ∣ (l.foldr (fun s y u => y (u+2^s) - y u) C) a := by
  intro C
  let d:=a-l.sum*(r+1)
  have hb : r+1≤d:=by unfold d;omega
  obtain ⟨f,h⟩:=DiatomicBatch.allForm p m d r hp hb l hl
  rw [show d+l.sum*(r+1)=a by unfold d;omega] at h
  let c:=fun b=>DiatomicBatch.corner p m b i j
  change _ ∣ (l.foldr (fun s y u => y (u+2^s) - y u) c) a
  rw [←DiatomicBatch.shiftFold]
  exact DiatomicBatch.collect (DiatomicBatch.formValid p l) h i j
