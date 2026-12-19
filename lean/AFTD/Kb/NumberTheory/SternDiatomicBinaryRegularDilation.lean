import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFourCoordinateTransfer
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_binary_regular_dilation

Topic: elementary_number_theory   Node: 6f5898abaaae

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper handles the unshifted case and checks bounded shifts. Proves that every regular binary half-filter determinant stays regular under any two or more simultaneous doublings of shift and order, with no restriction on the initial shift.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). Let b(j) be DiatomicBinary.half j, the natural number (s(j)+s(j+1)+s(j+2))/2. Write H(f,h,n) for LUMoment.hankel f h n, the square matrix of size n with entry f(h+i+j) at zero-based row i and column j. Let f be DiatomicBinary.b, obtained by reducing b modulo two. For all natural h,n,a, if det H(f,h,n) is nonzero over ZMod 2 then det H(f,2^(a+2)·h,2^(a+2)·n) is nonzero over ZMod 2.
-/

namespace DiatomicRep
open DiatomicResponse
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 2800
set_option linter.unusedSimpArgs false
abbrev s := DiatomicLift.s
abbrev b := DiatomicLift.t
abbrev Z (n : ℕ) := Fin n → ℤ

def Sc (x : ℤ) (v : F) := ∃ r : ℤ, x=4*r ∧ (r:F)=v
variable {x y : ℤ} {u v : F}
lemma Sc.add (a : Sc x u) (d : Sc y v) : Sc (x+y) (u+v) := by
  obtain ⟨r,rfl,rfl⟩:=a
  obtain ⟨t,rfl,rfl⟩:=d
  exact ⟨r+t,by ring,Int.cast_add _ _⟩
lemma Sc.mul (a : Sc x u) (k : ℤ) : Sc (k*x) ((k:F)*u) := by
  obtain ⟨r,rfl,rfl⟩:=a
  exact ⟨k*r,by ring,Int.cast_mul _ _⟩
lemma Sc.sub (a : Sc x u) (d : Sc y v) : Sc (x-y) (u+v) := by
  obtain ⟨r,rfl,rfl⟩:=a
  obtain ⟨t,rfl,rfl⟩:=d
  exact ⟨r-t,by ring,by rw [Int.cast_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (cancel _)]⟩
lemma Sc.zero (h : Sc 0 v) : v=0 := by
  obtain ⟨r,hr,rfl⟩:=h
  rw [show r=0 by omega,Int.cast_zero]

variable {n m h : ℕ}
def form (g : ℕ → ℤ) (f z : Z n) := ∑ i : Fin n, ∑ j : Fin n, g (i.val+j.val)*f i*z j
def A (h : ℕ) (i : ℕ) := s (i+h)
def B (h : ℕ) (i : ℕ) := b (i+h)
lemma formDot (g : ℕ → ℤ) (f z : Z n) :
    form g f z=DiatomicSecond.dot g f z := by
  rw [form,Finset.sum_comm]
  simp only [DiatomicSecond.dot,DiatomicSecond.ev,Finset.sum_mul]
lemma symm (g : ℕ → ℤ) (f z : Z n) : form g f z=form g z f := by
  rw [formDot,formDot,DiatomicSecond.symm]

def zip (f g : Z n) : Z (2*n) :=
  fun i => Sum.elim f g ((DiatomicBlocks.perm n).symm i)

lemma splitF (g : ℕ → ℤ) (f₀ f₁ z₀ z₁ : Z n) :
    form g (zip f₀ f₁) (zip z₀ z₁) =
    form (fun j => g (2*j)) f₀ z₀ + form (fun j => g (2*j+1)) f₀ z₁ +
    (form (fun j => g (2*j+1)) f₁ z₀ + form (fun j => g (2*j+2)) f₁ z₁) := by
  let e:=DiatomicBlocks.perm n
  have sf (a : Fin (2*n) → ℤ) :
      ∑ j, a j=(∑ j, a (e (.inl j)))+∑ j, a (e (.inr j)) := by
    rw [← e.sum_comp a,Fintype.sum_sum_type]
  have el (i : Fin n) : (e (.inl i)).val=2*i.val := rfl
  have er (i : Fin n) : (e (.inr i)).val=2*i.val+1 := rfl
  have zl (x y : Z n) (i : Fin n) : zip x y (e (.inl i))=x i := by
    simp [zip,e]
  have zr (x y : Z n) (i : Fin n) : zip x y (e (.inr i))=y i := by
    simp [zip,e]
  rw [form,sf]
  simp only [sf,el,er,zl,zr,Finset.sum_add_distrib,form,
    show ∀ i j : ℕ,2*i+2*j=2*(i+j) by intros;omega,
    show ∀ i j : ℕ,2*i+(2*j+1)=2*(i+j)+1 by intros;omega,
    show ∀ i j : ℕ,2*i+1+2*j=2*(i+j)+1 by intros;omega,
    show ∀ i j : ℕ,2*i+1+(2*j+1)=2*(i+j)+2 by intros;omega]

lemma blocks (h : ℕ) (f₀ f₁ z₀ z₁ : Z n) :
    form (A (2*h)) (zip f₀ f₁) (zip z₀ z₁) =
      form (A h) f₀ z₀ + (form (A h) f₀ z₁+form (A (h+1)) f₀ z₁) +
      ((form (A h) f₁ z₀+form (A (h+1)) f₁ z₀) + form (A (h+1)) f₁ z₁) ∧
    form (A (2*h+1)) (zip f₀ f₁) (zip z₀ z₁) =
      (form (A h) f₀ z₀+form (A (h+1)) f₀ z₀) + form (A (h+1)) f₀ z₁ +
      (form (A (h+1)) f₁ z₀ + (form (B h) f₁ z₁ + form (B h) f₁ z₁ - form (A h) f₁ z₁)) ∧
    form (B (2*h)) (zip f₀ f₁) (zip z₀ z₁) =
      (form (A h) f₀ z₀+form (A (h+1)) f₀ z₀) + (form (B h) f₀ z₁+form (A (h+1)) f₀ z₁) +
      (form (B h) f₁ z₀ + form (A (h+1)) f₁ z₀ +
       (form (B h) f₁ z₁ + form (B h) f₁ z₁ - form (A h) f₁ z₁)) := by
  have a0 (i : ℕ) : A (2*h) (2*i)=A h i := by
    rw [A,s,←mul_add,DiatomicLift.even];rfl
  have a1 (i : ℕ) : A (2*h) (2*i+1)=A h i+A (h+1) i := by
    simp only [A,show 2*i+1+2*h=2*(i+h)+1 by omega,DiatomicLift.odd,Nat.add_assoc i h]
  have a2 (i : ℕ) : A (2*h) (2*i+2)=A (h+1) i := by
    rw [A,s,show 2*i+2+2*h=2*(i+(h+1)) by omega,DiatomicLift.even];rfl
  have d0 (i : ℕ) : A (2*h+1) (2*i)=A (2*h) (2*i+1) := by unfold A;congr 1;omega
  have d1 (i : ℕ) : A (2*h+1) (2*i+1)=A (2*h) (2*i+2) := by unfold A;congr 1;omega
  have d2 (i : ℕ) : A (2*h+1) (2*i+2)=B h i+B h i-A h i := by
    rw [A,s,show 2*i+2+(2*h+1)=2*(i+h+1)+1 by omega,DiatomicLift.odd]
    have hh:=DiatomicLift.two (i+h)
    unfold A B s b
    rw [show i+h+1+1=i+h+2 by omega]
    omega
  have b0 (i : ℕ) : B (2*h) (2*i)=A h i+A (h+1) i := by
    simp only [A,B,b,s,←mul_add,DiatomicPair.t_even,Nat.add_assoc i h]
  have b1 (i : ℕ) : B (2*h) (2*i+1)=B h i+A (h+1) i := by
    simp only [A,B,b,s,show 2*i+1+2*h=2*(i+h)+1 by omega,DiatomicPair.t_odd,Nat.add_assoc i h]
  have b2 (i : ℕ) : B (2*h) (2*i+2)=B h i+B h i-A h i := by
    rw [B,b,show 2*i+2+2*h=2*(i+h+1) by omega,DiatomicPair.t_even]
    have hh:=DiatomicLift.two (i+h)
    unfold A B s b
    rw [show i+h+1+1=i+h+2 by omega]
    omega
  rw [splitF,splitF,splitF]
  simp only [form,d0,d1,d2,a0,a1,a2,b0,b1,b2,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,and_self]

structure Model {T : Type} (D : Board T) (h n : ℕ) (c : ℤ) (L : T → Z n) : Prop where
  cover : ∀ f : Z n, ∃ x, L x=c • f
  half : ∀ x, D.ok x → ∃ y, L x=2 • L y
  s0 : ∀ x y, Sc (form (A h) (L x) (L y)) (ip (D.P x) (D.P y))
  s1 : ∀ x y, Sc (form (A (h+1)) (L x) (L y)) (ip (E (D.P x)) (D.P y))
  t0 : ∀ x y, Sc (form (B h) (L x) (L y)) (D.B x y)

variable {T : Type} {D : Board T} {L : T → Z n} {c : ℤ}

def dbl (L : T → Z n) (x : T × T) := zip (L x.1) (L x.2)
lemma Model.next (m : Model D h n c L) :
    Model (DiatomicResponse.grow D) (2*h) (2*n) c (dbl L) := by
  constructor
  · intro f
    obtain ⟨x,hx⟩:=m.cover (fun j => f (DiatomicBlocks.perm n (.inl j)))
    obtain ⟨y,hy⟩:=m.cover (fun j => f (DiatomicBlocks.perm n (.inr j)))
    refine ⟨(x,y),?_⟩
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
    cases j <;> simp [dbl,zip,hx,hy]
  · intro x hx
    obtain ⟨a,ha⟩:=m.half _ hx.1
    obtain ⟨d,hd⟩:=m.half _ hx.2
    refine ⟨(a,d),?_⟩
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
    cases j <;> simp [dbl,zip,ha,hd]
  · rintro ⟨x,y⟩ ⟨z,w⟩
    rw [dbl,dbl,(blocks _ _ _ _ _).1]
    convert ((m.s0 x z).add ((m.s0 x w).add (m.s1 x w))).add
      (((m.s0 y z).add (m.s1 y z)).add (m.s1 y w)) using 1
    simp only [DiatomicResponse.grow,link,G,J,DiatomicResponse.flip,ip,DiatomicResponse.inner,E,e,Prod.fst_add,Prod.snd_add]
    grind
  · rintro ⟨x,y⟩ ⟨z,w⟩
    rw [dbl,dbl,(blocks _ _ _ _ _).2.1]
    convert (((m.s0 x z).add (m.s1 x z)).add (m.s1 x w)).add
      ((m.s1 y z).add (((m.t0 y w).add (m.t0 y w)).sub (m.s0 y w))) using 1
    simp only [DiatomicResponse.grow,link,G,J,DiatomicResponse.flip,ip,DiatomicResponse.inner,E,e,Prod.fst_add,Prod.snd_add,cancel]
    grind
  · rintro ⟨x,y⟩ ⟨z,w⟩
    rw [dbl,dbl,(blocks _ _ _ _ _).2.2]
    convert (((m.s0 x z).add (m.s1 x z)).add ((m.t0 x w).add (m.s1 x w))).add
      (((m.t0 y z).add (m.s1 y z)).add (((m.t0 y w).add (m.t0 y w)).sub (m.s0 y w))) using 1
    simp only [DiatomicResponse.grow,Bnext,link,ip,DiatomicResponse.inner,E,e,Prod.fst_add,Prod.snd_add,cancel]
    grind


lemma Model.regular (m : Model D h n c L) (hc : c≠0) (ok : Valid 0 D) :
    (LUMoment.hankel b h n).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hv
  obtain ⟨x,hx⟩:=m.cover v
  have hnx : L x i≠0 := by rw [hx,Pi.smul_apply,smul_eq_mul]; exact mul_ne_zero hc hi
  have hox : ∀ z, form (B h) (L x) (L z)=0 := by
    intro z
    rw [hx,formDot]
    apply Finset.sum_eq_zero
    intro j _
    have hj:=congrFun he j
    change (∑ k : Fin n, b (j.val+k.val+h)*v k)=0 at hj
    have e : DiatomicSecond.ev (B h) (c • v) j.val=c*(∑ k : Fin n,b (j.val+k.val+h)*v k) := by
      rw [DiatomicSecond.ev,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [B,Pi.smul_apply,smul_eq_mul,Nat.add_comm j.val]
      ring
    rw [e,hj,mul_zero,zero_mul]
  generalize hd : (L x i).natAbs=r
  clear hx
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    have hs : Sol D x 0 := by
      intro z
      rw [ip0]
      have e:=m.t0 x z
      rw [hox z] at e
      exact e.zero
    obtain ⟨y,hy⟩:=m.half x (ok x hs)
    have hn : L x i=2*L y i := by rw [hy,Pi.smul_apply];simp [two_mul]
    have lt : (L y i).natAbs<r := by omega
    apply ih _ lt y (by omega) _ rfl
    intro z
    have e:=hox z
    rw [hy] at e
    have ha : form (B h) (2 • L y) (L z)=2*form (B h) (L y) (L z) := by
      simp only [form,two_smul,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,two_mul]
    rw [ha] at e
    omega

lemma Model.nonzero (m : Model D h n c L) (hc : c≠0) (a : ℕ) (hv : Valid a D) :
    (LUMoment.hankel b (2^a*h) (2^a*n)).det ≠ 0 := by
  induction a generalizing T h n with
  | zero => rw [pow_zero,one_mul,one_mul]; exact m.regular hc hv
  | succ a ih =>
    rw [pow_succ,mul_assoc,mul_assoc]
    exact ih m.next hv

end
end DiatomicRep

namespace DiatomicBase
open DiatomicResponse DiatomicRep LUMoment
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800
set_option linter.unusedSimpArgs false
variable {n : ℕ}

def atm (i : ℕ) : V := (((s (i+2):F),(s (i+3):F)),0)
def profile (r : ℕ) (x : Z n) := ∑ i : Fin n, (x i:F) • atm (i.val+r)

lemma fneg (x : F) : -x=x := neg_eq_of_add_eq_zero_right (cancel x)
lemma ipr (x y z : V) : ip x (y+z)=ip x y+ip x z := by
  rw [ipcomm,ipadd,ipcomm y,ipcomm z]
lemma ipm (x y : V) (r : F) : ip (r • x) y=r*ip x y := by
  simp only [ip,DiatomicResponse.inner,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
lemma ipm' (x y : V) (r : F) : ip x (r • y)=r*ip x y := by
  rw [ipcomm,ipm,ipcomm]
lemma Esm (x : V) (r : F) : E (r • x)=r • E x := by
  ext <;> simp [E,e,mul_add]
lemma E0 : E 0=0 := by simp [E,e]
lemma z (x : V) : ip x 0=0 := by rw [ipcomm,ip0]
lemma iz (r : ℕ) : profile r (0 : Z n)=0 := by simp [profile]
lemma pr (r : ℕ) (x : Z n) : (profile r x).2=0 := by simp [profile,Prod.snd_sum,atm]

lemma nextAt (i : ℕ) : atm (i+1)=E (atm i) := by
  have h:=congrArg (fun x : ℤ => (x:F)) (DiatomicLift.two (i+2))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide,zero_mul] at h
  have ht:=eq_neg_of_add_eq_zero_right h
  rw [fneg] at ht
  change (((s (i+3):F),(s (i+4):F)),(0:U))=_
  simp only [atm,E,e,Prod.fst_zero,Prod.snd_zero,add_zero]
  exact Prod.ext (Prod.ext rfl ht) rfl

lemma atm0 : atm 0=((1,0),0) := by
  obtain ⟨_,_,h2,h3,_⟩:=DiatomicBlocks.small
  norm_num [atm,s,DiatomicLift.s,h2,h3]
  decide
lemma atmP (i j : ℕ) : (s (i+j+2):F)=ip (atm i) (atm j) := by
  induction i generalizing j with
  | zero => rw [atm0];simp [ip,DiatomicResponse.inner,atm]
  | succ i ih =>
    rw [show i+1+j=i+(j+1) by omega,ih,nextAt,nextAt,ipE]
lemma atmD (i j : ℕ) : (s (i+j+3):F)=ip (E (atm i)) (atm j) := by
  rw [←nextAt,←atmP,show i+1+j+2=i+j+3 by omega]

lemma iprof (r : ℕ) (x : Z n) (y : V) :
    ip y (profile r x)=∑ j : Fin n, (x j:F)*ip y (atm (j.val+r)) := by
  let f : V →+ F := ⟨⟨ip y,z y⟩,ipr y⟩
  change f (∑ i, (x i:F) • atm (i.val+r))=_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => ipm' _ _ _)

lemma iprof' (r : ℕ) (x : Z n) (y : V) :
    ip (profile r x) y=∑ j : Fin n, (x j:F)*ip (atm (j.val+r)) y := by
  rw [ipcomm,iprof]
  exact Finset.sum_congr rfl (fun i _ => by rw [ipcomm])

lemma formA (h r l : ℕ) (hh : 2*r+2=h+3*l) (x y : Z n) :
    (form (A h) x y:F)=ip (profile r x) (profile r y) ∧
    (form (A (h+1)) x y:F)=ip (E (profile r x)) (profile r y) := by
  have ee (i j : ℕ) (k : ℕ) : (s (i+j+(h+k)):F)=(s (i+r+(j+r)+(2+k)):F) := by
    have u:=DiatomicLift.residue_zero (DiatomicLift.period (i+j+(h+k)) l)
    rw [Int.cast_sub,sub_eq_zero,show i+j+(h+k)+3*l=i+r+(j+r)+(2+k) by omega] at u
    exact u.symm
  have a0 (i j : ℕ) : (A h (i+j):F)=ip (atm (i+r)) (atm (j+r)) :=
    (ee i j 0).trans (atmP _ _)
  have a1 (i j : ℕ) : (A (h+1) (i+j):F)=ip (E (atm (i+r))) (atm (j+r)) :=
    (ee i j 1).trans (atmD _ _)
  constructor
  · rw [iprof']
    simp only [form,Int.cast_sum,Int.cast_mul,a0,iprof,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [←ipE,iprof']
    simp only [form,Int.cast_sum,Int.cast_mul,a1,ipE,iprof,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def Test (h r : ℕ) (x : Z n) (u : V) := ∀ y : Z n, (form (B h) x y:F)=ip u (profile r y)
lemma solve {h : ℕ} (r : ℕ) (hr : DiatomicSecond.regular h n) (u : V) : ∃ x : Z n, Test h r x u := by
  let M:=hankel DiatomicBinary.b h n
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr hr
  let y : Fin n → F := fun i => ip u (atm (i.val+r))
  let v:=M⁻¹ *ᵥ y
  have hv : M *ᵥ v=y := by
    rw [show v=M⁻¹ *ᵥ y from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hd,Matrix.one_mulVec]
  let x : Z n := fun i => (v i).val
  have hx (i : Fin n) : (x i:F)=v i := by simp [x,ZMod.natCast_zmod_val]
  refine ⟨x,fun w => ?_⟩
  rw [symm,iprof]
  simp only [form,Int.cast_sum,Int.cast_mul,hx]
  apply Finset.sum_congr rfl
  intro i _
  change _=(w i:F)*y i
  rw [←hv,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hm : (B h (i.val+j.val):F)=M i j := by simp [B,b,DiatomicLift.t,M,hankel,DiatomicBinary.b]
  rw [hm]
  ring

lemma clean {h r : ℕ} (hr : DiatomicSecond.regular h n) (x : Z n) (hx : Test h r x 0) :
    ∀ i, (2:ℤ) ∣ x i := by
  apply DiatomicSecond.divVec x h hr
  intro i
  let y : Z n := fun j => if i=j then 1 else 0
  have e:=hx y
  rw [ip0,formDot,DiatomicSecond.dot,Finset.sum_eq_single i] at e
  · have ey : y i=1 := if_pos rfl
    rw [ey,mul_one] at e
    apply DiatomicLift.even_of_zero
    simpa only [DiatomicSecond.ev,B,b,Nat.add_assoc] using e
  · intro j _ ne
    rw [show y j=0 from if_neg (Ne.symm ne),mul_zero]
  · simp

lemma dual {h r : ℕ} {x y : Z n} {u v : V} (a : Test h r x u) (b : Test h r y v) :
    ip u (profile r y)=ip v (profile r x) := by rw [←a,←b,symm]

lemma comm {h : ℕ} (r : ℕ) (hr : DiatomicSecond.regular h n) : ∃ d : F,
    ∀ (x y : Z n) (u : V), Test h r x u → Test h r y (E u) → E (profile r x)+profile r y=d • K u := by
  obtain ⟨g,hg⟩:=solve r hr ((1,0),0)
  obtain ⟨f,hf⟩:=solve r hr ((0,1),0)
  refine ⟨(profile r g).1.1+(profile r g).1.2+(profile r f).1.2,?_⟩
  intro x y u hx hy
  have h:=dual hg hf
  have a:=dual hg hx
  have b:=dual hf hx
  have c:=dual hg hy
  have d:=dual hf hy
  simp [ip,DiatomicResponse.inner,pr,E,e] at h a b c d
  ext <;> simp [E,e,K,DiatomicResponse.flip,pr] <;> grind


end
end DiatomicBase

namespace DiatomicBase
open DiatomicResponse DiatomicRep LUMoment
noncomputable section
set_option maxHeartbeats 1800000
variable {n h : ℕ}

def plain (h n r : ℕ) : Board (Z n) where
  P := profile r
  B x y := (form (B h) x y:F)
  ok x := ∀ i, (2:ℤ) ∣ x i
  zero := 0
  p0 := iz r
  b0 _ := by simp [form]

lemma initial (hr : DiatomicSecond.regular h n) (r : ℕ) :
    ∃ d, Init (plain h n r) ((1,0),0) d 1 := by
  obtain ⟨d,hd⟩:=comm r hr
  refine ⟨d+1,?_⟩
  rintro ⟨x,y⟩ u a b
  change Test h r x u at a
  change Test h r y (E u) at b
  change rel _ _ _ (E (profile r x)+profile r y) u ∧ _
  rw [hd _ _ _ a b]
  constructor
  · refine ⟨u.1.1,u.1.2,by simp [ip,DiatomicResponse.inner],by simp [ip,DiatomicResponse.inner,E,e],?_⟩
    have he : u.1.1 • E ((1,0),0)+u.1.2 • (((1,0),0):V)=K u := by
      ext <;> simp [K,DiatomicResponse.flip,E,e]
    rw [rhs,add_assoc,he,add_smul,one_smul,erase]
  · intro _ hz
    subst u
    rw [E0] at b
    exact ⟨clean hr _ a,clean hr _ b⟩

lemma scaled (g : ℕ → ℤ) (x y : Z n) :
    form g ((2:ℤ) • x) ((2:ℤ) • y)=4*form g x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma basic (h n : ℕ) :
    Model (plain h n (2*h+2)) h n 2 (fun x => (2:ℤ) • x) := by
  constructor
  · exact fun x => ⟨x,rfl⟩
  · intro x hx
    change ∀ i, (2:ℤ) ∣ x i at hx
    choose y hy using hx
    refine ⟨y,?_⟩
    funext i
    simp [two_smul,hy,two_mul]
  · intro x y
    rw [scaled]
    exact ⟨_,rfl,(formA h (2*h+2) (h+2) (by omega) x y).1⟩
  · intro x y
    rw [scaled]
    exact ⟨_,rfl,(formA h (2*h+2) (h+2) (by omega) x y).2⟩
  · intro x y
    rw [scaled]
    exact ⟨_,rfl,rfl⟩

lemma reg {T : Type} {D : Board T} {L : T → Z n} (m : Model D h n 2 L)
    (even : ∀ x, ∃ f, L x=(2:ℤ) • f) (ok : Valid 0 D) :
    DiatomicSecond.regular h n := by
  intro hz
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let w : Z n := fun i => (v i).val
  have cast (i : Fin n) : (w i:F)=v i := by simp [w,ZMod.natCast_zmod_val]
  obtain ⟨x,hx⟩:=m.cover w
  have hs : Sol D x 0 := by
    intro y
    obtain ⟨z,hy⟩:=even y
    obtain ⟨r,e,u⟩:=m.t0 x y
    rw [hx,hy,scaled] at e
    rw [ip0,←u,←mul_left_cancel₀ (by decide : (4:ℤ)≠0) e,symm]
    simp only [form,Int.cast_sum,Int.cast_mul,cast]
    apply Finset.sum_eq_zero
    intro i _
    have h0:=congrFun he i
    change ∑ j : Fin n,DiatomicBinary.b (i.val+j.val+h)*v j=0 at h0
    rw [←mul_zero (z i:F),←h0,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have eq : (B h (i.val+j.val):F)=DiatomicBinary.b (i.val+j.val+h) := by
      simp [B,b,DiatomicLift.t,DiatomicBinary.b]
    rw [eq]
    ring
  obtain ⟨y,hy⟩:=m.half x (ok x hs)
  obtain ⟨z,hz⟩:=even y
  apply hv
  funext i
  have hi:=congrFun (hx.symm.trans hy) i
  rw [hz] at hi
  simp only [Pi.smul_apply,smul_eq_mul,two_smul,Pi.add_apply] at hi
  rw [←cast]
  exact DiatomicLift.residue_zero (show (2:ℤ) ∣ w i by omega)

lemma iter {T : Type} {D : Board T} {L : T → Z n} (m : Model D h n 2 L)
    (even : ∀ x, ∃ f, L x=(2:ℤ) • f) (a : ℕ) (ok : Valid a D) :
    DiatomicSecond.regular (2^a*h) (2^a*n) := by
  induction a generalizing T h n with
  | zero => simpa using reg m even ok
  | succ a ih =>
    rw [pow_succ,mul_assoc,mul_assoc]
    refine ih m.next ?_ ok
    intro x
    obtain ⟨u,hu⟩:=even x.1
    obtain ⟨v,hv⟩:=even x.2
    refine ⟨zip u v,?_⟩
    funext i
    obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
    cases j <;> simp [dbl,zip,hu,hv]

end
end DiatomicBase

theorem stern_diatomic_binary_regular_dilation (h n a : ℕ)
    (hr : (LUMoment.hankel DiatomicBinary.b h n).det≠0) :
    (LUMoment.hankel DiatomicBinary.b (2^(a+2)*h) (2^(a+2)*n)).det≠0 := by
  obtain ⟨d,hd⟩:=DiatomicBase.initial hr (2*h+2)
  exact DiatomicBase.iter (DiatomicBase.basic h n) (fun x => ⟨x,rfl⟩) _
    (DiatomicResponse.sound _ hd (by decide) a)
