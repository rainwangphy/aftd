import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_periodic_responses

Topic: elementary_number_theory   Node: 56e9f1ebfd6c

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

At every positive multiple of eight there exists a frame of integer vectors for the unshifted three-term half-filter. This consists of a solution against an odd multiple of the first unit vector and four consecutive translates of another column. The translates at positions two and three give the two consecutive diatomic moment functionals modulo two under the half-filter. They satisfy the exact pairings and the congruences modulo two and four specified in DiatomicRay.Frame.
-/

namespace DiatomicRay
open DiatomicRep DiatomicPair DiatomicOrigin Matrix LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {n j : ℕ} {u v : List ℕ}

abbrev K (x y : Z n) := form (DiatomicRep.B 0) x y
abbrev X (x y : Z n) := form (DiatomicRep.A 0) x y
abbrev Y (x y : Z n) := form (DiatomicRep.A 1) x y
def atN (x : Z n) (i : ℕ) : ℤ := if h : i < n then x ⟨i,h⟩ else 0
def full (n : ℕ) := hankel b 0 n
lemma isSym (n : ℕ) : (full n).IsSymm := by
  ext i j
  simp [full,hankel,add_comm]

lemma oddD (hn : n%4=0) : ¬ (2:ℤ) ∣ (full n).det := by
  have e : (Int.castRingHom (ZMod 2)).mapMatrix (full n) =
      hankel DiatomicBinary.b 0 n := by
    ext i j
    simp [full,hankel,b,DiatomicLift.t,DiatomicBinary.b]
  change ¬ ((2:ℕ):ℤ) ∣ (full n).det
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod 2)) (full n).det ≠ 0
  rw [RingHom.map_det,e]
  exact DiatomicSecond.regular0 _ _ (by decide) (.inr hn)

lemma kk (x y : Z n) : K₀ x y=dotProduct x ((full n).mulVec y) := by
  simp only [form,DiatomicRep.B,full,hankel,mulVec,dotProduct,Finset.mul_sum,Nat.add_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma left (g : ℕ → ℤ) (x y z : Z n) :
    form g (x+y) z=form g x z+form g y z := by
  simp only [form,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
lemma right (g : ℕ → ℤ) (x y z : Z n) :
    form g z (x+y)=form g z x+form g z y := by
  simp only [form,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma ls (g : ℕ → ℤ) (a : ℤ) (x z : Z n) :
    form g (a • x) z=a*form g x z := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma rs (g : ℕ → ℤ) (a : ℤ) (x z : Z n) :
    form g z (a • x)=a*form g z x := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma zl (g : ℕ → ℤ) (x : Z n) : form g 0 x=0 := by simp [form]
lemma zr (g : ℕ → ℤ) (x : Z n) : form g x 0=0 := by simp [form]

lemma eval (g : ℕ → ℤ) (a : ℕ) (x y : Z n) :
    form (fun i => g (i+a)) x y=∑ i,ev g x (i.val+a)*y i := by
  rw [formDot]
  simp only [DiatomicSecond.dot,ev,Nat.add_assoc]
lemma applyRow (g : ℕ → ℤ) (x : Z n) (i : Fin n) :
    (hankel g 0 n *ᵥ x) i=ev g x i.val := by
  simp only [mulVec,dotProduct,hankel,ev,Nat.add_zero]
  exact Finset.sum_congr rfl fun _ _ => by rw [Nat.add_comm]
lemma ev2 (x : Z n) (i : ℕ) :
    ev s x i+ev s x (i+1)+ev s x (i+2)=2*ev b x i := by
  simp only [ev,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Nat.add_assoc,← add_mul,←mul_assoc,DiatomicLift.two]
lemma evPer (x : Z n) (i : ℕ) : (2:ℤ) ∣ ev s x (i+3)-ev s x i := by
  simp only [ev,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← sub_mul,←Nat.add_assoc]
  exact dvd_mul_of_dvd_left (DiatomicLift.period _ 1) _

lemma par (x : Z n) : (2:ℤ) ∣ K₀ x x-ev s x 2 := by
  rw [formDot]
  exact DiatomicQuarter.diagonal x

lemma evCol {d : ℕ} (p : Pair j u v) (e : n=4*j+4) (hd : d≤3) (i : ℕ) (g : ℕ → ℤ) :
    ev g (DiatomicSecond.col n v d) i = S v (fun t => g (t+d+i)) :=
  colEval p.2.1.1 (by omega) (fun t=>g (t+i))

lemma evalM (p : Pair j u v) (e : n=4*j+4) (d l a : ℕ) (hd : d≤3) (hl : l≤3) :
    form (DiatomicRep.A a) (DiatomicSecond.col n v d) (DiatomicSecond.col n v l)=DiatomicOrigin.M v v (d+l+a) := by
  unfold DiatomicRep.A;rw [eval,colEval p.2.1.1 (by omega) (fun i=>ev s (DiatomicSecond.col n v d) (i+a))]
  simp only [evCol p e hd,DiatomicOrigin.M,L]
  congr 1
  funext i
  congr 1
  funext k
  rw [show k+d+(i+l+a)=i+k+(d+l+a) by omega]

def T2 (v : List ℕ) (a : ℕ) := L (fun i => b (i+a)) v v
lemma twice (v : List ℕ) (a : ℕ) :
    DiatomicOrigin.M v v a+DiatomicOrigin.M v v (a+1)+DiatomicOrigin.M v v (a+2)=2*T2 v a := by
  simp only [DiatomicOrigin.M,T2,L,←S_add,←S_mul]
  congr 1
  funext i
  congr 1
  funext k
  simp only [←Nat.add_assoc,DiatomicLift.two]

lemma evalK (p : Pair j u v) (e : n=4*j+4) (d l : ℕ) (hd : d≤3) (hl : l≤3) :
    K₀ (DiatomicSecond.col n v d) (DiatomicSecond.col n v l)=T2 v (d+l) := by
  unfold DiatomicRep.B
  rw [eval,colEval p.2.1.1 (by omega) (fun i=>ev b (DiatomicSecond.col n v d) (i+0))]
  simp only [evCol p e hd,T2,L]
  congr 1
  funext i
  congr 1
  funext k
  rw [show k+d+(i+l+0)=i+k+(d+l) by omega]

lemma mper (v : List ℕ) (a : ℕ) : (2:ℤ) ∣ DiatomicOrigin.M v v (a+3)-DiatomicOrigin.M v v a := by
  unfold DiatomicOrigin.M L
  have sub (f g : ℕ → ℤ) : S v f-S v g=S v (fun i=>f i-g i) := by
    induction v with
    | nil => simp
    | cons i l ih => rw [S_cons,S_cons,S_cons,←ih];ring
  rw [sub]
  apply modZero
  intro i
  rw [sub]
  apply modZero
  intro k
  dsimp only
  rw [←Nat.add_assoc]
  exact DiatomicLift.period _ 1

lemma meven (v : List ℕ) (i : ℕ) : (2:ℤ) ∣ DiatomicOrigin.M (E v) (E v) i := by
  unfold DiatomicOrigin.M L
  apply modZero
  intro j
  rw [S_E]
  apply modZero
  intro k
  dsimp only
  rw [show j+(2*k+3)+i=j+(2*k+2)+i+1 by omega,show j+(2*k+4)+i=j+(2*k+2)+i+2 by omega,
    DiatomicLift.two]
  exact dvd_mul_right _ _

lemma diagEq (v : List ℕ) (i : ℕ) : T2 (E v) (2*i) =
    2*(DiatomicOrigin.M v v (i+2)+4*DiatomicOrigin.M v v (i+3)+4*DiatomicOrigin.M v v (i+4)+DiatomicOrigin.M v v (i+5)) := by
  have t:=twice (E v) (2*i)
  simp only [ee,Nat.add_assoc,Nat.reduceAdd] at t
  have r (a : ℕ) : N v v (2*i+2*a)=DiatomicOrigin.M v v (i+a) := by rw [←mul_add,neven]
  have o (a : ℕ) : N v v (2*i+(2*a+1))=DiatomicOrigin.M v v (i+a)+DiatomicOrigin.M v v (i+a+1) := by
    rw [←Nat.add_assoc,←mul_add,nodd]
  have a:=r 2
  have c:=o 2
  have d:=r 3
  have f:=o 3
  have g:=r 4
  have h:=o 4
  have k:=r 5
  have l:=mper v (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul] at a c d f g h k l
  omega

lemma diagT (v : List ℕ) (i : ℕ) : (4:ℤ) ∣ T2 (E v) (2*i) := by
  have a:=diagEq v i
  have h:=mper v (i+2)
  rw [show i+2+3=i+5 by omega] at h
  omega

lemma perT (p : Pair j u v) : (2:ℤ) ∣ T2 v 6-T2 v 3 := by
  have f (l : ℕ) : T2 v l=S v (fun i => T v (i+l)) := by
    unfold T2 L T
    congr 1
    funext i
    congr 1
    funext k
    change b (i+k+l) = b (k+(i+l))
    rw [show i+k+l=k+(i+l) by omega]
  let g:=fun i=>if i+4≤4*(j+1) then T v (i+6)-T v (i+3) else 0
  rw [f,f,←S_sub,DiatomicPair.support p.2.1.1 _ g (fun i hi=>by simp [g,hi])]
  apply modZero
  intro i
  unfold g
  split_ifs with hi
  · have a:=p.2.1.2.2 (i+6) (by omega) (by omega)
    have b:=p.2.1.2.2 (i+3) (by omega) (by omega)
    have c:=DiatomicLift.period (i+3+1) 1
    rw [show i+3+1+3*1=i+6+1 by omega] at c
    omega
  exact dvd_zero _

lemma normSum (p : Pair j u v) : (8:ℤ) ∣ T2 (E v) 2+3*T2 (E v) 4+T2 (E v) 6 := by
  have a:=diagEq v 1
  have b:=diagEq v 2
  have c:=diagEq v 3
  have d:=twice v 3
  have e:=twice v 6
  have f:=perT p
  have g:=mper v 4
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at a b c d e g
  omega

def Anchor (v : List ℕ) :=
  (8:ℤ) ∣ DiatomicOrigin.M v v 4+2*DiatomicOrigin.M v v 5+3*DiatomicOrigin.M v v 6+2*DiatomicOrigin.M v v 7+DiatomicOrigin.M v v 8-4

lemma cross (v : List ℕ) (t : Anchor v) : (4:ℤ) ∣ T2 (E v) 5-2 := by
  have h:=twice (E v) 5
  simp only [ee,Nat.reduceAdd,n9,n10,n11,n12,n13,n14,n15] at h
  unfold Anchor at t
  omega

lemma colZero (v : List ℕ) (d : ℕ) (hd : 1≤d) (i : Fin n) (hi : i.val=0) :
    DiatomicSecond.col n v d i=0 := by
  unfold DiatomicSecond.col
  simp [hi,show d≠0 by omega,S]

lemma pairCol (p : Pair j u v) (hn : n=4*j+4) (l : ℕ) (hl : 2≤l) (hu : l≤3)
    (z : Z n) : (2:ℤ) ∣ K₀ (DiatomicSecond.col n v l) z-ev s z (l-2) := by
  unfold DiatomicRep.B;rw [eval,ev,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [evCol p hn hu,←sub_mul]
  apply dvd_mul_of_dvd_left
  have a:=p.2.1.2.2 (l+(i.val+0)) (by omega) (by omega)
  have h:=DiatomicLift.period (i.val+(l-2)) 1
  rw [show i.val+(l-2)+3*1=l+(i.val+0)+1 by omega] at h
  rw [show (fun t=>b (t+l+(i.val+0)))=(fun t=>b (t+(l+(i.val+0)))) by
    funext k;rw [Nat.add_assoc]]
  change (2:ℤ) ∣ T v (l+(i.val+0))-_
  exact (show T v (l+(i.val+0))-s (i.val+(l-2)) = T v (l+(i.val+0))-s (l+(i.val+0)+1)+(s (l+(i.val+0)+1)-s (i.val+(l-2))) by ring).symm ▸ dvd_add a h

lemma silent (p : Pair j u (E v)) (hn : n=4*j+4) (l : ℕ) (hl : l≤3) (z : Z n) (a : ℕ) :
    (2:ℤ) ∣ form (DiatomicRep.A a) (DiatomicSecond.col n (E v) l) z := by
  unfold DiatomicRep.A;rw [eval]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  rw [evCol p hn hl,S_E]
  apply modZero
  intro k
  rw [show 2*k+3+l+(i.val+a)=2*k+2+l+(i.val+a)+1 by omega,
    show 2*k+4+l+(i.val+a)=2*k+2+l+(i.val+a)+2 by omega,DiatomicLift.two]
  exact dvd_mul_right _ _

lemma first (p : Pair j u v) (hn : n=8*j+8) (r : Z n)
    (hr : ∀ i, 0 < i → i < n → ev b r i=0)
    (l : ℕ) (hl : 1≤l) (hu : l≤3) (a : ℕ) (ha : a≤1) :
    form (DiatomicRep.A a) r (DiatomicSecond.col n (E v) l)=0 := by
  unfold DiatomicRep.A;rw [eval,colEval p.oddPair.2.1.1 (by omega) (fun i=>ev s r (i+a)),S_E]
  rw [DiatomicPair.support p.2.1.1 _ (fun _=>0) (by
    intro i hi
    rw [show 2*i+3+l+a=2*i+2+l+a+1 by omega,show 2*i+4+l+a=2*i+2+l+a+2 by omega,
      ev2,hr _ (by omega) (by omega),mul_zero])]
  simp [S]

lemma pper (w : Z n) (a d : ℤ) (h0 : (2:ℤ) ∣ ev s w 0-a)
    (h1 : (2:ℤ) ∣ ev s w 1-d) (i : ℕ) :
    (2:ℤ) ∣ ev s w i - ((d-a)*s i+a*s (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : 3 ≤ i
    · let t:=i-3
      have e : i=t+3 := by omega
      have x:=evPer w t
      have y:=dvd_mul_of_dvd_right (DiatomicLift.period t 1) (d-a)
      have z:=dvd_mul_of_dvd_right (DiatomicLift.period (t+1) 1) a
      rw [show 3*1=3 from rfl,show t+1+3=t+3+1 by omega] at z
      rw [show 3*1=3 from rfl] at y
      rw [mul_sub] at y z
      have f:=ih t (by omega)
      rw [e]
      simp only [s] at f x ⊢
      omega
    have q:=ev2 w 0
    have s2 : s 2=1:=(DiatomicLift.even 1).trans b1
    have t : DiatomicLift.s 2=1:=s2
    interval_cases i <;> simp only [s,Nat.reduceAdd,b0,b1,t,b3,mul_zero,mul_one,add_zero,zero_add] at h0 h1 q ⊢ <;> omega

lemma formPer (w z : Z n) (a d : ℤ) (h0 : (2:ℤ) ∣ ev s w 0-a)
    (h1 : (2:ℤ) ∣ ev s w 1-d) :
    (2:ℤ) ∣ X₀ w z - ((d-a)*ev s z 0+a*ev s z 1) := by
  unfold DiatomicRep.A;rw [eval];conv => arg 2;rhs;unfold ev
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Nat.add_zero]
  apply Finset.dvd_sum
  intro i _
  simp only [←mul_assoc,←add_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (pper w a d h0 h1 i.val) _

lemma formPer1 (w z : Z n) (a d : ℤ) (h0 : (2:ℤ) ∣ ev s w 0-a)
    (h1 : (2:ℤ) ∣ ev s w 1-d) :
    (2:ℤ) ∣ Y₀ w z - (a*ev s z 0+d*ev s z 1) := by
  unfold DiatomicRep.A;rw [eval];conv => arg 2;rhs;unfold ev
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Nat.add_zero]
  apply Finset.dvd_sum
  intro i _
  simp only [←mul_assoc,←add_mul,←sub_mul]
  apply dvd_mul_of_dvd_left
  have t:=pper w a d h0 h1 (i.val+1)
  have g:=dvd_mul_of_dvd_right (show (2:ℤ) ∣ s i.val+s (i.val+1)+s (i.val+2) by
    rw [DiatomicLift.two];exact dvd_mul_right _ _) a
  simp only [sub_mul,mul_add,show i.val+1+1=i.val+2 by omega] at t g
  omega

lemma expandW (p : Pair j u v) (e : n=4*j+4) (z : Z n) (a : ℕ) (ha : a≤1) :
    form (DiatomicRep.A a) (DiatomicSecond.W n v) z=2*K₀ (DiatomicSecond.col n v (1+a)) z := by
  unfold DiatomicRep.A DiatomicRep.B;rw [eval,eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc]
  congr 1
  rw [ev, DiatomicSecond.Wev p (by omega) (fun t=>s (t+(i.val+a))),evCol p e (by omega),←S_mul]
  congr 1
  funext t
  rw [show t+2+(i.val+a)=t+1+(i.val+a)+1 by omega,
    show t+3+(i.val+a)=t+1+(i.val+a)+2 by omega,
    show t+(1+a)+(i.val+0)=t+1+(i.val+a) by omega,DiatomicLift.two]

lemma solution (hn : n%4=0) (hp : 0 < n) :
    ∃ (r : Z n) (L : ℤ), ¬ 2 ∣ L ∧ (∀ z : Z n, K₀ r z=L*atN z 0) ∧
      ∀ i, 0 < i → i < n → ev b r i=0 := by
  let e : Z n := fun i => if i.val=0 then 1 else 0
  let r := (full n).adjugate *ᵥ e
  have hr : full n *ᵥ r=(full n).det • e := by
    unfold r;rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  refine ⟨r,_,oddD hn,?_,?_⟩
  · intro z
    rw [DiatomicRep.symm,kk,hr, dotProduct,Finset.sum_eq_single (⟨0,hp⟩:Fin n)]
    · simp [e,atN,hp,mul_comm]
    · intro i _ hi
      simp [e,show i.val≠0 from fun g => hi (Fin.ext g)]
    · simp
  intro i hi lt
  have h:=congrFun hr ⟨i,lt⟩
  rw [full,applyRow] at h
  simpa [e,hi.ne'] using h

end
end DiatomicRay

namespace DiatomicRay
open DiatomicRep DiatomicPair DiatomicOrigin Matrix LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {n j : ℕ} {u v : List ℕ}

structure Frame (n : ℕ) where
  r : Z n
  f : ℕ → Z n
  L : ℤ
  m : ℕ → ℤ
  k : ℕ → ℤ
  α : Bool
  hn : 0 < n
  hn4 : n%4=0
  odd : ¬ 2 ∣ L
  kr : ∀ z, K₀ r z=L*atN z 0
  f0 : ∀ l, 1≤l → l≤3 → atN (f l) 0=0
  fx : ∀ l, 1≤l → l≤3 → X₀ r (f l)=0
  fy : ∀ l, 1≤l → l≤3 → Y₀ r (f l)=0
  sx : ∀ l, l≤3 → ∀ z, (2:ℤ) ∣ X₀ (f l) z
  sy : ∀ l, l≤3 → ∀ z, (2:ℤ) ∣ Y₀ (f l) z
  p : ∀ z, (2:ℤ) ∣ K₀ (f 2) z-ev s z 0
  q : ∀ z, (2:ℤ) ∣ K₀ (f 3) z-ev s z 1
  ff : ∀ l i, l≤3 → i≤3 → K₀ (f l) (f i)=k (l+i)
  xx : ∀ l i, l≤3 → i≤3 → X₀ (f l) (f i)=m (l+i)
  yy : ∀ l i, l≤3 → i≤3 → Y₀ (f l) (f i)=m (l+i+1)
  e : ∀ i, m i+m (i+1)+m (i+2)=2*k i
  m0 : ∀ i, (2:ℤ) ∣ m i
  d2 : (4:ℤ) ∣ k 2
  d3 : (4:ℤ) ∣ k 3-(if α then 0 else 2)
  d4 : (4:ℤ) ∣ k 4
  d5 : (4:ℤ) ∣ k 5-2
  d6 : (4:ℤ) ∣ k 6
  ds : (8:ℤ) ∣ k 2+3*k 4+k 6
  rwit : ∃ w, r=f 1+f 2+f 3+(2:ℤ) • w
  ex : ∀ z, X₀ (f 1+f 2+f 3) z=2*K₀ (f 1) z
  ey : ∀ z, Y₀ (f 1+f 2+f 3) z=2*K₀ (f 2) z

lemma sameW (p : Pair j u v) (hn : n=4*j+4) (r : Z n) (L : ℤ) (ho : ¬2 ∣ L)
    (kr : ∀ z, K₀ r z=L*atN z 0)
    (hr : ∀ i, 0 < i → i < n → ev b r i=0) :
    ∃ w, r=DiatomicSecond.W n v+(2:ℤ) • w := by
  subst n
  have pf : DiatomicLift.primitive r := by
    by_contra h
    unfold DiatomicLift.primitive at h
    push Not at h
    let z : Z (4*j+4) := fun _=>1
    have t : (2:ℤ) ∣ K₀ r z := by
      apply Finset.dvd_sum
      intro i _
      apply Finset.dvd_sum
      intro l _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h i) _) _
    rw [kr,show atN z 0=1 by simp [atN,z],mul_one] at t
    exact ho t
  exact DiatomicSecond.unique (.inl (DiatomicSecond.regular0 1 (4*j+3) (by decide)
    (.inl (by omega)))) _ _ (fun i hi => by rw [hr _ (by omega) (by omega)];exact dvd_zero _)
    (DiatomicSecond.Wrows p rfl) pf (DiatomicSecond.primW p (by omega))

lemma frame (j : ℕ) : Nonempty (Frame (8*j+8)) := by
  obtain ⟨u,v,hp,_,ht⟩:=stern_diatomic_filtered_two_lifts j
  let n:=8*j+8
  have hv : n=4*(2*j+1)+4:=by unfold n;omega
  have hn : n%4=0:=by omega
  have hn0 : 0 < n:=by omega
  obtain ⟨r,L,ho,kr,hr⟩:=solution hn hn0
  have p:=hp.oddPair
  have k3 : (2:ℤ) ∣ T2 (E v) 3 := by
    have h:=pairCol p hv 2 (by decide) (by decide) (DiatomicSecond.col n (E v) 1)

    have g:=evalK p hv 2 1 (by decide) (by decide)
    have h1 : (2:ℤ) ∣ ev s (DiatomicSecond.col n (E v) 1) 0 := by
      rw [evCol p hv (by omega),S_E]
      apply modZero
      intro i
      rw [show 2*i+3+1+0=2*i+2+1+0+1 by omega,show 2*i+4+1+0=2*i+2+1+0+2 by omega,
        DiatomicLift.two]
      exact dvd_mul_right _ _
    norm_num only [Nat.reduceAdd,Nat.reduceSub] at h g
    omega
  obtain ⟨a,ha⟩ : ∃ a : Bool, (4:ℤ) ∣ T2 (E v) 3-(if a then 0 else 2) := by
    by_cases e : (4:ℤ) ∣ T2 (E v) 3
    · exact ⟨true,by simp [e]⟩
    exact ⟨false,by simp only [Bool.false_eq_true,if_false];omega⟩
  refine ⟨⟨r,DiatomicSecond.col n (E v),L,DiatomicOrigin.M (E v) (E v),T2 (E v),a,hn0,hn,ho,kr,?_,
    fun l hl hu=>first hp rfl r hr l hl hu 0 (by decide),
    fun l hl hu=>first hp rfl r hr l hl hu 1 le_rfl,
    fun l h z=>silent p hv l h z 0,fun l h z=>silent p hv l h z 1,
    pairCol p hv 2 le_rfl (by decide),pairCol p hv 3 (by decide) le_rfl,
    evalK p hv, fun l i=>evalM p hv l i 0,fun l i=>evalM p hv l i 1,
    twice _,meven _,diagT v 1,ha,diagT v 2,cross v ht,diagT v 3,normSum hp,
    sameW p hv r L ho kr hr,fun z=>expandW p hv z 0 (by decide),
    fun z=>expandW p hv z 1 le_rfl⟩⟩
  intro l hl _
  rw [atN,dif_pos hn0]
  exact colZero _ _ hl _ rfl

namespace Frame
variable (d : Frame n)
def U := if d.α then d.f 1+d.f 3 else d.f 1+d.f 2
def V := if d.α then d.f 3 else d.f 2+d.f 3
lemma pairW (w : Z n) (h : d.r=d.f 1+d.f 2+d.f 3+(2:ℤ) • w) :
    (2:ℤ) ∣ K₀ (d.f 1) w-(if d.α then 0 else 1) ∧
    (2:ℤ) ∣ ev s w 0-(if d.α then 1 else 0) ∧ (2:ℤ) ∣ ev s w 1-1 := by
  have f (i : ℕ) (hi : 1 ≤ i) (hu : i≤3) :
      d.k (i+1)+d.k (i+2)+d.k (i+3)+2*K₀ (d.f i) w=0 := by
    have t:=d.kr (d.f i)
    rw [d.f0 _ hi hu,mul_zero,DiatomicRep.symm,h,right,right,right,rs,
      d.ff _ _ hu (by decide),d.ff _ _ hu (by decide),d.ff _ _ hu (by decide)] at t
    exact t
  have a:=f 1 le_rfl (by decide)
  have b:=f 2 (by decide) (by decide)
  have c:=f 3 (by decide) le_rfl
  have g:=d.d3
  have :=d.d2
  have h4:=d.d4
  have h5:=d.d5
  have h6:=d.d6
  have ds:=d.ds
  have p:=d.p w
  have q:=d.q w
  cases e:d.α <;> simp only [e,Bool.false_eq_true,if_false,if_true,Nat.reduceAdd] at g a b c ⊢ <;> omega

lemma responses (z : Z n) :
    (4:ℤ) ∣ X₀ d.r z-2*K₀ d.U z ∧ (4:ℤ) ∣ Y₀ d.r z-2*K₀ d.V z := by
  obtain ⟨w,h⟩:=d.rwit
  obtain ⟨_,h0,h1⟩:=d.pairW w h
  have a:=formPer w z _ 1 h0 h1
  have b:=formPer1 w z _ 1 h0 h1
  have p:=d.p z
  have q:=d.q z
  rw [h,left (DiatomicRep.A 0),left (DiatomicRep.A 1),ls,ls,d.ex,d.ey]
  unfold U V
  cases e:d.α <;> simp only [e,Bool.false_eq_true,if_true,if_false,left,sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add] at a b ⊢ <;> omega

lemma vals :
    (8:ℤ) ∣ K₀ d.r d.r-4 ∧ (8:ℤ) ∣ X₀ d.r d.r-4 ∧ (8:ℤ) ∣ Y₀ d.r d.r-4 := by
  obtain ⟨w,h⟩:=d.rwit
  obtain ⟨hZ,h0,h1⟩:=d.pairW w h
  have p:=d.p w
  have hpr:=par w
  have et:=ev2 w 0
  have x:=formPer w w _ 1 h0 h1
  have y:=formPer1 w w _ 1 h0 h1
  have t (g : ℕ → ℤ) (e : ∀ i, 1 ≤ i → i≤3 → form g d.r (d.f i)=0) :
      form g d.r d.r=2*(form g (d.f 1+d.f 2+d.f 3) w+2*form g w w) := by
    conv_lhs => arg 3;rw [h]
    rw [right,right,right,rs,e _ le_rfl (by decide),e _ (by decide) (by decide),
      e _ (by decide) le_rfl,h,left,ls]
    ring
  have t1:=t _ d.fx
  have t2:=t _ d.fy
  rw [d.ex] at t1
  rw [d.ey] at t2
  have t3 : K₀ d.r d.r=4*K₀ w w-K₀ (d.f 1+d.f 2+d.f 3) (d.f 1+d.f 2+d.f 3) := by
    have e:=t (DiatomicRep.B 0) (fun i hi hu=>by rw [d.kr,d.f0 _ hi hu,mul_zero])
    have a:=d.kr (d.f 1)
    have c:=d.kr (d.f 2)
    have b:=d.kr (d.f 3)
    rw [d.f0 _ le_rfl (by decide),mul_zero] at a
    rw [d.f0 _ (by decide) (by decide),mul_zero] at c
    rw [d.f0 _ (by decide) le_rfl,mul_zero] at b
    have r : K₀ d.r (d.f 1+d.f 2+d.f 3)=0 := by rw [right,right,a,c,b];norm_num
    rw [DiatomicRep.symm,h,right,rs] at r
    linear_combination e+r
  have f (l i : ℕ) (a : l≤3) (b : i≤3) := d.ff l i a b
  simp only [left,right,f 1 1 (by decide) (by decide),f 1 2 (by decide) (by decide),
    f 1 3 (by decide) (by decide),f 2 1 (by decide) (by decide),f 2 2 (by decide) (by decide),
    f 2 3 (by decide) (by decide),f 3 1 (by decide) (by decide),f 3 2 (by decide) (by decide),
    f 3 3 (by decide) (by decide),Nat.reduceAdd] at t3
  have g:=d.d3
  have :=d.d2
  have h4:=d.d4
  have h5:=d.d5
  have h6:=d.d6
  have ds:=d.ds
  cases e:d.α <;> simp only [e,Bool.false_eq_true,if_true,if_false,Nat.reduceAdd,sub_zero,sub_self,
    one_mul,zero_mul,add_zero,zero_add] at g hZ h0 h1 x y et <;> omega
end Frame
end
end DiatomicRay

theorem stern_diatomic_periodic_responses (j : ℕ) : Nonempty (DiatomicRay.Frame (8*j+8)) := by
  exact DiatomicRay.frame j
