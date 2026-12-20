import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondTest
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# stern_diatomic_quarter_second_bit

Topic: elementary_number_theory   Node: eb96a4313b74

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A step toward excluding singularity in the first doubling of the three-term filter.

For every natural k and every pair of lists u,v satisfying DiatomicPair.Pair k u v, if the integer DiatomicPhase.bit u v is eight modulo sixteen, then the rational matrix of size 8k+6 with zero-based entry s(i+j+4)+s(i+j+5)+s(i+j+6) has nonzero determinant, where s is the diatomic sequence.
-/

namespace DiatomicPhase
open DiatomicSecond DiatomicLift DiatomicPair
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
set_option linter.unusedSimpArgs false
variable {m n k : ℕ} {u v : List ℕ}

def c (i : ℕ) := s i + s (i+1)
def y (i : ℕ) := 2*s i+s (i+1)-s (i+2)^2-s (i+3)^2
def shift (v : List ℕ) (i : ℕ) := T v (i+2)-s (i+3)
def alpha (U : List ℕ) (i : ℕ) := S U (fun j => y (j+i))

lemma s2 : s 2=1 := (even 1).trans b1
lemma per (i : ℕ) : (2:ℤ) ∣ s (i+3)-s i := period i 1

lemma yz (i : ℕ) : (2:ℤ) ∣ y i := by
  have h (a : ℤ) : (2:ℤ) ∣ a^2-a := by
    rw [show a^2-a=a*(a-1) by ring]
    rcases (show (2:ℤ) ∣ a ∨ (2:ℤ) ∣ a-1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h1 := h (s (i+2))
  have h2 := h (s (i+3))
  have e:=two (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at e
  unfold y
  omega

lemma sqPer {a b : ℤ} (h : (2:ℤ) ∣ a-b) : (4:ℤ) ∣ a^2-b^2 := by
  rw [sq_sub_sq]
  exact (show (2:ℤ)*2 ∣ _ from mul_dvd_mul (by omega : (2:ℤ) ∣ a+b) h)

lemma ss (i : ℕ) : (4:ℤ) ∣ s i^2+s (i+1)^2+s (i+2)^2-2 := by
  induction i with
  | zero => norm_num [b0,b1,s2]
  | succ i =>
    have e:=sqPer (per i)
    simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd]
    omega

lemma yrec (i : ℕ) : (4:ℤ) ∣ y i+y (i+1)+y (i+2)-2*t (i+1) := by
  have h:=two i
  have e:=two (i+1)
  have a:=ss (i+2)
  have b:=ss (i+3)
  simp only [y,Nat.add_assoc,Nat.reduceAdd] at e a b ⊢
  omega

lemma mod3 (i : ℕ) : (2:ℤ) ∣ s i-s (i%3) := by
  have e:=period (i%3) (i/3)
  rwa [show i%3+3*(i/3)=i by omega] at e

lemma cross (i j : ℕ) :
    (2:ℤ) ∣ c (i+j)-s (i+2)*s (j+2)-s (i+3)*s (j+3) := by
  have mul (a b : ℕ) : (2:ℤ) ∣ s a*s b-s (a%3)*s (b%3) := by
    rw [show s a*s b-s (a%3)*s (b%3)=(s a-s (a%3))*s b+s (a%3)*(s b-s (b%3)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (mod3 a) _) (dvd_mul_of_dvd_right (mod3 b) _)
  have p:=mul (i+2) (j+2)
  have q:=mul (i+3) (j+3)
  have r:=mod3 (i+j)
  have t:=mod3 (i+j+1)
  have h (a b : ℕ) : (2:ℤ) ∣ s ((a%3+b%3)%3)+s ((a%3+b%3+1)%3)-
      s ((a%3+2)%3)*s ((b%3+2)%3)-s (a%3)*s (b%3) := by
    generalize ha : a%3=x
    generalize hb : b%3=z
    have hx : x≤2 := by omega
    have hz : z≤2 := by omega
    interval_cases x <;> interval_cases z <;> norm_num [b0,b1,s2]
  have g:=h i j
  rw [show (i%3+j%3)%3=(i+j)%3 by omega,show (i%3+j%3+1)%3=(i+j+1)%3 by omega,
    show (i%3+2)%3=(i+2)%3 by omega,show (j%3+2)%3=(j+2)%3 by omega] at g
  rw [show (i+3)%3=i%3 by omega,show (j+3)%3=j%3 by omega] at q
  unfold c
  omega

lemma polar (z : Fin n → ℤ) :
    (4:ℤ) ∣ dot c z z - (ev s z 2)^2 - (ev s z 3)^2 - ev y z 0 := by
  suffices h : ∀ U : Finset (Fin n),
      (4:ℤ) ∣ (∑ i ∈ U, ∑ j ∈ U, c (j.val+i.val)*z j*z i) -
        (∑ i ∈ U, s (i.val+2)*z i)^2 - (∑ i ∈ U, s (i.val+3)*z i)^2 -
        ∑ i ∈ U, y i.val*z i by
    simpa only [dot,ev,Finset.sum_mul,Nat.add_zero] using h Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have d : (2:ℤ) ∣ z i-1 ∨ (2:ℤ) ∣ z i := by omega
    have e : (2:ℤ) ∣ z i*(z i-1) := d.elim (fun h => dvd_mul_of_dvd_right h _)
      (fun h => dvd_mul_of_dvd_left h _)
    have g : (4:ℤ) ∣ y i.val*(z i*(z i-1)) := mul_dvd_mul (yz _) e
    have a : c (i.val+i.val)=2*s i.val+s (i.val+1) := by
      rw [c,←two_mul,even,DiatomicLift.odd]
      ring
    have t : (2:ℤ) ∣ (∑ j ∈ U, c (j.val+i.val)*z j*z i) -
        (s (i.val+2)*z i)*(∑ j ∈ U, s (j.val+2)*z j) -
        (s (i.val+3)*z i)*(∑ j ∈ U, s (j.val+3)*z j) := by
      simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      convert dvd_mul_of_dvd_left (cross j.val i.val) (z i*z j) using 1
      ring
    have sym : (∑ j ∈ U, c (j.val+i.val)*z j*z i) = ∑ j ∈ U, c (i.val+j.val)*z i*z j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm]
      ring
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib]
    rw [←sym,a]
    obtain ⟨u,hu⟩:=ih
    obtain ⟨v,hv⟩:=g
    obtain ⟨w,hw⟩:=t
    refine ⟨u+v+w,?_⟩
    unfold y at hu hv ⊢
    linear_combination hu+hv+2*hw

lemma seq (f : ℕ → ℤ) (a : ℕ)
    (h0 : (2:ℤ) ∣ f 0) (h1 : (2:ℤ) ∣ f 1)
    (rec : ∀ i, i+2 ≤ a → (4:ℤ) ∣ f i+f (i+1)+f (i+2)) (j : ℕ) (hj : j≤a) :
    (4:ℤ) ∣ f j - f 0*s (j+2) - f 1*s (j+3) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      have e : (4:ℤ) ∣ f 1*2 := by omega
      norm_num [s2,b3]
      omega
    | 1 =>
      have e4 : s 4=1 := (even 2).trans s2
      norm_num [b3,e4]
      omega
    | j+2 =>
      have h:=rec j hj
      have i0:=ih j (by omega) (by omega)
      have i1:=ih (j+1) (by omega) (by omega)
      have e (m : ℕ) (v : ℤ) (hv : (2:ℤ) ∣ v) :
          (4:ℤ) ∣ v*s m+v*s (m+1)+v*s (m+2) := by
        rw [←mul_add,←mul_add,two]
        exact mul_dvd_mul hv (dvd_mul_right _ _)
      have e0:=e (j+2) _ h0
      have e1:=e (j+3) _ h1
      simp only [Nat.add_assoc,Nat.reduceAdd] at i1 e0 e1 ⊢
      omega

lemma trace (p : Pair k u v) (f : ℕ → ℤ)
    (h0 : (2:ℤ) ∣ f 0) (h1 : (2:ℤ) ∣ f 1)
    (rec : ∀ i, i+2 ≤ 4*k → (4:ℤ) ∣ f i+f (i+1)+f (i+2)) :
    (4:ℤ) ∣ S (u++v) f - f 0 := by
  let g := fun i => f 0*s (i+2)+f 1*s (i+3)
  have h (a : ℕ) (l : List ℕ) (hl : peak a l) (ha : a≤k+1) :
      (4:ℤ) ∣ S l f - S l g := by
    rw [←S_sub]
    rw [DiatomicPair.support hl _ (fun i => if i≤4*k then f i-g i else 0) (by
      intro i hi
      rw [if_pos (by omega)])]
    apply modZero
    intro i
    split_ifs with hi
    · simpa only [g,←sub_sub] using seq f _ h0 h1 rec i hi
    exact dvd_zero _
  have e:=dvd_add (h k u p.1.1 (by omega)) (h (k+1) v p.2.1.1 le_rfl)
  have a : (4:ℤ) ∣ f 0*(Y u 2+Y v 2-s 2) := mul_dvd_mul h0 (p.2.2.1 _)
  have d : (4:ℤ) ∣ f 1*(Y u 3+Y v 3-s 3) := mul_dvd_mul h1 (p.2.2.1 _)
  simp only [g,S_add,S_mul] at e
  rw [S_app]
  unfold Y at a d
  rw [s2,mul_sub,mul_add,mul_one] at a
  rw [b3,mul_sub,mul_add] at d
  omega

lemma ylin (z : Fin n → ℤ) (j : ℕ) :
    (4:ℤ) ∣ ev y z j+ev y z (j+1)+ev y z (j+2)-2*ev t z (j+1) := by
  simp only [ev,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  simp only [←Nat.add_assoc,←add_mul,←mul_assoc,←sub_mul]
  exact dvd_mul_of_dvd_left (yrec _) _

lemma shiftRec (p : Pair k u v) (hm : m=4*k+3) (z : Fin (m+1) → ℤ)
    (hz : ∀ i < m, (4:ℤ) ∣ ev t (W (m+1) v+2 • z) (i+1))
    (i : ℕ) (hi : i+2 ≤ 4*k) :
    (4:ℤ) ∣ (ev y z i + shift v i + y (i+2)) +
      (ev y z (i+1) + shift v (i+1) + y (i+1+2)) +
      (ev y z (i+2) + shift v (i+2) + y (i+2+2)) := by
  have h:=hz i (by omega)
  rw [evadd,ev,Wev p (by omega) (fun j => t (j+(i+1)))] at h
  have g (j : ℕ) : t (j+1+(i+1)) + t (j+2+(i+1)) + t (j+3+(i+1)) =
      t (j+(i+2))+t (j+(i+3))+t (j+(i+4)) := by
    rw [show j+1+(i+1)=j+(i+2) by omega,show j+2+(i+1)=j+(i+3) by omega,
      show j+3+(i+1)=j+(i+4) by omega]
  simp only [g,S_add] at h
  have a:=ylin z i
  have b:=yrec (i+2)
  have d:=two (i+3)
  simp only [shift,T,Nat.add_assoc,Nat.reduceAdd] at b d ⊢
  omega

lemma alpha2 (U : List ℕ) (i : ℕ) : (2:ℤ) ∣ alpha U i := modZero _ _ _ fun _ => yz _

lemma alphaRec (p : Pair k u v) (i : ℕ) (hi : i+2 ≤ 4*k+3) :
    (4:ℤ) ∣ alpha (u++v) i+alpha (u++v) (i+1)+alpha (u++v) (i+2) := by
  have e : (4:ℤ) ∣ alpha (u++v) i+alpha (u++v) (i+1)+alpha (u++v) (i+2)-
      2*T (u++v) (i+1) := by
    simp only [alpha,T,←S_mul,←S_add,←S_sub]
    apply modZero
    intro j
    simp only [←Nat.add_assoc]
    exact yrec _
  have g:=Vrows p (by omega : 4*k<4*k+1) (le_refl (4*k+2)) i (by omega)
  rw [ev,Vev p (by omega) (fun j => t (j+(i+1)))] at g
  change (2:ℤ) ∣ T (u++v) (i+1) at g
  omega

lemma diagY (p : Pair k u v) (hm : m=4*k+3) (z : Fin (m+1) → ℤ)
    (hz : ∀ i < m, (4:ℤ) ∣ ev t (W (m+1) v+2 • z) (i+1)) :
    (4:ℤ) ∣ ev y z 0 - (alpha (u++v) 0*ev s z 2 + alpha (u++v) 1*ev s z 3 +
        S (u++v) (shift v) + alpha (u++v) 2 - shift v 0 - y 2) := by
  have h (i : ℕ) (hi : i≤1) : (2:ℤ) ∣ ev y z i + shift v i + y (i+2) := by
    apply dvd_add _ (yz _)
    apply dvd_add
    · exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (yz _) _
    exact p.2.1.2.2 (i+2) (by omega) (by omega)
  have e:=trace p (fun i => ev y z i + shift v i + y (i+2))
    (h 0 (by decide)) (h 1 le_rfl) (shiftRec p hm z hz)
  have comm (U : List ℕ) : S U (ev y z) = ∑ j, alpha U j.val * z j := by
    induction U with
    | nil => simp [alpha]
    | cons i U ih =>
      rw [S_cons,ih,ev]
      simp only [alpha,S_cons,add_mul,Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm]
  have g : (4:ℤ) ∣ S (u++v) (ev y z)-alpha (u++v) 0*ev s z 2-alpha (u++v) 1*ev s z 3 := by
    rw [comm]
    simp only [ev,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    simp only [←mul_assoc,←sub_mul]
    exact dvd_mul_of_dvd_left (seq _ _ (alpha2 _ _) (alpha2 _ _) (alphaRec p) i.val (by omega)) _
  simp only [S_add,zero_add] at e
  unfold alpha at g ⊢
  omega

def sumQ (v : List ℕ) (i : ℕ) :=
  S v (fun j => T v (j+2+i)+T v (j+3+i)+T v (j+4+i))

lemma sumQeq (p : Pair k u v) (hn : 4*k+3<n) (h : ℕ) :
    qev v (W n v) h = sumQ v h := by
  have e (i : ℕ) : ev t (W n v) (i+1+h) =
      T v (i+2+h)+T v (i+3+h)+T v (i+4+h) := by
    rw [ev,Wev p hn (fun j => t (j+(i+1+h)))]
    simp only [T,← S_add]
    congr 1
    funext j
    rw [show j+1+(i+1+h)=j+(i+2+h) by omega,show j+2+(i+1+h)=j+(i+3+h) by omega,
      show j+3+(i+1+h)=j+(i+4+h) by omega]
  simp only [qev,sumQ,e]

lemma crossW (p : Pair k u v) (hn : 4*k+3<n) (f : Fin n → ℤ) :
    dot c f (W n v) = 2*(qev v f 0 + qev v f 1) := by
  have e (i : ℕ) : ev c f (i+1)+ev c f (i+2)+ev c f (i+3) =
      2*(ev t f (i+1+0)+ev t f (i+1+1)) := by
    simp only [ev,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h1:=two (j.val+(i+1))
    have h2:=two (j.val+(i+2))
    simp only [c,Nat.add_assoc,Nat.reduceAdd] at h1 h2 ⊢
    linear_combination (f j)*h1+(f j)*h2
  rw [dot,Wev p hn (ev c f)]
  simp only [e,S_mul,S_add,qev]

lemma q4 (p : Pair k u v) (hm : m=4*k+3) (f : Fin (m+1) → ℤ)
    (hf : ∀ i < m, (4:ℤ) ∣ ev t f (i+1)) (h : ℕ) (hh : h≤1) :
    (4:ℤ) ∣ qev v f h := by
  rw [qev,DiatomicPair.support p.2.1.1 _ (fun i => if i+h < m then ev t f (i+1+h) else 0)
    (by intro i hi; rw [if_pos (by omega)])]
  apply modZero
  intro i
  split_ifs with h'
  · rw [show i+1+h=i+h+1 by omega]
    exact hf _ h'
  exact dvd_zero _

def beta (u v : List ℕ) :=
  S (u++v) (shift v) + alpha (u++v) 2 - shift v 0 - y 2

def bit (u v : List ℕ) :=
  let q:=sumQ v 0
  let r:=sumQ v 1;
  (-2 * (q+r) + q^2 + r^2 + 2 * alpha (u++v) 0 * q + 2 * alpha (u++v) 1 * r + 4 * beta u v)

lemma spread {a q x : ℤ} (ha : (2:ℤ) ∣ a) (h : (4:ℤ) ∣ q+2*x) :
    (16:ℤ) ∣ q^2 + 2*a*q - 4*(x^2+a*x) := by
  have g : (4:ℤ) ∣ q-2*x := by omega
  have e : (4:ℤ) ∣ q-2*x+2*a := by omega
  rw [show q^2 + 2*a*q - 4*(x^2+a*x)=(q-2*x)*(q+2*x+2*a) by ring]
  exact mul_dvd_mul g (show (4:ℤ) ∣ q+2*x+2*a by omega)

lemma evalBit (p : Pair k u v) (hm : m=4*k+3) (f : Fin (m+1) → ℤ)
    (h0 : f 0=0) (pf : primitive f) (hf : ∀ i < m, (4:ℤ) ∣ ev t f (i+1)) :
    (16:ℤ) ∣ bit u v-dot c f f := by
  have hn : 4*k+3 < m+1 := by omega
  have hr : regular 1 m:=regular0 _ _ (by decide) (.inl (by omega))
  have hf' : rows m f := fun i hi => dvd_trans (by decide : (2:ℤ) ∣ 4) (hf i hi)
  obtain ⟨z,hz⟩:=unique (.inl hr) f _ hf' (Wrows p hm) pf (primW p hn)
  have z0 : (2:ℤ) ∣ z 0 := by
    have row0 (l : List ℕ) (d : ℕ) : col (m+1) l (d+1) 0=0 := by
      induction l with
      | nil => simp [col]
      | cons i l ih => simpa [col] using ih
    rw [hz,Pi.add_apply,two_smul,Pi.add_apply,W,Pi.add_apply,Pi.add_apply,
      row0 _ 0,row0 _ 1,row0 _ 2] at h0
    omega
  have q0:=q4 p hm f hf 0 (by decide)
  have q1:=q4 p hm f hf 1 (by decide)
  have x:=DiatomicQuarter.testDiag p hm z z0
  have w:=DiatomicQuarter.diagonal z
  have d:=qmod p (by omega) z
  have e : (2:ℤ) ∣ ev s z 3-ev s z 0 := by
    rw [ev,ev,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [←sub_mul,Nat.add_zero]
    exact dvd_mul_of_dvd_left (per _) _
  have g : dot c f f = -2*(sumQ v 0+sumQ v 1)+4*(qev v f 0+qev v f 1)+4*dot c z z := by
    rw [hz,expand,DiatomicSecond.symm c (W _ _) z,crossW p hn,crossW p hn,qadd,qadd,sumQeq p hn,sumQeq p hn]
    ring
  rw [hz,qadd,sumQeq p hn] at q0 q1
  have a0 := spread (q:=sumQ v 0) (x:=ev s z 2) (alpha2 (u++v) 0) (by omega)
  have a1 := spread (q:=sumQ v 1) (x:=ev s z 3) (alpha2 (u++v) 1) (by omega)
  have l:=polar z
  have b:=diagY p hm z (hz ▸ hf)
  have eq : ev y z 0 - (alpha (u++v) 0*ev s z 2 + alpha (u++v) 1*ev s z 3 +
        S (u++v) (shift v) + alpha (u++v) 2 - shift v 0 - y 2) =
      ev y z 0 - (alpha (u++v) 0*ev s z 2 + alpha (u++v) 1*ev s z 3 + beta u v) := by
    unfold beta
    ring
  rw [eq] at b
  have b0:=q4 p hm f hf 0 (by decide)
  have b1:=q4 p hm f hf 1 (by decide)
  rw [g]
  unfold bit
  dsimp only
  omega

lemma bitTail (p : Pair k u v) (hm : m=4*k+3) (g : Fin m → ℤ)
    (pg : primitive g) (hg : ∀ i : Fin m, (4:ℤ) ∣ ev t g (i.val+2)) :
    (16:ℤ) ∣ bit u v -
      (dot (fun i => s (i+2)) g g + dot (fun i=>s (i+3)) g g) := by
  let f : Fin (m+1) → ℤ := Fin.cons 0 g
  have h0 : f 0=0 := by simp [f]
  have hf : ∀ i < m, (4:ℤ) ∣ ev t f (i+1) := by
    intro i hi
    rw [ev,Fin.sum_univ_succ]
    simpa only [f,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,mul_zero,zero_add,
      show ∀ j : ℕ, j+1+(i+1)=j+(i+2) by intro;omega,ev] using hg ⟨i,hi⟩
  have pf : primitive f := by
    obtain ⟨i,hi⟩:=pg
    exact ⟨i.succ,by simpa [f] using hi⟩
  have e:=evalBit p hm f h0 pf hf
  have r : dot c f f=dot (fun i => s (i+2)) g g+dot (fun i=>s (i+3)) g g := by
    simp only [dot,ev,Fin.sum_univ_succ,f,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,mul_zero,
      zero_add,c,add_mul,Finset.sum_add_distrib,
      show ∀ i j : ℕ,i+1+(j+1)=i+j+2 by intros;omega,Nat.add_assoc,Nat.reduceAdd]
  rwa [r] at e

end
end DiatomicPhase

theorem stern_diatomic_quarter_second_bit (k : ℕ) (u v : List ℕ)
    (hp : DiatomicPair.Pair k u v) (h : (16:ℤ) ∣ DiatomicPhase.bit u v - 8) :
    (Matrix.of (fun i j : Fin (8*k+6) =>
      (sternDiatomic (i.val+j.val+4) : ℚ) + sternDiatomic (i.val+j.val+5) +
        sternDiatomic (i.val+j.val+6))).det ≠ 0 := by
  obtain ⟨p,ho,hp',he,h2,_⟩:=stern_diatomic_filtered_scaled_kernel k
  have e:=DiatomicPhase.bitTail hp rfl p ⟨_,ho⟩ hp'
  exact stern_diatomic_quarter_second_test k p ho hp' he h2 (by omega)
