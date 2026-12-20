import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicThreeBitRule
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_filtered_gap_density

Topic: elementary_number_theory   Node: 2fca694c3ad8

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A step toward excluding singularity in the first doubling of the three-term filter.

For any natural numbers r and n with n≤16·4^r, eight times the number of natural indices k<n for which the square matrix of order 8k+6 with rational entries s(i+j+4)+s(i+j+5)+s(i+j+6) has determinant zero is at most 3n+2376·2^r. Here s is the diatomic sequence and rows i and columns j start at zero.
-/

namespace DiatomicFive
open DiatomicPair DiatomicOrigin DiatomicDigits Finset
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3800
set_option linter.unusedSimpArgs false
variable {k : ℕ} {u v : List ℕ}
abbrev pattern (k : ℕ) := LUMoment.hankel DiatomicBlocks.t 4 (8*k+6)
def miss (k : ℕ) : ℤ := if (pattern k).det=0 then 1 else 0
def gap (n : ℕ) : ℤ := 8*(∑ k ∈ range n, miss k)-3*n
def digit (k : ℕ) : ℤ := if phase k%2=0 then 1 else 0
def error (k : ℕ) : ℤ := digit k+digit (2*k)-1

lemma digOdd (k : ℕ) : digit (2*k+1)=digit k := by rw [digit,oddPhase,digit]
lemma digPair (k : ℕ) : digit (4*k)+digit (4*k+2)=1 := by
  rw [show 4*k=2*(2*k) by omega,show 2*(2*k)+2=2*(2*k+1) by omega]
  unfold digit
  rw [evenPhase,evenPhase]
  rw [show 2*k%2=0 by omega,show (2*k+1)%2=1 by omega,show 2*k/2=k by omega,
    show (2*k+1)/2=k by omega,show 2*k/4=k/2 by omega,show (2*k+1)/4=k/2 by omega]
  split_ifs <;> omega
lemma errStep (k : ℕ) : error (2*k) + error (2*k+1)=error k := by
  unfold error
  rw [digOdd,show 2*(2*k)=4*k by omega,show 2*(2*k+1)=4*k+2 by omega]
  have := digPair k
  omega
lemma errBound (k : ℕ) : error k ≤ 1 := by unfold error digit; split_ifs <;> omega

lemma limited (k : ℕ) : miss k ≤ 1 := by unfold miss;split <;> omega
lemma allowed (k : ℕ) (h : (2:ℤ) ∣ phase k + ↑(k%2)) : miss k=0 :=
  if_neg (regular k h)
lemma missOdd (k : ℕ) : miss (2*k+1)≤digit k := by
  unfold digit
  split
  · exact limited _
  rw [allowed _ (by rw [oddPhase];omega)]
lemma oddCount (k : ℕ) :
    miss (16*k+1)+miss (16*k+3)+miss (16*k+5)+miss (16*k+7)+
    miss (16*k+9)+miss (16*k+11)+miss (16*k+13)+miss (16*k+15) ≤ 4+error k := by
  have h (i : ℕ) : miss (16*k+(2*i+1)) ≤ digit (8*k+i) := by
    rw [show 16*k+(2*i+1)=2*(8*k+i)+1 by omega]
    exact missOdd _
  have g (j : ℕ) : digit (8*k+(2*j+1))=digit (4*k+j) := by
    rw [show 8*k+(2*j+1)=2*(4*k+j)+1 by omega,digOdd]
  have a:=digPair (2*k)
  have b:=digPair (2*k+1)
  have c:=digPair k
  have d:=digOdd (2*k)
  have e:=digOdd (2*k+1)
  have f:=digOdd k
  have g0:=g 0
  have g1:=g 1
  have g2:=g 2
  have g3:=g 3
  have h0:=h 0
  have h1:=h 1
  have h2:=h 2
  have h3:=h 3
  have h4:=h 4
  have h5:=h 5
  have h6:=h 6
  have h7:=h 7
  simp only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,
    show 4*(2*k)=8*k by omega,show 4*(2*k+1)=8*k+4 by omega,
    show 8*k+4+2=8*k+6 by omega,show 2*(2*k)=4*k by omega,show 2*(2*k+1)+1=4*k+3 by omega] at *
  unfold error
  omega

lemma evenCount (k : ℕ) : miss (16*k)=0 ∧ miss (16*k+6)=0 ∧ miss (16*k+10)=0 ∧ miss (16*k+12)=0 := by
  refine ⟨allowed _ ?_,allowed _ ?_,allowed _ ?_,allowed _ ?_⟩
  · rw [show 16*k=2*(8*k) by omega,evenPhase];omega
  · rw [show 16*k+6=2*(8*k+3) by omega,evenPhase];omega
  · rw [show 16*k+10=2*(8*k+5) by omega,evenPhase];omega
  · rw [show 16*k+12=2*(8*k+6) by omega,evenPhase];omega

open DiatomicCount

lemma connect {a b c w : ℤ} (h : Stable u v a b c w) :
    (16:ℤ) ∣ DiatomicQuarter.residue (O u v)-2*read1 u v := by
  have e:=dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (6:ℤ))
    (dvd_mul_of_dvd_right h.r2 (6:ℤ))) (dvd_add h.r3 (dvd_mul_of_dvd_right h.r4 (2:ℤ))))
    (dvd_add (dvd_add h.r8 (dvd_mul_of_dvd_right h.r10 (6:ℤ)))
      (dvd_add h.r11 (dvd_mul_of_dvd_right h.r12 (4:ℤ)))))
    (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (3:ℤ)) (dvd_mul_of_dvd_right h.r14 (2:ℤ)))
      (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) h.r16) (dvd_add h.r22 h.r27)))
  apply fromDvd e
  clear e h
  simp only [R1,R2,R3,R4,R8,R10,R11,R12,R13,R14,R15,R16,R22,R27,
    DiatomicQuarter.residue,read1,oo,n2,n3,n5,n6,n7,n8]
  omega

structure Cert (k : ℕ) (u v : List ℕ) : Prop where
  pair : Pair k u v
  valid : Valid u v
  stable : ∃ a b c w, Stable u v a b c w
lemma Cert.left (p : Cert k u v) : Cert (2*k) (E u) (O u v) := by
  obtain ⟨_,_,_,_,s⟩:=p.stable
  exact ⟨p.pair.evenPair,p.valid.left,_,_,_,_,evS s⟩
lemma Cert.right (p : Cert k u v) : Cert (2*k+1) (O u v) (E v) := by
  obtain ⟨_,_,_,_,s⟩:=p.stable
  exact ⟨p.pair.oddPair,p.valid.right,_,_,_,_,odS s⟩
lemma existsCert (k : ℕ) (hk : 1≤k) : ∃ u v, Cert k u v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=1
    · subst k
      exact ⟨[0],E [0],DiatomicPair.start.oddPair,initial,_,_,_,_,odS base⟩
    obtain ⟨_,_,t⟩:=ih (k/2) (by omega) (by omega)
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with e|e
    · rw [e]; exact ⟨_,_,t.left⟩
    rw [e]; exact ⟨_,_,t.right⟩

lemma evenOne (p : Cert k u v) : 2*miss (2*k) ≤ 1-sign (read1 u v) := by
  obtain ⟨_,_,_,_,h⟩:=p.stable
  have c:=connect h
  have s:=DiatomicQuarter.always p.pair.evenPair
  by_cases e : (16:ℤ) ∣ DiatomicQuarter.residue (O u v)
  · have t : miss (2*k)=0 := if_neg (stern_diatomic_quarter_gap_test _ _ _ p.pair.evenPair e)
    have :=bounded (read1 u v)
    omega
  have eq : sign (read1 u v)= -1 := by rw [sign,if_pos (by omega)]
  have := limited (2*k)
  omega

lemma first (p : Cert k u v) :
    gap (16*(k+1)) ≤ gap (16*k)+8*error k-4*((start u v).b+(start u v).h) := by
  have a:=evenOne p.left.left.right
  have b:=evenOne p.left.right.left
  have c:=evenOne p.right.left.left
  have d:=evenOne p.right.right.right
  have h:=p.valid
  rw [rightSign1 h.left.left,leftSign3 h.left,leftSign5 h,show 2*(2*(2*(2*k))+1)=16*k+2 by omega] at a
  rw [leftSign1 h.left.right,rightSign2 h.left,leftSign5 h,show 2*(2*(2*(2*k)+1))=16*k+4 by omega] at b
  rw [leftSign1 h.right.left,leftSign2 h.right,rightSign4 h,show 2*(2*(2*(2*k+1)))=16*k+8 by omega] at c
  rw [rightSign1 h.right.right,rightSign3 h.right,rightSign6 h,show 2*(2*(2*(2*k+1)+1)+1)=16*k+14 by omega] at d
  obtain ⟨g0,g1,g2,g3⟩:=evenCount k
  have e:=oddCount k
  rw [show 16*(k+1)=16*k+16 by omega]
  simp only [gap,DiatomicCount.start,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

lemma interval (p : Cert k u v) (n : ℕ) :
    gap (16*((k+1)*2^n)) ≤ gap (16*(k*2^n))+8*error k-
      4*((total u v n).b+(total u v n).h) := by
  induction n generalizing k u v with
  | zero => simpa [total] using first p
  | succ n ih =>
    have x:=ih p.left
    have y:=ih p.right
    rw [show (k+1)*2^(n+1)=(2*k+1+1)*2^n by ring,show k*2^(n+1)=2*k*2^n by ring,
      binary p.valid n,←errStep]
    dsimp only [DiatomicCount.add]
    omega

lemma lowerPair (u v : List ℕ) (r : ℕ) :
    -(64*2^r) ≤ (total u v (2*r)).b+(total u v (2*r)).h := by
  let z:=total u v (2*r)
  have h : totalSq z ≤ 338*((2:ℤ)^r)^2 := by
    simpa only [z,←pow_mul,mul_comm 2 r] using scaled u v (2*r)
  have e : X z^2 ≤ totalSq z := by
    have hp:=positive_form 0 (Y z) (Y' z) (Z z) (Z' z)
    unfold totalSq form
    unfold form at hp
    linarith
  have t : 0 ≤ (2:ℤ)^r := by positivity
  have l : -(19*(2:ℤ)^r) ≤ X z := by nlinarith
  have d : -(19*(2:ℤ)^r) ≤ (step z).a := by nlinarith [growth z,control (step z)]
  have a : -(13*(2:ℤ)^r) ≤ z.a := lower u v r
  change _ ≤ z.b+z.h
  dsimp only [X,step] at l d
  omega

def spanN (r : ℕ) := 16*4^r
lemma spanS (r : ℕ) : spanN (r+1)=4*spanN r := by unfold spanN;ring
lemma full (k r : ℕ) (hk : 1 ≤ k) :
    gap ((k+1)*spanN r) ≤ gap (k*spanN r)+264*(2:ℤ)^r := by
  obtain ⟨u,v,h⟩:=existsCert k hk
  have hi:=interval h (2*r)
  have hw (k : ℕ) : 16*(k*2^(2*r))=k*spanN r := by
    rw [pow_mul,spanN,show (2:ℕ)^2=4 by rfl]
    ring
  rw [hw,hw] at hi
  have hl:=lowerPair u v r
  have:=errBound k
  have hp : 0 < (2:ℤ)^r := by positivity
  omega

lemma inc (a b : ℕ) (h : a≤b) : gap b ≤ gap a+5*((b:ℤ)-a) := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have t : gap (b+1) ≤ gap b+5 := by
      rw [gap,gap,sum_range_succ,Nat.cast_add,Nat.cast_one]
      have := limited b
      omega
    omega

lemma uniform (k r : ℕ) :
    gap ((k+1)*spanN r) ≤ gap (k*spanN r)+792*(2:ℤ)^r := by
  by_cases hk : k=0
  · subst k
    simp only [zero_add,one_mul,zero_mul]
    induction r with
    | zero =>
      change gap 16 ≤ gap 0 + _
      have := inc 0 16 (by omega)
      rw [pow_zero]
      omega
    | succ r ih =>
      have a := full 1 r (by decide)
      have b := full 2 r (by decide)
      have c := full 3 r (by decide)
      norm_num at a b c
      rw [spanS,pow_succ]
      omega
  · have := full k r (by omega)
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    omega

lemma partialBound (r k n : ℕ) (hl : k*spanN r ≤ n) (hu : n ≤ (k+1)*spanN r) :
    gap n ≤ gap (k*spanN r)+2376*(2:ℤ)^r := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero]
    have := inc _ _ hl
    rw [show spanN 0=16 by rfl] at hl hu this ⊢
    omega
  | succ r ih =>
    have lo : k*spanN (r+1) = (4*k)*spanN r := by rw [spanS]; ring
    have hi : (k+1)*spanN (r+1) = (4*k+3+1)*spanN r := by rw [spanS]; ring
    rw [lo] at hl ⊢
    rw [hi] at hu
    rw [pow_succ]
    have a := uniform (4*k) r
    have b := uniform (4*k+1) r
    have c := uniform (4*k+2) r
    rw [show 4*k+1+1=4*k+2 by omega] at b
    rw [show 4*k+2+1=4*k+3 by omega] at c
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    by_cases h₁ : n ≤ (4*k+1)*spanN r
    · have := ih (4*k) hl h₁
      omega
    by_cases h₂ : n ≤ (4*k+2)*spanN r
    · have := ih (4*k+1) (by omega) h₂
      omega
    by_cases h₃ : n ≤ (4*k+3)*spanN r
    · have := ih (4*k+2) (by omega) h₃
      omega
    have := ih (4*k+3) (by omega) hu
    omega

end
end DiatomicFive

theorem stern_diatomic_filtered_gap_density (r n : ℕ) (hn : n ≤ 16*4^r) :
    8 * (∑ k ∈ Finset.range n, if
      (Matrix.of (fun i j : Fin (8*k+6) => (sternDiatomic (i.val+j.val+4) : ℚ) +
        sternDiatomic (i.val+j.val+5) + sternDiatomic (i.val+j.val+6))).det = 0 then (1:ℤ) else 0) ≤
      3*(n:ℤ) + 2376 * 2^r := by
  have h:=DiatomicFive.partialBound r 0 n (by simp) (by simpa [DiatomicFive.spanN] using hn)
  rw [zero_mul,DiatomicFive.gap,DiatomicFive.gap,Finset.range_zero,Finset.sum_empty,Nat.cast_zero] at h
  change 8*(∑ k ∈ Finset.range n,DiatomicFive.miss k) ≤ _
  omega
