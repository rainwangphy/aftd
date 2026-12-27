import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicAdjugateWordDivisibility
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.LuTraceHankelPrefix

/-!
# stern_diatomic_extra_moment_bit

Topic: elementary_number_theory   Node: 2f33b99246be

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Word moments of the unshifted half-filter.

For natural m,a,p and every Boolean word w of length at most 2^a, the scalar DiatomicBatch.moment p m a w at order 4·2^a(m+1) is divisible by 2^(length(w)+1) in the ring modulo 2^(p+1).
-/

namespace DiatomicDepth
open DiatomicRay DiatomicRep DiatomicPair Matrix LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n m k d a : ℕ} {u v : List ℕ}

lemma turnOne (f : ℕ → ℤ) (d i : ℕ) :
    tri d (fun j=>tri 1 f j) i=tri (d+1) f i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [triSucc,triSucc (d+1),ih,ih,ih]
lemma lastEven (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    {l : ℕ} (hl : l≤d+1) (z : Z n) (hz : level l z) :
    (2:ℤ) ∣ DiatomicSecond.W n v ⬝ᵥ z := by
  rw [dotProduct_comm]
  have a (i : Fin n) : z i = atN z i.val := by simp [atN,i.isLt]
  simp only [dotProduct]
  conv => rhs;arg 2;ext i;lhs;rw [a i]
  rw [DiatomicSecond.Wev p (by omega) (atN z)]
  apply h
  have t : test (4*k+3) l (fun i=>atN z (i+1)) := by
    intro i hi
    rw [commute]
    exact hz _ (by omega) (by omega)
  intro i hi
  change (2:ℤ) ∣ tri d (fun j=>tri 1 (fun b=>atN z (b+1)) j) i
  rw [turnOne]
  exact extend t hl i (by omega)
lemma gainInt (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    {r y : Z n} (hr : r=DiatomicSecond.W n v+(2:ℤ) • y)
    (w : List Bool) (hw : w.length≤d+1) (i : Fin n) (hi : i.val=0) :
    (2:ℤ)^(w.length+1) ∣ ∑ j, word n w j i * r j := by
  have h0 : level 0 (Pi.single i 1) := by
    intro t ht lt
    have f : t < n:=by omega
    have g : (⟨t,f⟩:Fin n)≠i:=by intro eq;have:=congrArg Fin.val eq;simp [hi] at this;omega
    simp [tri,atN,f,Pi.single_apply,g]
  obtain ⟨z,hz,s⟩:=scaled p e h _ 0 h0 w (by simpa using hw)
  simp only [Nat.zero_add] at s
  have q:=lastEven p e h hw z s
  rw [dotProduct_comm] at q
  change _ ∣ (fun j=>word n w j i) ⬝ᵥ r
  rw [mulVec_single_one] at hz
  change (fun j=>word n w j i)=_ at hz
  rw [hz,smul_dotProduct,smul_eq_mul,pow_succ]
  apply mul_dvd_mul (dvd_refl _)
  rw [hr,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact dvd_add q (dvd_mul_right _ _)
end
end DiatomicDepth

namespace DiatomicGain
open DiatomicBatch DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
variable {m a p n : ℕ}
lemma oddUnit {L : ℤ} (h : ¬ 2 ∣ L) : IsUnit (L:Z p) := by
  obtain ⟨u,v,e⟩:=((Int.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right (n:=p+1))
  have f:=congrArg (fun t:ℤ=>(t:Z p)) e
  push_cast at f
  have z : (2:Z p)^(p+1)=0:=by exact_mod_cast (ZMod.natCast_self (2^(p+1)))
  rw [z,mul_zero,add_zero] at f
  exact ⟨⟨_,(u:Z p),by rw [mul_comm];exact f,f⟩,rfl⟩
def bar (p : ℕ) (r : DiatomicRep.Z n) : V p n := fun i=>(r i:Z p)
lemma scaledSeed (r : DiatomicRep.Z (order m a)) (L : ℤ)
    (kr : ∀ z, DiatomicRep.form (DiatomicRep.B 0) r z=L*DiatomicRay.atN z 0) :
    bar p r=(L:Z p) • solve (unitV p (zeroI m a)) := by
  apply (regOrd ..).kinj
  rw [mulVec_smul,(regOrd ..).mul]
  funext i
  have g:=kr (Pi.single i 1)
  rw [DiatomicRep.symm,DiatomicRay.kk,single_dotProduct,one_mul] at g
  have u:=congrArg (fun t:ℤ=>(t:Z p)) g
  have b : 0<order m a:=by unfold order;positivity
  simp only [DiatomicRay.atN,b,dif_pos,Pi.single_apply] at u
  change _=((L*(if zeroI m a=i then 1 else 0):ℤ):Z p) at u
  simp [DiatomicRay.full,LUMoment.hankel,mulVec,dotProduct,DiatomicRep.b] at u
  simpa [bar,K,unitV,mulVec,dotProduct,eq_comm] using u

lemma first (m a p : ℕ) (w : List Bool) (h : w.length≤2^a) :
    (2:Z p)^(w.length+1) ∣ moment p m a w := by
  obtain ⟨k,u,v,hk,pk,killV⟩:=DiatomicDepth.lists a m
  have e : order m a=4*k+4:=by unfold order;omega
  obtain ⟨r,L,ho,kr,hr⟩:=DiatomicRay.solution (n:=order m a) (by omega) (by omega)
  obtain ⟨y,hy⟩:=DiatomicRay.sameW pk e r L ho kr hr
  have t:=DiatomicDepth.gainInt pk e killV hy w.reverse (by rw [List.length_reverse];omega) (zeroI m a) rfl
  rw [List.length_reverse] at t
  have eq : DiatomicDepth.word (order m a) w.reverse=(w.reverse.map (factor (order m a))).prod := by
    rfl
  rw [eq] at t
  apply (oddUnit (p:=p) ho).dvd_mul_left.mp
  unfold moment
  rw [←smul_eq_mul,←Pi.smul_apply,←run_scale,←scaledSeed _ _ kr,seqRun,mulVec,dotProduct]
  have a0 (j : Fin (order m a)) : seqM p (order m a) w (zeroI m a) j =
      Ring.inverse (K p (order m a)).det ^ w.length *
        (((w.reverse.map (factor (order m a))).prod j (zeroI m a) : ℤ):Z p) := by
    change (seqM p (order m a) w)ᵀ j (zeroI m a)=_
    rw [transSeq,Matrix.smul_apply,smul_eq_mul]
    rfl
  simp only [a0,bar,mul_assoc,←Finset.mul_sum]
  apply dvd_mul_of_dvd_right
  have g:=Int.cast_dvd_cast (α:=Z p) _ _ t
  simpa only [Int.cast_pow,Int.cast_ofNat,Int.cast_sum,Int.cast_mul] using g
end
end DiatomicGain

theorem stern_diatomic_extra_moment_bit (m a p : ℕ) (w : List Bool) (hw : w.length≤2^a) :
    (2:DiatomicState.Z p)^(w.length+1) ∣ DiatomicBatch.moment p m a w := by
  exact DiatomicGain.first m a p w hw
