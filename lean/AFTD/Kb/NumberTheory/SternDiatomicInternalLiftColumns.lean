import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInternalLiftFrame
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomic

/-!
# stern_diatomic_internal_lift_columns

Topic: elementary_number_theory   Node: e4a0b5ebaef7

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Moving an internal bit at unrestricted orders on the half-grid.

At order 4h with h at least two, the stated core and terminal row conditions produce two approximate inverse columns modulo four and a characteristic vector modulo two with vanishing second coordinate.
-/

namespace DiatomicSlot.Corner
open DiatomicPair DiatomicLift
open DiatomicSecond (ev col)
open DiatomicRay (atN approx char)
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

variable {n h j d b : ℕ} {p v w : List ℕ}

def X (n d : ℕ) (v w : List ℕ) :=
  (-1 : ℤ) • (col n v 1 + col n v 2 + col n v 3) +
  (2 : ℤ) • ((d : ℤ) • col n w 2 + col n w 1)
def Y (n d : ℕ) (v w : List ℕ) :=
  (-1 : ℤ) • (col n v 0 + col n v 1 + col n v 2) +
  (2 * (1 + d) : ℤ) • (col n v 1 + col n v 2 + col n v 3) +
  (2 : ℤ) • ((d : ℤ) • col n w 1 + col n w 0)
def C (n : ℕ) (v : List ℕ) := col n v 2 + col n v 3

lemma colEval (hp : Bound h p) (hj : j ≤ 3) (g : ℕ → ℤ) :
    ∑ i : Fin (4*h), g i.val * col (4*h) p j i = S p (fun k => g (k+j)) := by
  induction p with
  | nil => simp [col]
  | cons k p ih =>
    have hk := hp k List.mem_cons_self
    have he : k+j < 4*h := by omega
    have eq : (∑ i : Fin (4*h), g i.val * (if k+j=i.val then (1:ℤ) else 0)) = g (k+j) := by
      rw [Finset.sum_eq_single (⟨k+j, he⟩ : Fin (4*h))]
      · simp
      · intro i _ hi
        rw [if_neg (show k+j≠i.val from fun e => hi (Fin.ext e.symm)),mul_zero]
      · simp
    have hi := ih (fun i hi => hp i (List.mem_cons_of_mem k hi))
    simp only [col,S_cons,mul_add,Finset.sum_add_distrib,eq] at hi ⊢
    rw [hi]

lemma evT (hp : Bound h p) (hj : j ≤ 3) (i : ℕ) :
    ev t (col (4*h) p j) i = T p (i+j) := by
  unfold ev T
  rw [colEval hp hj (fun a => t (a+i))]
  simp only [Nat.add_assoc,Nat.add_comm j i]

lemma evAdd (f z : Fin n → ℤ) (i : ℕ) : ev t (f+z) i = ev t f i + ev t z i := by
  simp [ev, mul_add, Finset.sum_add_distrib]
lemma evMul (m : ℤ) (f : Fin n → ℤ) (i : ℕ) : ev t (m • f) i = m * ev t f i := by
  simp only [ev,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evX (hv : Bound h v) (hw : Bound h w) (d i : ℕ) :
    ev t (X (4*h) d v w) i =
      -D v (i+1)+2*((d:ℤ)*T w (i+2)+T w (i+1)) := by
  simp only [X,evAdd,evMul,evT hv (j:=1) (by decide),evT hv (j:=2) (by decide),
    evT hv (j:=3) (by decide),evT hw (j:=2) (by decide),evT hw (j:=1) (by decide),D,
    Nat.add_assoc,Nat.reduceAdd]
  ring

lemma evY (hv : Bound h v) (hw : Bound h w) (d i : ℕ) :
    ev t (Y (4*h) d v w) i =
      -D v i+2*(1+(d:ℤ))*D v (i+1)+2*((d:ℤ)*T w (i+1)+T w i) := by
  simp only [Y,evAdd,evMul,evT hv (j:=0) (by decide),evT hv (j:=1) (by decide),
    evT hv (j:=2) (by decide),evT hv (j:=3) (by decide),evT hw (j:=1) (by decide),
    evT hw (j:=0) (by decide),D,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]
  ring

lemma approxOfRows (f : Fin n → ℤ) (hj : j<n)
    (hr : ∀ i, i<n → (4:ℤ) ∣ ev t f i - (if i=j then 1 else 0)) :
    approx f 1 j := by
  intro z
  have hz : (∑ i : Fin n, (if i.val=j then (1:ℤ) else 0) * z i) = atN z j := by
    rw [atN,dif_pos hj,Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
    · simp
    · intro i _ hi
      rw [if_neg (show i.val ≠ j from fun e => hi (Fin.ext e)),zero_mul]
    · simp
  rw [DiatomicRep.formDot, DiatomicSecond.dot,one_mul,← hz, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (hr _ i.isLt) _

lemma parity (dv : ∀ i, 2 ≤ i → i ≤ n → (2:ℤ) ∣ D v i)
    (v2 : (2:ℤ) ∣ T v 2) (v3 : (2:ℤ) ∣ T v 3-1) (i : ℕ) (hi : i < n) :
    (2:ℤ) ∣ T v (i+2) - s i ∧ (2:ℤ) ∣ T v (i+3) - s (i+1) := by
  induction i with
  | zero =>
    have e : s 0 = 0 := by simp [s,sternDiatomic]
    have f : s 1 = 1 := by simp [s,sternDiatomic]
    norm_num only [Nat.zero_add,e,f,sub_zero]
    exact ⟨v2,v3⟩
  | succ i ih =>
    obtain ⟨hp,hq⟩ := ih (by omega)
    have r := dv (i+2) (by omega) (by omega)
    have t0 := DiatomicLift.two i
    simp only [D,Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd] at r ⊢
    exact ⟨hq,by omega⟩

lemma charOfRows (hv : Bound h v) (dv : ∀ i, 2 ≤ i → i ≤ 4*h → (2:ℤ) ∣ D v i)
    (v2 : (2:ℤ) ∣ T v 2) (v3 : (2:ℤ) ∣ T v 3-1) : char (C (4*h) v) := by
  intro z
  have e : (2:ℤ) ∣ ev s z 2 - DiatomicRay.K (C (4*h) v) z := by
    unfold DiatomicRay.K
    rw [DiatomicRep.formDot, DiatomicSecond.dot]
    change (2:ℤ) ∣ (∑ i, s (i.val+2)*z i) - ∑ i, ev t (C (4*h) v) i.val * z i
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    obtain ⟨hp,hq⟩:=parity dv v2 v3 _ i.isLt
    have r:=DiatomicLift.two i.val
    rw [← sub_mul,C,evAdd,evT hv (by decide),evT hv (by decide)]
    exact dvd_mul_of_dvd_left (by omega) _
  simpa only [sub_add_sub_cancel] using dvd_add (DiatomicRay.par z) e

lemma atC (n : ℕ) (v : List ℕ) : atN (C n v) 1=0 := by
  unfold atN
  split
  · simp only [C,Pi.add_apply,col]
    induction v with
    | nil => simp
    | cons i l ih =>
      simp only [S_cons,if_neg (show i+2≠1 by omega),if_neg (show i+3≠1 by omega),zero_add]
      exact ih
  · rfl

end DiatomicSlot.Corner

namespace DiatomicSlot.Corner
open DiatomicPair DiatomicLift
open DiatomicSecond (ev col)
open DiatomicRay (atN approx char)
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

variable {h d b : ℕ} {v w : List ℕ}

lemma evenD (hu : Core h 0 b d v) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 4*h) :
    (2:ℤ) ∣ D v i := by
  by_cases lt : i+2 < 4*h
  · have e:=hu.mid _ hi lt
    omega
  have r:=hu.dm
  have s0:=hu.dn
  have s1:=hu.dp
  rcases (show i=4*h-2 ∨ i=4*h-1 ∨ i=4*h by omega) with rfl|rfl|rfl <;> omega

lemma rowsX (hh : 2 ≤ h) (hd : d < 2) (hv : Bound h v) (hw : Bound h w)
    (hu : Core h 0 b d v) (ht : Wing h 0 b w) (i : ℕ) (hi : i < 4*h) :
    (4:ℤ) ∣ ev t (X (4*h) d v w) i - (if i=0 then 1 else 0) := by
  rw [evX hv hw]
  by_cases h0 : i=0
  · subst i
    have p:=hu.d1
    have q:=ht.mid 1 (by omega) (by omega)
    have r:=ht.mid 2 (by omega) (by omega)
    rw [if_pos rfl]
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] <;> omega
  rw [if_neg h0,sub_zero]
  by_cases hm : i+3 < 4*h
  · have p:=hu.mid (i+1) (by omega) (by omega)
    have q:=ht.mid (i+1) (by omega) (by omega)
    have r:=ht.mid (i+2) (by omega) (by omega)
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] <;> omega
  rcases (show i+1=4*h-2 ∨ i+1=4*h-1 ∨ i+1=4*h by omega) with e|e|e
  · rw [e,show i+2=4*h-1 by omega]
    have p:=hu.dm
    have q:=ht.mid (4*h-2) (by omega) (by omega)
    have r:=ht.tm
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] at p ⊢ <;> omega
  · rw [e,show i+2=4*h by omega]
    have p:=hu.dn
    have q:=ht.tm
    have r:=ht.tn
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] at p r ⊢ <;> omega
  · rw [e,show i+2=4*h+1 by omega]
    have p:=hu.dp
    have q:=ht.tn
    have r:=ht.tp
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,mul_zero,mul_one] at p q ⊢ <;> omega

lemma solve (hh : 2 ≤ h) (hd : d < 2) (hv : Bound h v) (hw : Bound h w)
    (hu : Core h 0 b d v) (ht : Wing h 0 b w)
    (v2 : (2:ℤ) ∣ T v 2) (v3 : (2:ℤ) ∣ T v 3-1) :
    approx (X (4*h) d v w) 1 0 ∧ approx (Y (4*h) d v w) 1 1 ∧
    char (C (4*h) v) ∧ atN (C (4*h) v) 1 = 0 := by
  have rx:=rowsX hh hd hv hw hu ht
  refine ⟨approxOfRows _ (by omega) rx,approxOfRows _ (by omega) ?_,
    charOfRows hv (evenD hu) v2 v3,atC _ _⟩
  intro i hi
  cases i with
  | zero =>
    rw [evY hv hw,if_neg (by decide)]
    have p:=hu.d0
    have q:=hu.d1
    have r:=ht.t0
    have r':=ht.mid 1 (by omega) (by omega)
    interval_cases d <;> norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] at p ⊢ <;> omega
  | succ i =>
    have gx:=rx i (by omega)
    have gd:=evenD hu (i+2) (by omega) (by omega)
    rw [evX hv hw] at gx
    rw [evY hv hw, show (if i.succ=1 then (1:ℤ) else 0)=(if i=0 then 1 else 0) by simp]
    have e : (4:ℤ) ∣ 2*(1+(d:ℤ))*D v (i+2) := by
      obtain ⟨k,hk⟩:=gd
      exact ⟨(1+(d:ℤ))*k,by rw [hk];ring⟩
    change (4:ℤ) ∣ -D v (i+1)+2*(1+(d:ℤ))*D v (i+2)+2*((d:ℤ)*T w (i+2)+T w (i+1))-
      (if i=0 then 1 else 0)
    omega

end DiatomicSlot.Corner

theorem stern_diatomic_internal_lift_columns {h d b : ℕ} {v w : List ℕ} (hh : 2 ≤ h) (hd : d < 2)
    (hv : DiatomicSlot.Bound h v) (hw : DiatomicSlot.Bound h w)
    (hu : DiatomicSlot.Core h 0 b d v) (ht : DiatomicSlot.Wing h 0 b w)
    (v2 : (2:ℤ) ∣ DiatomicPair.T v 2) (v3 : (2:ℤ) ∣ DiatomicPair.T v 3-1) :
    DiatomicRay.approx (DiatomicSlot.Corner.X (4*h) d v w) 1 0 ∧
    DiatomicRay.approx (DiatomicSlot.Corner.Y (4*h) d v w) 1 1 ∧
    DiatomicRay.char (DiatomicSlot.Corner.C (4*h) v) ∧
    DiatomicRay.atN (DiatomicSlot.Corner.C (4*h) v) 1 = 0 := by exact DiatomicSlot.Corner.solve hh hd hv hw hu ht v2 v3
