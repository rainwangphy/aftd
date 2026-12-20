import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredDigitValue
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_redoubling_limits

Topic: elementary_number_theory   Node: ac83d978b87c

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1. Refutation of two possible strengthenings of the filtered congruence in experiment 69483.

Let t(i) be the integer cast of the natural number obtained by dividing the sum of the diatomic values at indices i, i+1 and i+2 by two with natural number division. Let f(k) be the integer determinant of the square matrix of order 8k+6 whose entry at zero-based row i and column j is t(i+j+4). Then 128 does not divide f(1) minus three times f(0), and 32 does not divide f(4).
-/

namespace DiatomicScope
open Matrix DiatomicRep DiatomicValue
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 3400

def seq : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if n ≤ 1 then n else
      if n%2=0 then seq k (n/2) else seq k (n/2)+seq k (n/2+1)

lemma seq_eq (n k : ℕ) (h : n≤2^k) : seq k n=sternDiatomic n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    interval_cases n <;> simp [seq,sternDiatomic]
  | succ k ih =>
    rw [pow_succ] at h
    match n with
    | 0 => simp [seq,sternDiatomic]
    | 1 => simp [seq,sternDiatomic]
    | n+2 =>
      rw [seq,if_neg (by omega),sternDiatomic]
      split_ifs <;> rw [ih _ (by omega)]
      rw [ih _ (by omega)]

def quick (n : ℕ) : ℤ := if n < 40 then
    ((seq 6 n+seq 6 (n+1)+seq 6 (n+2))/2 : ℕ) else b n
lemma quick_eq (n : ℕ) : quick n=b n := by
  unfold quick
  split
  · rw [seq_eq _ _ (by omega),seq_eq _ _ (by omega),seq_eq _ _ (by omega)]
    rfl
  rfl

def dot (x : List ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => dot x i n + quick (i+n+2) * (x[n]?).getD 0
lemma eval (x : List ℤ) (i n : ℕ) :
    dot x i n = ∑ j : Fin n, b (i+j.val+2)*(x[j.val]?).getD 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,Fin.sum_univ_castSucc,ih,quick_eq];rfl

def ok (n : ℕ) (x : List ℤ) (c : ℤ) :=
  (x[n]?).getD 0=1 ∧ ∀ i : Fin (n+1), (8:ℤ) ∣ dot x i.val (n+1) - if i.val=n then c else 0
instance (n : ℕ) (x : List ℤ) (c : ℤ) : Decidable (ok n x c) := by unfold ok; infer_instance

lemma cert {n : ℕ} {x : List ℤ} {c : ℤ} (h : ok n x c) :
    (8:ℤ) ∣ (K (n+1)).det-(K n).det*c := by
  let e : Z (n+1) := fun i => if i=Fin.last n then c else 0
  let z : Z (n+1) := fun i => (x[i.val]?).getD 0
  have g (i : Fin (n+1)) : (8:ℤ) ∣ (K (n+1) *ᵥ z - e) i := by
    have u := h.2 i
    rw [eval] at u
    simpa only [Pi.sub_apply,mulVec,dotProduct,K,LUMoment.hankel,z,e,Fin.ext_iff,Fin.val_last] using u
  choose v hv using g
  have w : K (n+1) *ᵥ z - e=(8:ℤ) • v := funext hv
  have t:=congrArg (fun a => (K (n+1)).adjugate *ᵥ a) w
  rw [mulVec_sub,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at t
  have u:=congrFun t (Fin.last n)
  have a : z (Fin.last n)=1:=h.1
  have d : ((K (n+1)).adjugate *ᵥ e) (Fin.last n)=(K n).det*c := by
    have ee : ((K (n+1)).adjugate *ᵥ e) (Fin.last n)=
        (K (n+1)).adjugate (Fin.last n) (Fin.last n)*c := by simp [mulVec,dotProduct,e]
    rw [ee,adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,←two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    rfl
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,a,d,mul_one] at u
  exact ⟨_,u⟩
lemma square {a d : ℤ} (e : (8:ℤ) ∣ a-d*4) (h : ¬(2:ℤ) ∣ d) :
    (64:ℤ) ∣ a^2-16 := by
  have hh : a=8*(a/8)+4 := by omega
  refine ⟨(a/8)^2+a/8,?_⟩
  conv_lhs => lhs;lhs;rw [hh]
  ring
lemma short : (64:ℤ) ∣ (K 3).det^2-16 ∧ (64:ℤ) ∣ (K 7).det^2-16 ∧
    (64:ℤ) ∣ (K 19).det^2 := by
  have a : ok 2 [7,5,1] 4 := by decide +kernel
  have c : ok 6 [0,0,5,6,7,4,1] 4 := by decide +kernel
  have d : ok 18 [3,7,1,4,7,7,2,5,7,4,0,0,7,3,3,2,5,3,1] 0 := by decide +kernel
  refine ⟨square (cert a) (regular 0),square (cert c) (regular 1),?_⟩
  have h : (8:ℤ) ∣ (K 19).det := by simpa only [mul_zero,sub_zero] using cert d
  exact pow_dvd_pow_of_dvd h 2
end
end DiatomicScope

theorem stern_diatomic_redoubling_limits :
    let t := fun i : ℕ => (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ℤ)
    let f := fun k : ℕ => (Matrix.of (fun i j : Fin (8*k+6) => t (i.val+j.val+4))).det
    (¬(128:ℤ) ∣ f 1 - 3 * f 0) ∧ (¬(32:ℤ) ∣ f 4) := by
  let F := fun k : ℕ => (LUMoment.hankel DiatomicRep.b 4 (8*k+6)).det
  change (¬(128:ℤ) ∣ F 1 - 3 * F 0) ∧ (¬(32:ℤ) ∣ F 4)
  have a : (64:ℤ) ∣ F 0+(DiatomicValue.K 3).det^2-(32*(0+0+0+0)-16) :=
    stern_diatomic_filtered_digit_value 0 0 0 rfl
  have b : (64:ℤ) ∣ F 1+(DiatomicValue.K 7).det^2-(32*(0+0+0+1)-16) :=
    stern_diatomic_filtered_digit_value 1 1 0 rfl
  have d : (64:ℤ) ∣ F 4+(DiatomicValue.K 19).det^2-(32*(2+1+0+4)-16) :=
    stern_diatomic_filtered_digit_value 4 0 2 rfl
  obtain ⟨u,v,w⟩ := DiatomicScope.short
  have r : ∀ x y z l m n : ℤ, (64:ℤ) ∣ x+l-(32*(0+0+0+0)-16) → (64:ℤ) ∣ y+m-(32*(0+0+0+1)-16) →
      (64:ℤ) ∣ z+n-(32*(2+1+0+4)-16) → (64:ℤ) ∣ l-16 → (64:ℤ) ∣ m-16 → (64:ℤ) ∣ n →
      (¬(128:ℤ) ∣ y - 3 * x) ∧ (¬(32:ℤ) ∣ z) := by intros;omega
  exact r _ _ _ _ _ _ a b d u v w
