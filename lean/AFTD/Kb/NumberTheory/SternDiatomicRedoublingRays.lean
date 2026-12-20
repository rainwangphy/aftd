import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_redoubling_rays

Topic: elementary_number_theory   Node: 5a513a6f8814

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

Let F(n) be the order-n integer Hankel determinant at shift four of the floor of half the sum of three consecutive values of the diatomic sequence. For natural numbers a,k,j with k+1=2^a(2j+2), F(8k+6) equals 3^a times F(16j+14) modulo 128. If j is zero or F(16j+14) is nonzero modulo 128, then for every natural r the rational Hankel determinant of the diatomic sequence at shift 2^(r+3) and order 2^(r+2)(4k+3)+1 is nonzero.
-/

namespace DiatomicRay
open DiatomicRep Matrix LUMoment
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200
set_option linter.unusedSimpArgs false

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

def total (x : List ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total x i n + quick (i+n)*(x[n]?).getD 0

lemma total_eq (x : List ℤ) (i n : ℕ) :
    total x i n = ∑ j : Fin n, b (i+j.val)*(x[j.val]?).getD 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Fin.sum_univ_castSucc,ih,quick_eq];rfl

def good (x : List ℤ) (l : ℕ) :=
  ∀ i : Fin 16, total x i.val 16=if i.val=l then 29 else 0
instance (x : List ℤ) (i : ℕ) : Decidable (good x i) := by unfold good;infer_instance

lemma col16 (x : List ℤ) (j : Fin 16) (h : good x j.val) (i : Fin 16) :
    (full 16).adjugate i j * 29 = (full 16).det*(x[i.val]?).getD 0 := by
  let z : Z 16:=fun k=>(x[k.val]?).getD 0
  have t : full 16 *ᵥ z=Pi.single j 29 := by
    funext k
    have g:=h k
    rw [total_eq] at g
    simpa only [full,hankel,z,mulVec,dotProduct,Nat.add_zero,Pi.single_apply,Fin.ext_iff] using g
  have eq:=congrArg (fun y=>((full 16).adjugate *ᵥ y) i) t
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single] at eq
  exact eq.symm

lemma arithmetic {D a b c d F : ℤ} (ho : ¬ 2 ∣ D)
    (h1 : a*29=D*(-956)) (h2 : b*29=D*(-8)) (h3 : c*29=D*(-8))
    (h4 : d*29=D*64) (h5 : a*d-c*b=D*F) :
    (128:ℤ) ∣ F-64 := by
  have ne : D≠0:=fun h=>ho (h ▸ dvd_zero _)
  have u : 29^2*F=(-61248)*D := by
    apply mul_left_cancel₀ ne
    linear_combination -29^2*h5+29*d*h1-956*D*h4-29*b*h3+8*D*h2
  norm_num only [Int.reducePow] at u
  omega

lemma nzd {D : ℤ} (h : ¬2 ∣ D) : D≠0 := fun e=>h (e ▸ dvd_zero _)

lemma seed : (128:ℤ) ∣ gap 14-64 := by
  let x:List ℤ:=[-956,-8,2144,-1148,-728,16,-348,645,1036,-776,-910,527,126,736,-190,-329]
  let y:List ℤ:=[-8,64,-100,20,24,-12,29,2,-52,2,59,-40,36,-30,-17,22]
  have hx : good x 0:=by unfold x;decide +kernel
  have hy : good y 1:=by unfold y;decide +kernel
  let D:=(full 16).det
  let C:=(full 16).adjugate
  have a : C 0 0*29=D*(-956):=col16 x 0 hx 0
  have b : C 1 0*29=D*(-8):=col16 x 0 hx 1
  have c : C 0 1*29=D*(-8):=col16 y 1 hy 0
  have d : C 1 1*29=D*64:=col16 y 1 hy 1
  have ho : ¬ 2 ∣ D:=oddD (n:=16) (by decide)
  have ne : D≠0:=nzd ho
  have t:=adjugate_two_corner_principal_minor 14 (full 16) ne
  have e : (full 16).submatrix (fun a : Fin 14=>a.succ.succ) (fun a : Fin 14=>a.succ.succ) =
      hankel DiatomicRep.b 4 14 := by
    ext k l
    simp only [submatrix_apply,full,hankel,Fin.val_succ]
    rw [show k.val+1+1+(l.val+1+1)+0=k.val+l.val+4 by omega]
  rw [e] at t
  change C 0 0*C 1 1-C 0 1*C 1 0=D*gap 14 at t
  exact arithmetic (D:=D) (F:=gap 14) (a:=C 0 0) (b:=C 1 0) (c:=C 0 1) (d:=C 1 1) ho a b c d t

lemma ray (a k j : ℕ) (e : k+1=2^a*(2*j+2)) :
    (128:ℤ) ∣ gap (8*k+6)-3^a*gap (16*j+14) := by
  induction a generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at e
    rw [pow_zero,one_mul,show 8*k+6=16*j+14 by omega,sub_self]
    exact dvd_zero _
  | succ a ih =>
    rw [pow_succ',mul_assoc] at e
    have h : 2 ∣ 2^a*(2*j+2) := dvd_mul_of_dvd_right (by omega) _
    let l:=k/4
    have q:=ih (2*l+1) (by unfold l;omega)
    have t : (128:ℤ) ∣ gap (32*l+30)-3*gap (16*l+14):=stern_diatomic_filtered_redoubling l
    rw [show 8*(2*l+1)+6=16*l+14 by omega] at q
    rw [show 8*k+6=32*l+30 by unfold l;omega,pow_succ',mul_assoc]
    omega

lemma ordinary (k : ℕ) (h : ¬(128:ℤ) ∣ gap (8*k+6)) (r : ℕ) :
    (Matrix.of (fun i l : Fin (2^(r+2)*(4*k+3)+1) =>
      (sternDiatomic (i.val+l.val+2^(r+3)) : ℚ))).det ≠ 0 := by
  have t:=DiatomicHalf.transfer 4 (8*k+6) (show gap (8*k+6)≠0 from fun e=>h (e ▸ dvd_zero _))
  intro hz
  have d:=(stern_diatomic_half_grid_equivalence r (4*k+3)).mp hz
  rw [show 4*(4*k+3)+1=2*(8*k+6)+1 by omega,show 8=2*4 by rfl] at d
  rcases (DiatomicBlocks.odd_iff 4 (8*k+6)).mp d with g|g
  · obtain ⟨i,hi,_⟩:=(stern_diatomic_fourth_shift_vanishing_iff _).mp g
    omega
  exact t g
end
end DiatomicRay

theorem stern_diatomic_redoubling_rays (a k j : ℕ) (e : k+1=2^a*(2*j+2)) :
    let t := fun i : ℕ => (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ℤ)
    let F := fun n : ℕ => (Matrix.of (fun i l : Fin n => t (i.val+l.val+4))).det
    (128:ℤ) ∣ F (8*k+6)-3^a*F (16*j+14) ∧
    (j=0 ∨ ¬(128:ℤ) ∣ F (16*j+14) →
      ∀ r : ℕ, (Matrix.of (fun i l : Fin (2^(r+2)*(4*k+3)+1) =>
       (sternDiatomic (i.val+l.val+2^(r+3)) : ℚ))).det ≠ 0) := by
  have t:=DiatomicRay.ray a k j e
  refine ⟨t,fun h=>DiatomicRay.ordinary k ?_⟩
  intro d
  have p : IsCoprime (2:ℤ) (3^a):= (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by norm_num⟩).pow_right
  have g : (128:ℤ) ∣ DiatomicRay.gap (16*j+14) :=
    (show IsCoprime (128:ℤ) (3^a) from p.pow_left (m:=7)).dvd_of_dvd_mul_left
      (by omega)
  rcases h with h|h
  · subst j
    change (128:ℤ) ∣ DiatomicRay.gap 14 at g
    have c : ∀ z : ℤ, (128:ℤ) ∣ z-64 → ¬(128:ℤ) ∣ z := by intros;omega
    exact c _ DiatomicRay.seed g
  exact h g
