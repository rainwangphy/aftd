import AFTD.Prelude
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.Physics.CradleResonantPhaseTrichotomy
import AFTD.Kb.Physics.CradleResonantCarrierSelection
import AFTD.Kb.Physics.CradleResonanceCutoffBudget

/-!
# cradle_three_gap_resonant_scales

Topic: classical_mechanics   Node: ebb6364914d6

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

Given L, S>0 with 32·2ᴸ≤S² and real τ, there are dyadic cutoffs k with total 2⁻ᵏ cost at most 10⁷ and 1024k≤min(l,L−l). On positive cutoffs put M=2⁴ᵏ, J=2^(l/2), X=J/S, Q=10⁶M⁶⁴. Then M≥1024, MX≤1/2 and J≥1. For 0<|m|≤M take the upper parity lift K of mA, A=1+(√2−1)/8. Put r=|2τ−(K−mA)|J, C=|K|X² and c=CJ. Then CQ²≤1. Either both r,c are at most 1/Q, or one is at least Q and at least Q times the other.
-/

namespace CradleTightTurn
open Finset Real CradleSmallTurn
noncomputable section
set_option maxHeartbeats 3000000

lemma sep (m : ℤ) (hm : m ≠ 0) :
    1/(160*|(m:ℝ)|) ≤ h m ∧ h m ≤ 2-1/(160*|(m:ℝ)|) := by
  have pm : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have e := CradleCut.separation pm hm (by linarith)
  have u := e (8*k m-7*m)
  have v := e (8*k m-7*m-16)
  have a := phase m
  rw [show (m:ℝ)*Real.sqrt 2-((8*k m-7*m:ℤ):ℝ) = -(8*h m) by
    unfold h A;push_cast;ring,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 8*h m)] at u
  rw [show (m:ℝ)*Real.sqrt 2-((8*k m-7*m-16:ℤ):ℝ) = 8*(2-h m) by
    unfold h A;push_cast;ring,abs_of_nonneg (by linarith : 0 ≤ 8*(2-h m))] at v
  rw [show 1/(160*|(m:ℝ)|)=1/(20*|(m:ℝ)|)/8 by ring]
  constructor <;> linarith

lemma signs (m : ℤ) (hm : m ≠ 0) : (k m:ℝ) ≤ -1 ∨ 3 ≤ (k m:ℝ) := by
  rcases lt_or_gt_of_ne hm with neg|pos
  · left
    have u : ⌈(m:ℝ)*(A-1)/2⌉ ≤ 0 := Int.ceil_le.mpr (by
      simp only [Int.cast_zero]
      have e : (m:ℝ) < 0 := by exact_mod_cast neg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg e.le (show 0 ≤ A-1 by linarith [ap.1])])
    exact_mod_cast (show k m ≤ -1 by unfold k; omega)
  right
  have u : 0 < ⌈(m:ℝ)*(A-1)/2⌉ := by
    have a : 0 < (m:ℝ) := by exact_mod_cast pos
    have z : 0 < A-1 := by linarith [ap.1]
    exact Int.ceil_pos.mpr (by positivity)
  exact_mod_cast (show 3 ≤ k m by unfold k;omega)

lemma close (τ M : ℝ) (pm : 1024 ≤ M) {i j : ℤ}
    (hi : |(i:ℝ)| ≤ M) (hj : |(j:ℝ)| ≤ M)
    (ei : |2*τ-h i| ≤ 1/M^4) (ej : |2*τ-h j| ≤ 1/M^4) : i=j := by
  by_contra ne
  have p : 0 < M := by linarith
  have e := CradleCut.separation (M:=M) (by linarith) (sub_ne_zero.mpr ne)
    (by rw [Int.cast_sub];linarith [abs_sub (i:ℝ) (j:ℝ)]) (8*(k i-k j)-7*(i-j))
  rw [show ((i-j:ℤ):ℝ)*Real.sqrt 2-((8*(k i-k j)-7*(i-j):ℤ):ℝ)=8*(h j-h i) by
    unfold h A;push_cast;ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)] at e
  have bound : 16*(1/M^4) ≤ 1/(20*M) := by
    field_simp
    nlinarith [show 1024^3 ≤ M^3 by gcongr]
  rw [abs_sub_comm (h j)] at e
  linarith only [e,bound,abs_sub_le (h i) (2*τ) (h j),abs_sub_comm (h i) (2*τ),ei,ej]

lemma reduce {R C Q T : ℝ} (pr : 0 ≤ R) (pc : 0 ≤ C) (q : 0 < Q) (l : 8*Q ≤ T)
    (tri : (T*(8*R) ≤ 1 ∧ T*(8*C) ≤ 1) ∨
      (T ≤ 8*R ∧ T*(8*C) ≤ 8*R) ∨ (T ≤ 8*C ∧ T*(8*R) ≤ 8*C)) :
    (Q*R ≤ 1 ∧ Q*C ≤ 1) ∨ (Q ≤ R ∧ Q*C ≤ R) ∨ (Q ≤ C ∧ Q*R ≤ C) := by
  have a := mul_le_mul_of_nonneg_right l pr
  have b := mul_le_mul_of_nonneg_right l pc
  rcases tri with z|z|z
  · left;constructor <;> linarith
  · right;left;constructor <;> linarith
  · right;right;constructor <;> linarith

end
end CradleTightTurn
open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 4500

theorem cradle_three_gap_resonant_scales (L : ℕ) (S τ : ℝ) (ps : 0 < S)
    (top : 32*2^L ≤ S^2) :
    ∃ k : ℕ → ℕ, (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 10^7 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2 = 2^l → 0 < k l →
        let M := (2:ℝ)^(4*k l)
        let Q := 10^6*M^64
        let X := J/S
        1024 ≤ M ∧ M*X ≤ 1/2 ∧ 1 ≤ J ∧
        ∀ m : ℤ, m ≠ 0 → |m| ≤ (2:ℤ)^(4*k l) →
          let r := |2*τ-CradleSmallTurn.h m| *J
          let C := |(CradleSmallTurn.k m:ℝ)| *X^2
          let c := C*J
          C*Q^2 ≤ 1 ∧
          ((Q*r ≤ 1 ∧ Q*c ≤ 1) ∨ (Q ≤ r ∧ Q*c ≤ r) ∨ (Q ≤ c ∧ Q*r ≤ c)) := by
  let z := CradleSmallTurn.k
  let a := CradleSmallTurn.A
  obtain ⟨f,hf,h⟩ := cradle_resonant_phase_trichotomy L (16*τ)
    (fun m => 8*z m-7*m) (fun m => 8*(z m:ℝ)/S^2)
  let k := fun l => if 4 ≤ f l then f l-1 else 0
  have le (l) : k l ≤ f l := by unfold k;split <;> omega
  have lower (l) : f l ≤ 3+k l := by unfold k;split <;> omega
  refine ⟨k,?_,?_⟩
  · have e (l : ℕ) : 1/(2:ℝ)^k l ≤ 8*(1/2^f l) := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (lower l)
      rw [pow_add] at this;linarith
    apply (sum_le_sum (s:=range (L+1)) (fun l _ => e l)).trans
    rw [←mul_sum];linarith only [hf]
  intro l hl
  obtain ⟨ll,lu,hj⟩ := h l hl
  refine ⟨by have := le l;omega,by have := le l;omega,?_⟩
  intro J pj ej pk M Q X
  let N := (2:ℝ)^(4*f l)
  let T := N^64
  have fk : f l=1+k l ∧ 3 ≤ k l := by
    unfold k at pk ⊢
    split at pk <;> rename_i h0 <;> simp [h0] <;> omega
  have pm : 1024 ≤ M := by
    unfold M
    exact le_trans (show (1024:ℝ) ≤ 2^12 by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  have pn : N=16*M := by
    unfold N M;rw [fk.1,mul_add,pow_add];norm_num
  have mn : M ≤ N := by linarith
  have pn1 : 16 ≤ N := by linarith
  have qt : 8*Q ≤ T := by
    unfold Q T; rw [pn,mul_pow]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)*10^6 ≤ 16^64) (by positivity)
  have pq : 0 < Q := by unfold Q;positivity
  have ts : (28+4)*J^2*N^256 ≤ S^2 := by
    unfold N
    rw [ej,←pow_mul,mul_assoc,←pow_add]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show l+4*f l*256 ≤ L by omega)) (by norm_num : (0:ℝ) ≤ 28+4)).trans (by norm_num;exact top)
  have sx := (CradleSelection.limits (K:=0) pn1 pj ps (by norm_num : (10:ℝ)≤28) (by
    rw [abs_zero];positivity) ts).1
  have im : 1 ≤ J := by nlinarith [one_le_pow₀ (n:=l) (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨pm,(mul_le_mul_of_nonneg_right mn (show 0 ≤ X by unfold X;positivity)).trans sx,im,?_⟩
  intro m hm sm r C c
  have mm : |(m:ℝ)| ≤ M := by unfold M;exact_mod_cast sm
  have st : |m| ≤ (2:ℤ)^(4*f l) := by
    exact_mod_cast (show |(m:ℝ)| ≤ (2:ℝ)^(4*f l) from mm.trans mn)
  have z1 : |8*(z m:ℝ)| ≤ N*(28+4) := by
    have h1 : |(z m:ℝ)| ≤ |(m:ℝ)*a| + |CradleSmallTurn.h m| := by
      rw [show (z m:ℝ)=(m:ℝ)*a+CradleSmallTurn.h m by unfold z a CradleSmallTurn.h;ring]
      exact abs_add_le _ _
    rcases CradleSmallTurn.phase m with ⟨lo,hi⟩
    rw [abs_mul,abs_of_pos CradleSmallTurn.pa,abs_of_nonneg lo] at h1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith only [h1,hi,pn1,mul_le_mul (mm.trans mn) CradleSmallTurn.ap.2 CradleSmallTurn.pa.le (by linarith)]
  have small := (CradleSelection.limits pn1 pj ps (by norm_num : (10:ℝ)≤28) z1 ts).2
  have sc : 8*C*T^2 ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),mul_assoc (8:ℝ)] at small
    exact small
  have pc : 0 ≤ C := by unfold C;positivity
  have qs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 8*Q) qt 2) pc
  refine ⟨by linarith only [sc,qs,mul_nonneg pc (sq_nonneg Q)],?_⟩
  have t0 : (2:ℝ)^(256*f l)=T := by
    unfold T N;rw [←pow_mul,show 256*f l=4*f l*64 by omega]
  have tiny : |8*(z m:ℝ)/S^2| *J^2*(2^(256*f l))^2 ≤ 1 := by
    rw [t0,abs_div,abs_of_nonneg (sq_nonneg S)]
    unfold T
    rwa [div_pow,←mul_div_assoc,←div_mul_eq_mul_div] at small
  have tri := (hj J pj ej).2 (by omega) m hm st tiny
  dsimp only at tri
  have dr : 16*τ+(m:ℝ)*Real.sqrt 2-((8*z m-7*m:ℤ):ℝ)=8*(2*τ-CradleSmallTurn.h m) := by
    unfold z CradleSmallTurn.h CradleSmallTurn.A;push_cast;ring
  rw [t0,dr,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),
    mul_assoc (8:ℝ) _ J,
    show |8*(z m:ℝ)/S^2| *J^3=8*c by
      unfold c C X z;rw [abs_div,abs_of_nonneg (sq_nonneg S),abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<8)];ring] at tri
  exact CradleTightTurn.reduce (by unfold r;positivity) (by unfold c;positivity) pq qt tri
