import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredFirstObstruction
import AFTD.Kb.NumberTheory.SternDiatomicConsecutiveScales
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicSecondShiftEven
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedNonzero
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneAdjacent
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_second_shift_density

Topic: elementary_number_theory   Node: fec2e0b1c267

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and checks bounded dyadic shifts. Extends the upper bound N/8 + O(√N) for the number of vanishing orders below N to shift two, where a second filtered determinant can contribute zeros.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). For natural numbers r and n satisfying n ≤ 4·4^r, define the i by i rational matrix with entry s(u+v+2) at indices 0 ≤ u,v < i, where s is the diatomic sequence. Sum the integer 1 if this determinant is zero and 0 otherwise over i from 0 through n−1. Eight times that integer sum is at most n + 2 + 684·2^r in the integers.
-/

namespace DiatomicCouple
open Matrix LUMoment DiatomicBlocks DiatomicPair DiatomicCount Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

lemma priorT {n : ℕ} (w : Fin (n+1) → ℚ) (hw : w ≠ 0)
    (hz : hankel t 1 (n+1) *ᵥ w = 0) (hl : w (Fin.last n) = 0) :
    (hankel t 0 (n+1)).det = 0 := by
  let u : Fin n → ℚ := fun i => w i.castSucc
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Fin.cons (0:ℚ) u,?_,?_⟩
  · intro he
    apply hw
    funext i
    refine Fin.lastCases hl (fun j => ?_) i
    simpa [u] using congrFun he j.succ
  · funext i
    have h := congrFun hz i
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_castSucc,hl,
      mul_zero,add_zero,hankel,Fin.val_castSucc] at h
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,mul_zero,zero_add,hankel,Fin.val_succ,Nat.add_zero,u]
    simpa only [Nat.add_assoc] using h

lemma consecutiveT (k : ℕ) : U k ≠ 0 ∨ U (k+1) ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv,hk₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.1
  obtain ⟨w,hw,hk₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.2
  have ha : (hankel s 0 (2*(k+1)+1)).det ≠ 0 :=
    stern_diatomic_unshifted_nonzero _ (by omega)
  apply (show (hankel t 0 (k+1)).det ≠ 0 from
    fun hz => ha ((odd_iff 0 (k+1)).mpr (.inr hz)))
  by_cases hl : w (Fin.last (k))=0
  · exact priorT w hw hk₂ hl
  let u : Fin (k+1) → ℚ := Fin.snoc v (0:ℚ)
  let A := hankel t 1 (k+1)
  have hu (i : Fin (k)) : (A *ᵥ u) i.castSucc = 0 := by
    simp only [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,Fin.snoc_last,
      Fin.snoc_castSucc,mul_zero,add_zero,hankel,Fin.val_castSucc]
    exact congrFun hk₁ i
  have hs : A.transpose = A := by
    ext i j
    simp only [Matrix.transpose_apply,A,hankel,Nat.add_comm j.val i.val]
  have hx := Matrix.dotProduct_transpose_mulVec A w u
  change A *ᵥ w = 0 at hk₂
  rw [hs,hk₂,dotProduct_zero,dotProduct,Fin.sum_univ_castSucc] at hx
  simp only [hu,mul_zero,Finset.sum_const_zero,zero_add] at hx
  apply priorT u _ _ (by simp [u])
  · intro e
    apply hv
    funext i
    simpa [u] using congrFun e i.castSucc
  · funext i
    exact Fin.lastCases ((mul_eq_zero.mp hx).resolve_left hl) hu i


lemma separated (k : ℕ) (hk : 1 ≤ k) :
    (J2 (8*k-1) ≠ 0 ∨ J2 (8*k+1) ≠ 0) ∧ (J2 (8*k+3) ≠ 0 ∨ J2 (8*k+5) ≠ 0) := by
  constructor
  · rcases DiatomicCount.consecutive k hk with h|h
    · left
      intro hz
      rw [show 8*k-1=2*(4*k-1)+1 by omega] at hz
      have ht : U (4*k-1)≠0 :=
        stern_diatomic_filtered_binary_windows 0 k 1 _ hk (by decide) (.inl (by simp;omega))
      have hh := ((odd_iff 1 (4*k-1)).mp hz).resolve_right ht
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*k)] at hh
      exact h hh
    · right
      intro hz
      rw [show 8*k+1=2*(4*k)+1 by omega] at hz
      have ht : U (4*k)≠0 :=
        stern_diatomic_filtered_binary_windows 0 k 1 _ hk (by decide) (.inr (by simp))
      exact h (((odd_iff 1 (4*k)).mp hz).resolve_right ht)
  · exact (consecutiveT (4*k+1)).imp (mt (windows k).1.mp) (mt (windows k).2.mp)

def flag (n : ℕ) : ℤ := if J2 n=0 then 1 else 0
def lost (n : ℕ) := flag (n-1)
def excess (n : ℕ) := 8*(∑ i ∈ range (2*n), lost i) - 2*(n:ℤ)

lemma pairBound (n m : ℕ) (h : J2 n ≠ 0 ∨ J2 m ≠ 0) :
    flag n + flag m ≤ 1 := by
  rcases h with e|e <;> unfold flag <;> simp only [if_neg e] <;> split <;> omega

lemma baseBand {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (p : Pair k u v) (hc : Valid u v) :
    excess (4*k+4) ≤ excess (4*k) + 4*(total u v 1).a := by
  have h₀ : 2*(flag (8*k-1)+flag (8*k+1)) ≤ 1-sign (read0 u v) := by
    by_cases he : sign (read0 u v) = -1
    · have := pairBound _ _ (separated k hk).1
      omega
    obtain ⟨a,b⟩:=top hk p he 1
    rw [show (4*k-1)*2^1+1=8*k-1 by omega] at a
    rw [show 4*k*2^1+1=8*k+1 by omega] at b
    have ha : flag (8*k-1)=0 := if_neg a
    have hb : flag (8*k+1)=0 := if_neg b
    have := bounded (read0 u v)
    omega
  have h₁ : 2*(flag (8*k+3)+flag (8*k+5)) ≤ 1+sign (read1 u v) := by
    by_cases he : J2 (8*k+3)=0 ∨ J2 (8*k+5)=0
    · have := pairBound _ _ (separated k hk).2
      rw [oddFail p hc he]
      omega
    have ha : flag (8*k+3)=0 := if_neg (not_or.mp he).1
    have hb : flag (8*k+5)=0 := if_neg (not_or.mp he).2
    have := bounded (read1 u v)
    omega
  have h₂ : excess (4*k+4) = excess (4*k) + 8*(flag (8*k-1)+flag (8*k+1)+
      flag (8*k+3)+flag (8*k+5))-8 := by
    unfold excess
    rw [show 2*(4*k+4)=2*(4*k)+8 by omega]
    simp only [sum_range_succ,lost]
    rw [show 2*(4*k)=8*k by omega]
    simp only [Nat.add_sub_cancel]
    have ev (m : ℕ) : flag (2*m)=0 := if_neg (stern_diatomic_second_shift_even m)
    have e0 : flag (8*k)=0 := by rw [show 8*k=2*(4*k) by omega,ev]
    have e2 : flag (8*k+2)=0 := by rw [show 8*k+2=2*(4*k+1) by omega,ev]
    have e4 : flag (8*k+4)=0 := by rw [show 8*k+4=2*(4*k+2) by omega,ev]
    have e6 : flag (8*k+6)=0 := by rw [show 8*k+6=2*(4*k+3) by omega,ev]
    push_cast
    omega
  simp only [total,DiatomicCount.step,DiatomicCount.start]
  omega

lemma upper (u v : List ℕ) (r : ℕ) : (total u v (2*r+1)).a ≤ 19*2^r := by
  have h := scaled u v (2*r+1)
  rw [pow_succ,show (2:ℤ)^(2*r) = (2^r)^2 by rw [← pow_mul,Nat.mul_comm 2 r]] at h
  have h' := control (total u v (2*r+1))
  by_contra! hn
  have he : 0 < (2:ℤ)^r := by positivity
  nlinarith [mul_pos (show 0 < (total u v (2*r+1)).a - 19*2^r by omega)
    (show 0 < 19*2^r+(total u v (2*r+1)).a by omega)]

lemma plus (m : ℕ) : excess (m+1) ≤ excess m+14 := by
  have h (i : ℕ) : lost i ≤ 1 := by unfold lost flag;split <;> omega
  unfold excess
  rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,Nat.cast_succ]
  have := h (2*m)
  have := h (2*m+1)
  omega

lemma band {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (h : Pair k u v)
    (hc : Valid u v) (n : ℕ) :
    excess (4*((k+1)*2^n)) ≤ excess (4*(k*2^n)) + 4*(total u v (n+1)).a := by
  induction n generalizing k u v with
  | zero =>
    rw [pow_zero,mul_one,mul_one,show 4*(k+1)=4*k+4 by omega]
    exact baseBand hk h hc
  | succ n ih =>
    have h₁ := ih (by omega : 1≤2*k) h.evenPair hc.left
    have h₂ := ih (by omega : 1≤2*k+1) h.oddPair hc.right
    rw [show (k+1)*2^(n+1)=(2*k+1+1)*2^n by ring,show k*2^(n+1)=2*k*2^n by ring,
      binary hc (n+1)]
    dsimp only [DiatomicCount.add]
    omega

lemma bandFull (k r : ℕ) (hk : 1 ≤ k) :
    excess ((k+1)*width r) ≤ excess (k*width r)+76*(2:ℤ)^r := by
  obtain ⟨u,v,hu,hc⟩ := existsValid k hk
  have hi := band hk hu hc (2*r)
  have ha := upper u v r
  have hw (k : ℕ) : 4*(k*2^(2*r))=k*width r := by
    rw [pow_mul,width,show (2:ℕ)^2=4 by rfl]
    ring
  rw [hw,hw] at hi
  omega

lemma bandUniform (k r : ℕ) :
    excess ((k+1)*width r) ≤ excess (k*width r)+228*(2:ℤ)^r := by
  by_cases hk : k=0
  · subst k
    simp only [zero_add,one_mul,zero_mul]
    induction r with
    | zero =>
      rw [width0,pow_zero]
      have a := plus 0
      have b := plus 1
      have c := plus 2
      have d := plus 3
      norm_num at a b c d
      omega
    | succ r ih =>
      have a := bandFull 1 r (by decide)
      have b := bandFull 2 r (by decide)
      have c := bandFull 3 r (by decide)
      norm_num at a b c
      rw [widthS,pow_succ]
      omega
  · have := bandFull k r (by omega)
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    omega

lemma bandPartial (r k n : ℕ) (hl : k*width r ≤ n) (hu : n ≤ (k+1)*width r) :
    excess n ≤ excess (k*width r)+684*(2:ℤ)^r := by
  induction r generalizing k with
  | zero =>
    rw [width0] at hl hu ⊢
    have h₀ := plus (k*4)
    have h₁ := plus (k*4+1)
    have h₂ := plus (k*4+2)
    have h₃ := plus (k*4+3)
    rw [show k*4+1+1=k*4+2 by omega] at h₁
    rw [show k*4+2+1=k*4+3 by omega] at h₂
    rw [show k*4+3+1=k*4+4 by omega] at h₃
    rw [pow_zero]
    rcases (show n=k*4 ∨ n=k*4+1 ∨ n=k*4+2 ∨ n=k*4+3 ∨ n=k*4+4 by omega)
      with h|h|h|h|h <;> rw [h] <;> omega
  | succ r ih =>
    have lo : k*width (r+1) = (4*k)*width r := by rw [widthS]; ring
    have hi : (k+1)*width (r+1) = (4*k+3+1)*width r := by rw [widthS]; ring
    rw [lo] at hl ⊢
    rw [hi] at hu
    rw [pow_succ]
    have a := bandUniform (4*k) r
    have b := bandUniform (4*k+1) r
    have c := bandUniform (4*k+2) r
    rw [show 4*k+1+1=4*k+2 by omega] at b
    rw [show 4*k+2+1=4*k+3 by omega] at c
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    by_cases h₁ : n ≤ (4*k+1)*width r
    · have := ih (4*k) hl h₁
      omega
    by_cases h₂ : n ≤ (4*k+2)*width r
    · have := ih (4*k+1) (by omega) h₂
      omega
    by_cases h₃ : n ≤ (4*k+3)*width r
    · have := ih (4*k+2) (by omega) h₃
      omega
    have := ih (4*k+3) (by omega) hu
    omega


end
end DiatomicCouple

theorem stern_diatomic_second_shift_density (r n : ℕ) (hn : n ≤ 4*4^r) :
    8 * (∑ i ∈ Finset.range n, if
        (Matrix.of (fun u v : Fin i => (sternDiatomic (u.val+v.val+2) : ℚ))).det = 0 then (1:ℤ) else 0) ≤
      (n:ℤ) + 2 + 684 * 2^r := by
  open DiatomicCouple Finset in
    let m := n/2+1
    have hm : m ≤ 4*4^r := by
      have : 0<(4:ℕ)^r := by positivity
      unfold m
      omega
    have h := bandPartial r 0 m (by simp) (by simpa [DiatomicCount.width] using hm)
    rw [zero_mul,excess,excess,mul_zero,range_zero,sum_empty,Nat.cast_zero] at h
    have e : (∑ i ∈ range n, flag i) ≤ ∑ i ∈ range (2*m),lost i := by
      have he : (∑ i ∈ range (n+1),lost i) = (∑ i ∈ range n, flag i) := by
        rw [sum_range_succ']
        have h₀ : lost 0=0 := if_neg (stern_diatomic_second_shift_even 0)
        rw [h₀,add_zero]
        simp only [lost,Nat.add_sub_cancel]
      rw [← he]
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by unfold m;omega))
      intro i _ _
      unfold lost flag
      split <;> omega
    change 8*(∑ i ∈ range n,flag i) ≤ _
    unfold m at *
    omega
