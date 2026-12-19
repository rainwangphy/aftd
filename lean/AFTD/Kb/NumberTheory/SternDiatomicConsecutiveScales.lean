import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredFirstObstruction
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedNonzero
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicGridReduction
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneAdjacent
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_consecutive_scales

Topic: elementary_number_theory   Node: 456318561660

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and checks bounded dyadic shifts. For every positive k one of the pairs of orders ((2k−1)h+1,2kh+1) and ((4k−1)h+1,4kh+1) stays nonzero at every even dyadic shift h, with the same choice across shifts.

For every positive k at least one of the following holds. For every power of two h divisible by two the diatomic Hankel determinants at shift h and both orders h(2k−1)+1 and 2kh+1 are nonzero. Or for every power of two h they are nonzero at shift h and both orders h(4k−1)+1 and 4kh+1.
-/

namespace DiatomicCouple
open Matrix LUMoment DiatomicPair DiatomicOrigin DiatomicCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
variable {k n : ℕ} {u v : List ℕ}

def value (u v : List ℕ) := M (u++v) (u++v) 1 + M (u++v) (u++v) 2 + M (u++v) (u++v) 3
abbrev U (n : ℕ) : ℚ := (hankel DiatomicBlocks.t 1 n).det
abbrev J2 (n : ℕ) : ℚ := (hankel DiatomicBlocks.s 2 n).det

lemma compare (hc : Valid u v) : (8:ℤ) ∣ value u v - read1 u v := by
  have exp (i : ℕ) : M (u++v) (u++v) i = M u u i + 2*M u v i + M v v i := by
    have hs : M v u i=M u v i := DiatomicPair.symmetric _ v u
    unfold DiatomicOrigin.M L at hs ⊢
    simp only [S_app,S_add]
    linear_combination hs
  apply DiatomicCount.check (dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_right hc.h2 (3:ℤ)) (dvd_mul_of_dvd_right hc.h4 (-1:ℤ)))
    (dvd_mul_of_dvd_right hc.h6 (3:ℤ))) (dvd_mul_of_dvd_right hc.h12 (-1:ℤ)))
    (-M u u 6 - M u u 8 - M u v 2 - M u v 3 - M u v 4 - M v v 6 + 2*M v v 8 - 2)
  simp only [value,exp,read1,rel2,rel4,rel6,rel12]
  ring

lemma top (hk : 1≤k) (p : Pair k u v) (h : sign (read0 u v) ≠ -1) :
    ∀ b, passes b k := by
  apply certify hk p.1
  rw [readout u v]
  unfold sign at h
  split at h <;> omega

lemma middle (k : ℕ) : H (4*k+2) ≠ 0 ∧ H (4*k+3) ≠ 0 := by
  refine ⟨?_, stern_diatomic_hankel_binary_windows 0 (k+1) 1 _ (by omega) (by decide)
    (.inl (by simp;omega))⟩
  by_cases hk : k=0
  · subst k
    obtain ⟨_,e1,e2,e3,_⟩:=DiatomicBlocks.small
    change (hankel DiatomicBlocks.s 1 2).det ≠ 0
    norm_num [Matrix.det_fin_two,hankel,DiatomicBlocks.s,e1,e2,e3]
  exact stern_diatomic_hankel_binary_windows 0 k 1 _ (by omega) (by decide) (.inr (by simp))

lemma windows (k : ℕ) :
    (J2 (8*k+3)=0 ↔ U (4*k+1)=0) ∧ (J2 (8*k+5)=0 ↔ U (4*k+2)=0) := by
  obtain ⟨x,y⟩ := middle k
  have a := DiatomicBlocks.odd_iff 1 (4*k+1)
  have b := DiatomicBlocks.odd_iff 1 (4*k+2)
  rw [show 2*(4*k+1)+1=8*k+3 by omega,or_iff_right x] at a
  rw [show 2*(4*k+2)+1=8*k+5 by omega,or_iff_right y] at b
  exact ⟨a,b⟩

lemma zeroStart : J2 3 ≠ 0 ∧ J2 5 ≠ 0 := by
  have good (n : ℕ) (hn : n=4*0+1 ∨ n=4*0+2) : U n ≠ 0 := by
    intro hz
    have h := stern_diatomic_filtered_first_obstruction 0 n hn hz _ _ DiatomicPair.start
    obtain ⟨_,e1,e2,e3,_⟩ := DiatomicBlocks.small
    norm_num [DiatomicOrigin.M,L,DiatomicLift.s,e1,e2,e3] at h
  exact ⟨mt (windows 0).1.mp (good 1 (.inl rfl)),mt (windows 0).2.mp (good 2 (.inr rfl))⟩

lemma oddFail (p : Pair k u v) (hc : Valid u v) (hz : J2 (8*k+3)=0 ∨ J2 (8*k+5)=0) :
    sign (read1 u v)=1 := by
  have hd : (8:ℤ) ∣ value u v := by
    rcases hz with h|h
    · exact stern_diatomic_filtered_first_obstruction k _ (.inl rfl) ((windows k).1.mp h) _ _ p
    · exact stern_diatomic_filtered_first_obstruction k _ (.inr rfl) ((windows k).2.mp h) _ _ p
  have := compare hc
  unfold sign
  split_ifs <;> omega

lemma scale (k : ℕ) (hk : 1≤k) :
    ((J2 (4*k-1) ≠ 0 ∧ J2 (4*k+1) ≠ 0) ∨ ∀ b, passes b k) := by
  by_cases h : k=1
  · subst k;exact .inl zeroStart
  obtain ⟨j, hj, rfl|rfl⟩ : ∃ j, 1≤j ∧ (k=2*j ∨ k=2*j+1) := ⟨k/2,by omega,by omega⟩
  · obtain ⟨u,v,p,hc⟩:=existsValid j hj
    by_cases h₀ : sign (read0 u v) = -1
    · exact .inr (top (by omega) p.evenPair (by rw [leftSign0 hc,h₀];decide))
    have e:=top hj p h₀ 1
    unfold passes at e
    rw [show (4*j-1)*2^1+1=4*(2*j)-1 by omega,show 4*j*2^1+1=4*(2*j)+1 by omega] at e
    exact .inl e
  · obtain ⟨u,v,p,hc⟩:=existsValid j hj
    by_cases hz : J2 (8*j+3)=0 ∨ J2 (8*j+5)=0
    · exact .inr (top (by omega) p.oddPair (by rw [rightSign0 hc,oddFail p hc hz];decide))
    rw [show 4*(2*j+1)-1=8*j+3 by omega,show 4*(2*j+1)+1=8*j+5 by omega]
    exact .inl (not_or.mp hz)
end
end DiatomicCouple

theorem stern_diatomic_consecutive_scales (k : ℕ) (hk : 1≤k) :
    (∀ a : ℕ,
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) (2^(a+1)*(2*k-1)+1)).det ≠ 0 ∧
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) (2^(a+1)*(2*k)+1)).det ≠ 0) ∨
    (∀ a : ℕ,
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (2^a*(4*k-1)+1)).det ≠ 0 ∧
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (2^a*(4*k)+1)).det ≠ 0) := by
  rcases DiatomicCouple.scale k hk with h|h
  · left
    intro a
    rw [ne_eq, ne_eq,stern_diatomic_dyadic_grid_reduction,stern_diatomic_dyadic_grid_reduction,
      show 2*(2*k-1)+1=4*k-1 by omega,show 2*(2*k)+1=4*k+1 by omega]
    exact h
  right
  intro a
  rw [Nat.mul_comm (2^a) (4*k-1),Nat.mul_comm (2^a) (4*k)]
  exact h a
