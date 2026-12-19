import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_unshifted_nonzero

Topic: elementary_number_theory   Node: d6bc59c33c21

Provenance: formalization of a published result. Source: arXiv:2612.26228, Theorem 1.1, nonvanishing assertion only. The proof uses the parity factorization and a lift for the normalized three-term filter.

For every natural number n at least two, the rational determinant of the n by n matrix with entries s(i+j) for indices from 0 through n−1 is nonzero, where s is the diatomic sequence.
-/

namespace DiatomicWhole
open Matrix LUMoment DiatomicLift DiatomicPair DiatomicSecond
set_option maxHeartbeats 1400000
set_option maxRecDepth 2200

lemma oddFilter (m : ℕ) (hm : m%4=0 ∨ m%4=2) :
    (hankel DiatomicBlocks.t 0 (m+1)).det ≠ 0 := by
  have e : hankel DiatomicBlocks.t 0 (m+1) =
      (2:ℚ) • (Int.castRingHom ℚ).mapMatrix (hankel t 0 (m+1)) := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s,t]
    exact_mod_cast DiatomicBinary.twice (i.val+j.val)
  intro hz
  have h : (hankel t 0 (m+1)).det = 0 := by
    rw [e,Matrix.det_smul,← RingHom.map_det] at hz
    have h' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by decide : (2:ℚ) ≠ 0))
    change ((hankel t 0 (m+1)).det : ℚ) = 0 at h'
    exact_mod_cast h'
  obtain ⟨f,hp,hf⟩ := DiatomicLift.primitive_kernel h
  have he (i : ℕ) (hi : i < m+1) : ev t f i=0 := by
    have hx := congrFun hf ⟨i,hi⟩
    simpa only [Matrix.mulVec,dotProduct,hankel,Pi.zero_apply,ev,Nat.add_zero,
      Nat.add_comm i] using hx
  have hr : rows m f := fun i hi => by rw [he _ (by omega)];exact dvd_zero _
  let k := m/4
  obtain ⟨u,v,p,_,_⟩ := stern_diatomic_filtered_two_lifts k
  have hn : 4*k < m+1 := by unfold k;omega
  have hreg : regular 1 m ∨ regular 2 m := by
    rcases hm with h|h
    · exact .inl (regular0 _ _ (by decide) (.inr h))
    · exact .inr (regular0 _ _ (by decide) (.inl (by omega)))
  obtain ⟨z,rfl⟩ := DiatomicSecond.unique hreg f _ hr (Vrows p hn (by unfold k;omega)) hp (primV p hn)
  have hx := he 0 (by omega)
  rw [evadd,ev,Vev p hn (fun j => t (j+0)),S_app] at hx
  have hbal := p.2.2.2
  unfold T at hbal
  omega

lemma evenBase (m : ℕ) (hm : 1 ≤ m) : (hankel DiatomicBlocks.s 0 (2*m)).det ≠ 0 := by
  by_cases he : m=1
  · subst m
    obtain ⟨h0,h1,h2,_⟩:=DiatomicBlocks.small
    change (hankel DiatomicBlocks.s 0 2).det ≠ 0
    norm_num [Matrix.det_fin_two,hankel,DiatomicBlocks.s,h0,h1,h2]
  apply stern_diatomic_hankel_binary_windows 0 (m/2) 0 (2*m) (by omega) (by decide)
  simp
  omega

end DiatomicWhole

theorem stern_diatomic_unshifted_nonzero (n : ℕ) (hn : 2 ≤ n) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 0 n).det ≠ 0 := by
  open DiatomicWhole DiatomicBlocks LUMoment in
    rcases (show n=2*(n/2) ∨ n=4*(n/4)+1 ∨ n=2*(2*(n/4)+1)+1 by omega) with h|h|h
    · conv_lhs => rw [h]
      exact evenBase _ (by omega)
    · conv_lhs => rw [h]
      exact stern_diatomic_unshifted_lift _ (by omega)
    · let k:=n/4
      have ht := oddFilter (2*k) (by omega)
      have hs : (hankel s 0 (2*k+1+1)).det ≠ 0 := by
        rw [show 2*k+1+1=2*(k+1) by omega]
        exact evenBase _ (by omega)
      intro hz
      rw [h] at hz
      exact ((odd_iff 0 (2*k+1)).mp hz).elim hs ht
