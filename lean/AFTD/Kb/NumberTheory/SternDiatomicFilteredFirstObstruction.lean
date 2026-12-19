import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_filtered_first_obstruction

Topic: elementary_number_theory   Node: f75ca1e4c200

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

At shift one, if the three-term filtered Hankel determinant vanishes at order 4k+1 or 4k+2 then for every pair u,v satisfying the binary pair conditions at k the sum of M(w,w,r) over r=1,2,3 is divisible by eight, where w is the concatenation of u and v and M sums the shifted diatomic moments over the two lists with multiplicity.
-/

namespace DiatomicCouple
open Matrix LUMoment DiatomicPair DiatomicSecond DiatomicLift
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
variable {k n : ℕ} {u v : List ℕ}

lemma findV (hn : n=4*k+1 ∨ n=4*k+2) (p : Pair k u v)
    (f : Fin n → ℤ) (hf : rows n f) (hp : primitive f) :
    ∃ z : Fin n → ℤ, f=V n u v+2 • z := by
  rcases hn with hn|hn
  · subst n
    exact DiatomicSecond.unique (.inl (regular0 _ _ (by decide) (.inr (by omega))))
      f _ (fun i hi => hf i (by omega)) (Vrows p (by omega) (by omega)) hp (primV p (by omega))
  let pad (x : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.lastCases 0 x
  have pp (x : Fin n → ℤ) (hx : primitive x) : primitive (pad x) := by
    obtain ⟨j,hj⟩:=hx
    exact ⟨j.castSucc,by simpa [pad] using hj⟩
  have rr (x : Fin n → ℤ) (hx : rows n x) : rows n (pad x) := by
    intro i hi
    simpa [pad,ev,Fin.sum_univ_castSucc] using hx i hi
  have pg := primV p (show 4*k<n by omega)
  have hg : rows n (V n u v):=Vrows p (by omega) (by omega)
  obtain ⟨z,hz⟩:=DiatomicSecond.unique (.inr (regular0 _ n (by decide) (.inl (by omega))))
    _ _ (rr f hf) (rr _ hg) (pp f hp) (pp _ pg)
  refine ⟨fun j => z j.castSucc,?_⟩
  funext j
  simpa [pad,two_smul] using congrFun hz j.castSucc

def c (j : ℕ) := t (j+1)

lemma evalC (p : Pair k u v) (hn : 4*k<n) :
    2 * dot c (V n u v) (V n u v) = DiatomicOrigin.M (u++v) (u++v) 1 +
      DiatomicOrigin.M (u++v) (u++v) 2 + DiatomicOrigin.M (u++v) (u++v) 3 := by
  have he (i : ℕ) : ev c (V n u v) i = S (u++v) (fun j => c (i+j)) := by
    unfold ev
    rw [Vev p hn (fun j => c (j+i))]
    simp only [Nat.add_comm i]
  rw [dot,Vev p hn (ev c (V n u v)),funext he,← S_mul]
  have ee (i : ℕ) : 2 * S (u++v) (fun j => c (i+j)) =
      S (u++v) (fun j => s (i+j+1)) + S (u++v) (fun j => s (i+j+2)) +
      S (u++v) (fun j => s (i+j+3)) := by
    rw [← S_mul]
    simp only [c,← DiatomicLift.two,S_add]
  simp only [ee,S_add,DiatomicOrigin.M,L]

lemma obstruction (hn : n=4*k+1 ∨ n=4*k+2) (hz : (hankel DiatomicBlocks.t 1 n).det = 0)
    (p : Pair k u v) :
    (8:ℤ) ∣ DiatomicOrigin.M (u++v) (u++v) 1 + DiatomicOrigin.M (u++v) (u++v) 2 +
      DiatomicOrigin.M (u++v) (u++v) 3 := by
  have e : hankel DiatomicBlocks.t 1 n =
      (2:ℚ) • (Int.castRingHom ℚ).mapMatrix (hankel t 1 n) := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s,t]
    exact_mod_cast DiatomicBinary.twice (i.val+j.val+1)
  have h : (hankel t 1 n).det = 0 := by
    rw [e,Matrix.det_smul,← RingHom.map_det] at hz
    have h' := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by decide : (2:ℚ) ≠ 0))
    change ((hankel t 1 n).det : ℚ) = 0 at h'
    exact_mod_cast h'
  obtain ⟨f,hp,hf⟩ := DiatomicLift.primitive_kernel h
  have he (i : ℕ) (hi : i<n) : ev t f (i+1)=0 := by
    have hx := congrFun hf ⟨i,hi⟩
    simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,hankel,ev,
      show ∀ j : ℕ,i+j+1=j+(i+1) by intros; omega] using hx
  have hd : dot c f f=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hh : ev c f i.val=0 := by
      simpa only [ev,c,← Nat.add_assoc] using he i.val i.isLt
    rw [hh,zero_mul]
  have hr : rows n f := by intro i hi;rw [he i hi];exact dvd_zero _
  obtain ⟨z,hz⟩ := findV hn p f hr hp
  rw [hz,expand] at hd
  rw [← evalC p (show 4*k<n by omega)]
  omega

end DiatomicCouple

theorem stern_diatomic_filtered_first_obstruction (k n : ℕ) (hn : n=4*k+1 ∨ n=4*k+2)
    (hz : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) 1 n).det = 0) (u v : List ℕ) (hp : DiatomicPair.Pair k u v) :
    (8:ℤ) ∣ DiatomicOrigin.M (u++v) (u++v) 1 + DiatomicOrigin.M (u++v) (u++v) 2 +
      DiatomicOrigin.M (u++v) (u++v) 3 := DiatomicCouple.obstruction hn hz hp
