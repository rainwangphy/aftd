import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation

/-!
# stern_diatomic_dyadic_exceptional_zero

Topic: elementary_number_theory   Node: 8419c695bac1

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjecture 5.2 (OP-3911). Sufficiency direction of the proposed vanishing criterion, via the four-term relation.

For every nonnegative integer a, with h = 2^a, the rational Hankel matrix of size 3h+1 with entries s(i+j+h) for zero-based indices i and j has determinant zero. Here s is the diatomic sequence with s(0)=0, s(1)=1, s(2m)=s(m), and s(2m+1)=s(m)+s(m+1).
-/

theorem stern_diatomic_dyadic_exceptional_zero (a : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3 * 2^a+1)).det = 0 := by
  let h : ℕ := 2^a
  have hp : 0 < h := pow_pos (by decide) _
  let z : Fin (3*h+1) := ⟨0,by omega⟩
  let o : Fin (3*h+1) := ⟨h,by omega⟩
  let t : Fin (3*h+1) := ⟨2*h,by omega⟩
  let u : Fin (3*h+1) := ⟨3*h,by omega⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Pi.single u 1 + Pi.single t 1 - Pi.single o 1 - Pi.single z 2,?_,?_⟩
  · intro hz
    have ht : u ≠ t := by simp [u,t]; omega
    have ho : u ≠ o := by simp [u,o]; omega
    have hn : u ≠ z := by simp [u,z]; omega
    simpa [Pi.single_apply,ht,ho,hn] using congrFun hz u
  · funext i
    have he : (sternDiatomic (i.val+4*h) : ℚ) + sternDiatomic (i.val+3*h) =
        2 * sternDiatomic (i.val+h) + sternDiatomic (i.val+2*h) := by
      exact_mod_cast stern_diatomic_dyadic_relation a i.val (by omega)
    change dotProduct (fun j : Fin (3*h+1) => (sternDiatomic (i.val+j.val+h) : ℚ))
      (Pi.single u 1 + Pi.single t 1 - Pi.single o 1 - Pi.single z 2) = 0
    simp only [dotProduct_sub,dotProduct_add,dotProduct_single,u,t,o,z]
    rw [show i.val+3*h+h=i.val+4*h by omega,show i.val+2*h+h=i.val+3*h by omega,
      show i.val+h+h=i.val+2*h by omega, Nat.add_zero i.val]
    linarith
