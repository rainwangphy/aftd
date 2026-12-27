import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicQuadruplingRaySeparation
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# stern_diatomic_sparse_quadrupling_rays

Topic: elementary_number_theory   Node: 83e7fda9d510

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Distribution of the normalized gap determinant and its consequences for the dyadic half-grid.

Put T₀=0 and Tₛ₊₁=2^Tₛ. For all natural m,a,s,N with N≤Tₛ, there are at most 32+s distinct natural j below N for which some natural d gives a zero of the rational diatomic Hankel determinant at shift 2^(d+3) and order one plus 2^(d+2) times (2^(a+2)(m+1)·4^j−1).
-/

set_option maxHeartbeats 1600000

namespace DiatomicSparseTail

def cutoff (x : ℕ) : ℕ := (x+4)*(x+8)

lemma reach (x : ℕ) : cutoff (2^x) ≤ 2^(2*x+5+1) := by
  have p : 1 ≤ 2^x := Nat.one_le_two_pow
  calc
    cutoff (2^x) = (2^x+4)*(2^x+8) := rfl
    _ ≤ (5*2^x)*(9*2^x) := Nat.mul_le_mul (by omega) (by omega)
    _ = 45*(2^x*2^x) := by ring
    _ ≤ 64*(2^x*2^x) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(2*x+5+1) := by
      rw [show 2*x+5+1=x+x+6 by omega, pow_add, pow_add]
      ring

lemma count (P : ℕ → Prop)
    (single : ∀ x : ℕ, ∃ e : ℕ, ∀ j : ℕ, cutoff x ≤ j → j < cutoff (2^x) → P j → j = e)
    (s N : ℕ) (hN : N ≤ (fun x : ℕ => 2^x)^[s] 0) :
    {j : ℕ | j < N ∧ P j}.ncard ≤ 32+s := by
  let Z (b : ℕ) : Set ℕ := {j | j < b ∧ P j}
  have fin (b : ℕ) : (Z b).Finite :=
    (Set.finite_Iio b).subset (fun _ h => h.1)
  have bound (k : ℕ) : (Z (cutoff ((fun x : ℕ => 2^x)^[k] 0))).ncard ≤ 32+k := by
    induction k with
    | zero =>
      change (Z 32).ncard ≤ 32
      have sub : Z 32 ⊆ (↑(Finset.range 32) : Set ℕ) :=
        fun _ h => Finset.mem_range.mpr h.1
      simpa using Set.ncard_le_ncard sub (Finset.finite_toSet _)
    | succ k ih =>
      let x := (fun n : ℕ => 2^n)^[k] 0
      rw [Function.iterate_succ_apply']
      change (Z (cutoff (2^x))).ncard ≤ 32+(k+1)
      obtain ⟨e,he⟩ := single x
      have sub : Z (cutoff (2^x)) ⊆ insert e (Z (cutoff x)) := by
        intro j hj
        rcases lt_or_ge j (cutoff x) with lt|ge
        · exact Set.mem_insert_of_mem _ ⟨lt,hj.2⟩
        exact Set.mem_insert_iff.mpr (.inl (he j ge hj.1 hj.2))
      exact (Set.ncard_le_ncard sub ((fin _).insert e)).trans
        ((Set.ncard_insert_le e _).trans (Nat.succ_le_succ ih))
  let x := (fun n : ℕ => 2^n)^[s] 0
  have hx : x ≤ cutoff x := by unfold cutoff; nlinarith
  have sub : Z N ⊆ Z (cutoff x) := fun _ h => ⟨lt_of_lt_of_le h.1 (hN.trans hx),h.2⟩
  exact (Set.ncard_le_ncard sub (fin _)).trans (bound s)

end DiatomicSparseTail

open DiatomicSparseTail

theorem stern_diatomic_sparse_quadrupling_rays (m a s N : ℕ)
    (hN : N ≤ (fun x : ℕ => 2^x)^[s] 0)
    :
    {j : ℕ | j < N ∧ ∃ d : ℕ,
      (LUMoment.hankel (fun i => (sternDiatomic i:ℚ)) (2^(d+3))
        (2^(d+2)*(2^(a+2)*(m+1)*4^j-1)+1)).det = 0}.ncard ≤ 32+s := by
  have H := stern_diatomic_quadrupling_ray_separation m
  refine DiatomicSparseTail.count _ ?_ s N hN
  intro x
  have hp : 2*x+5+10 ≤ 2^(x+3+1) := by
    have e := x.lt_two_pow_self
    rw [show x+3+1=x+4 by omega, pow_add, show (2:ℕ)^4=16 by decide]
    omega
  have ha : (2*x+5+11)*(x+3+1) ≤ a+2*cutoff x := by
    unfold cutoff
    nlinarith
  obtain ⟨e,_,survive⟩ := H (2*x+5) (x+3) (a+2*cutoff x) hp ha
  refine ⟨cutoff x+e,?_⟩
  rintro j hj hj' ⟨d,hz⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hk : k < 2^(2*x+5+1) := by
    have := reach x
    omega
  have modEq : k%2^(2*x+5+1) = e := by
    by_contra ne
    apply survive k d ne
    have eq : 2^(a+2*cutoff x+2)*(m+1)*4^k = 2^(a+2)*(m+1)*4^(cutoff x+k) := by
      rw [show a+2*cutoff x+2=a+2+2*cutoff x by omega,
        pow_add (2:ℕ) (a+2) (2*cutoff x), pow_mul (2:ℕ) 2 (cutoff x),
        show (2:ℕ)^2=4 by decide, pow_add (4:ℕ) (cutoff x) k]
      ring
    rw [eq]
    exact hz
  rw [Nat.mod_eq_of_lt hk] at modEq
  rw [modEq]
