import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_barrier_alternative

Topic: social_choice   Node: b43cd1dc7e96

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

For any rational matrix with finite nonempty row and column types, no nonempty finite list of rows has a nonnegative sum in every column if and only if there are natural multiplicities on the columns giving a strictly negative weighted sum in every row.
-/

namespace EJRBarrier
abbrev Ballot (m : ℕ) := Finset (Fin m)
open Finset
variable {I : Type} [Fintype I]

lemma clearWeights (p : I → ℚ) (nn : ∀ i, 0 ≤ p i) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : I → ℕ, ∀ i, (w i : ℚ) = (D:ℚ) * p i := by
  classical
  let D := ∏ i, (p i).den
  have pos : 0 < D := prod_pos fun i _ => (p i).den_pos
  have dvd (i : I) : (p i).den ∣ D := dvd_prod_of_mem _ (mem_univ _)
  choose a ha using dvd
  refine ⟨D,pos,fun i => a i * (p i).num.toNat,?_⟩
  intro i
  have num : 0 ≤ (p i).num := Rat.num_nonneg.mpr (nn i)
  have cast : ((p i).num.toNat : ℚ) = (p i).num := by exact_mod_cast Int.toNat_of_nonneg num
  rw [Nat.cast_mul,cast,ha,Nat.cast_mul]
  have e : ((p i).den : ℚ) * p i = (p i).num := by
    rw [mul_comm,eq_comm,← div_eq_iff (by exact_mod_cast (p i).den_ne_zero), Rat.num_div_den]
  rw [mul_comm ((p i).den : ℚ), mul_assoc, e]

lemma sample (p : I → ℚ) (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Fin n → I, ∀ f : I → ℚ,
      (∑ v, f (A v)) = (n:ℚ) * ∑ i, p i * f i := by
  classical
  obtain ⟨D,pos,w,hw⟩ := clearWeights p nn
  have hwD : (∑ i, w i) = D := by
    suffices h : ((∑ i, w i : ℕ):ℚ) = D by exact_mod_cast h
    simp only [Nat.cast_sum,hw,← mul_sum,tot,mul_one]
  have card : Fintype.card (Σ i : I, Fin (w i)) = D := by
    rw [Fintype.card_sigma]
    simpa using hwD
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨D,pos,fun v => (e v).1,fun f => ?_⟩
  calc
    _ = ∑ v : (Σ i : I, Fin (w i)), f v.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
                            nsmul_eq_mul,hw,mul_assoc,mul_sum]
end EJRBarrier

open Finset

theorem ejr_barrier_alternative {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (M : I → J → ℚ) :
    (¬ ∃ n : ℕ, 0 < n ∧ ∃ A : Fin n → I, ∀ j, 0 ≤ ∑ v, M (A v) j) ↔
      ∃ w : J → ℕ, ∀ i, (∑ j, (w j:ℚ) * M i j) < 0 := by
  classical
  constructor
  · intro h
    obtain ⟨x,y,v,hx,sx,hy,_,lower,upper⟩ := Minimax.minimax M
    have neg : v < 0 := by
      by_contra! pos
      obtain ⟨n,hn,A,eq⟩ := EJRBarrier.sample x hx sx
      refine h ⟨n,hn,A,fun j => ?_⟩
      rw [eq (fun i => M i j)]
      exact mul_nonneg (by positivity) (pos.trans (lower j))
    obtain ⟨D,hd,w,hw⟩ := EJRBarrier.clearWeights y hy
    refine ⟨w,fun i => ?_⟩
    simp only [hw,mul_assoc,← mul_sum]
    apply mul_neg_of_pos_of_neg (by exact_mod_cast hd)
    simpa only [mul_comm] using (upper i).trans_lt neg
  · rintro ⟨w,hw⟩ ⟨n,hn,A,hA⟩
    let : NeZero n := ⟨hn.ne'⟩
    have neg : (∑ v, ∑ j, (w j:ℚ)*M (A v) j) < 0 := by
      simpa using sum_lt_sum_of_nonempty univ_nonempty (fun v _ => hw (A v))
    rw [sum_comm] at neg
    apply neg.not_ge
    apply sum_nonneg
    intro j _
    rw [← mul_sum]
    exact mul_nonneg (by positivity) (hA j)
