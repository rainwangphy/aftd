import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainWindowBarrier
import AFTD.Kb.Tcs.BalancedChainPathWidth
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BalancedChainWindowAverage
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BalancedChainEditedWindow

/-!
# balanced_chain_not_quadratic

Topic: combinatorics   Node: c861260b9a4a

Provenance: original. Related work: OP-4444, the size gap in §7 of Polynomial-size families of balanced chains, arXiv:2612.39219. The paper gives a quadratic lower bound by summing over layers and a polynomial upper bound. This addresses the quadratic endpoint with no prescribed sides. The infimum of feasible exponents remains undetermined.

There is no positive integer C such that for every d≥1 one family of at most C(2d)² subsets of a 2d-element set contains, for each d-element subset Y, an increasing chain with one set of every size and with twice its intersection size with Y differing from its size by at most one at every rank. The family is chosen before Y and the chain may depend on Y.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

def middle (d : ℕ) (G : Family n) : Family n :=
  G.filter fun A => A.card % 2 = 0 ∧ d ≤ 4*(A.card/2) ∧ 4*(A.card/2) ≤ 3*d

lemma middle_central (d : ℕ) (G : Family n) : central d (middle d G) :=
  fun _ h => (mem_filter.mp h).2

lemma middle_pop (d : ℕ) (G : Family n) (Z : Face n) :
    pop (middle d G) Z 0 ⊆ G.filter (fun A =>
      A.card % 2 = 0 ∧ 2*d ≤ 4*A.card ∧ 2*d ≤ 4*(2*d-A.card) ∧ 2*(A ∩ Z).card = A.card) := by
  intro A h
  obtain ⟨ha,hz⟩ := mem_filter.mp h
  obtain ⟨ga,ev,lo,hi⟩ := mem_filter.mp ha
  unfold ht time at hz
  refine mem_filter.mpr ⟨ga,ev,?_,?_,?_⟩ <;> omega

lemma middle_width (d : ℕ) (G : Family n) (p : Fin n → ℝ) (hp : Proper p) :
    wt p (slice n d) (fun Z => (pop (middle d G) Z 0).card) ≤
      ∑ Z ∈ slice n d, ((G.filter (fun A =>
        A.card % 2 = 0 ∧ 2*d ≤ 4*A.card ∧ 2*d ≤ 4*(2*d-A.card) ∧
          2*(A ∩ Z).card = A.card)).card : ℝ) * mass p Z := by
  unfold wt
  refine sum_le_sum fun Z _ => ?_
  rw [mul_comm (mass p Z)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (middle_pop d G Z)))
    (nonneg p hp Z)

def pairIndex (n : ℕ) (t : ℤ) : Fin (n+1) :=
  ⟨min (2*t.toNat) n,Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma pairIndex_mono (n : ℕ) : Monotone (pairIndex n) := by
  intro s t h
  change min (2*s.toNat) n ≤ min (2*t.toNat) n
  omega

lemma path_of_chain (d N : ℕ) (nd : 4*N ≤ d+3) (dn : d ≤ 4*N) (G : Family n) (Z : Face n) (size : 6*N ≤ n + 6)
    (A : Fin (n+1) → Face n) (mono : Monotone A) (keep : ∀ i, A i ∈ G)
    (bal : ∀ i, (A i).card = i.val ∧ i.val ≤ 2*(A i ∩ Z).card+1 ∧
      2*(A i ∩ Z).card ≤ i.val+1) :
    path (middle d G) Z N (3*(N : ℤ)-3) (fun t => A (pairIndex n t)) := by
  refine ⟨mono.comp (pairIndex_mono n),?_⟩
  intro t ht
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  let i := pairIndex n t
  have val : (i.val : ℤ) = 2*t := by
    dsimp [i,pairIndex]
    omega
  obtain ⟨c,l,u⟩ := bal i
  change A i ∈ middle d G ∧ ((A i).card : ℤ) = 2*t ∧ ((A i ∩ Z).card : ℤ) = t
  refine ⟨mem_filter.mpr ⟨keep i,?_,?_,?_⟩,?_,?_⟩ <;> omega

end BCWindow

open BCWindow Finset in
set_option maxHeartbeats 2100000 in
theorem balanced_chain_window_extract (C : ℕ) (cp : 0 < C) :
    ∃ D B N₀ : ℕ, 0 < D ∧ 0 < B ∧ ∀ d ≥ N₀, ∀ N : ℕ, 4*N ≤ d+3 → d ≤ 4*N →
      ∀ F : Family (2*d), F.card ≤ C*(2*d)^2 →
      (∀ Z : Face (2*d), Z.card = d →
        ∃ A : Fin (2*d+1) → Face (2*d), Monotone A ∧
          ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
            i.val ≤ 2 * (A i ∩ Z).card + 1 ∧ 2 * (A i ∩ Z).card ≤ i.val + 1) →
      ∃ (p : Fin (2*d) → ℝ) (G Γ : Family (2*d))
        (X : Face (2*d) → ℤ → Face (2*d)),
        let Ω := BCWindow.slice (2*d) d
        Proper p ∧ central d G ∧ G ⊆ F ∧ G.card ≤ C*(2*d)^2 ∧
        1 ≤ (D:ℝ)*(2*d:ℕ)*total p Ω ∧ Γ ⊆ Ω ∧ 4*total p Γ ≥ total p Ω ∧
        wt p Ω (fun Z => (pop G Z 0).card) ≤ (B:ℝ)*(2*d:ℕ)*total p Ω ∧
        ∀ Z ∈ Γ, BCWindow.path G Z N (3*(N : ℤ)-3) (X Z) := by
  classical
  obtain ⟨D,B,M,dp,bp,sparse⟩ := balanced_chain_sparse_product C cp
  refine ⟨D,B,M+1,dp,bp,?_⟩
  intro d hn N nd dn F size cover
  obtain ⟨G,Γ,p,sub,hp,keep,lb,good,small⟩ :=
    sparse d (by omega) (by omega) F size
  let n := 2*d
  have line (Z : Face n) : ∃ Y : ℤ → Face n,
      Z ∈ Γ → BCWindow.path (middle d G) Z N (3*(N : ℤ)-3) Y := by
    by_cases hz : Z ∈ Γ
    · obtain ⟨count,store⟩ := keep Z hz
      obtain ⟨A,mono,steps⟩ := cover Z count
      exact ⟨_,fun _ => path_of_chain d N nd dn G Z (by omega) A mono (store A mono steps)
        (fun i => (steps i).2)⟩
    exact ⟨fun _ => ∅,fun h => (hz h).elim⟩
  choose X hX using line
  have sf : middle d G ⊆ F := (filter_subset _ _).trans sub
  refine ⟨p,middle d G,Γ,X,hp,middle_central _ _,sf,(card_le_card sf).trans size,
    lb,?_,good,(middle_width d G p hp).trans small,hX⟩
  intro Z hz
  exact mem_filter.mpr ⟨mem_univ _,(keep Z hz).1⟩

open BCWindow in
lemma balanced_chain_eventually_exceeds (C : ℕ) (cp : 0 < C) :
    ∃ N₀ : ℕ, ∀ d ≥ N₀,
      ∀ F : Family (2*d), F.card ≤ C*(2*d)^2 →
      ¬ (∀ Y : Face (2*d), Y.card = d →
        ∃ A : Fin (2*d+1) → Face (2*d), Monotone A ∧
          ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
            i.val ≤ 2 * (A i ∩ Y).card + 1 ∧ 2 * (A i ∩ Y).card ≤ i.val + 1) := by
  obtain ⟨D,B,N₁,_,_,extract⟩ := balanced_chain_window_extract C cp
  obtain ⟨N₂,barrier⟩ := balanced_chain_window_barrier C D B
  refine ⟨max N₁ N₂,?_⟩
  intro d hd F bound every
  let N := (d+3)/4
  have nd : 4*N ≤ d+3 := by omega
  have dN : d ≤ 4*N := by omega
  obtain ⟨p,G,Γ,X,hp,cent,_,size,lower,sub,good,cost,paths⟩ :=
    extract d (by omega) N nd dN F bound every
  exact barrier d (by omega) N nd dN p G Γ X hp cent size lower sub good cost paths

theorem balanced_chain_not_quadratic :
    ¬ (∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ F : Finset (Finset (Fin (2*d))), F.card ≤ C * (2*d)^2 ∧
        ∀ Y : Finset (Fin (2*d)), Y.card = d →
          ∃ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A ∧
            ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2 * (A i ∩ Y).card + 1 ∧
              2 * (A i ∩ Y).card ≤ i.val + 1) := by
  rintro ⟨C,cp,all⟩
  obtain ⟨M,exceeds⟩ := balanced_chain_eventually_exceeds C cp
  obtain ⟨F,size,cover⟩ := all (M+1) (by omega)
  exact exceeds (M+1) (by omega) F size cover
