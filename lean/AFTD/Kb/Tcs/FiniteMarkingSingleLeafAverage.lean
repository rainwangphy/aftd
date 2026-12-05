import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.C

/-!
# finite_marking_single_leaf_average

Topic: combinatorics   Node: 154d846caabe

Provenance: helper lemma. Proposed bounded-core reduction for the arbitrary deficits in arXiv:2612.00371v1, Conjecture 8.2, generalizing the leaf formula in the proof of Theorem 7.11.

Mark each color of a set K independently with probability 1−exp(−1/s). For a payoff between zero and one on subsets of K, every singleton paying at least as much as the empty set, the marked expected payoff exceeds the payoff for one uniform draw from an s-element set containing K by at most (|K|/s)²/2.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace TransversalLeaf
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def atom (u : ℝ) (K Q : Finset V) := (1-u)^Q.card * u^(K.card-Q.card)

theorem atom_sum (u : ℝ) (K : Finset V) : ∑ Q ∈ K.powerset, atom u K Q=1 := by
  have h := Finset.prod_add (s:=K) (fun _ : V => 1-u) (fun _ => u)
  have he (Q : Finset V) (hQ : Q ∈ K.powerset) :
      (∏ _ ∈ Q, (1-u))*(∏ _ ∈ K\Q, u)=atom u K Q := by
    simp [atom,card_sdiff_of_subset (mem_powerset.mp hQ)]
  rw [sum_congr rfl he] at h
  simpa using h.symm

theorem two_mark_tail {u : ℝ} (h0 : 0≤ u) (h1 : u≤ 1) (d : ℕ) :
    1-u^d-(d:ℝ)*(1-u)*u^(d-1) ≤ (d:ℝ)*((d:ℝ)-1)/2*(1-u)^2 := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have hr : 1-u^(n+1)-((n+1:ℕ):ℝ)*(1-u)*u^((n+1)-1) =
      (1-u^n-(n:ℝ)*(1-u)*u^(n-1))+(n:ℝ)*(1-u)^2*u^(n-1) := by
      cases n with
      | zero => norm_num
      | succ k =>
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_succ,pow_succ]
        ring
    have hc := mul_le_mul_of_nonneg_left (show u^(n-1) ≤ 1 from pow_le_one₀ h0 h1)
      (show 0≤(n:ℝ)*(1-u)^2 by positivity)
    rw [hr]
    push_cast
    nlinarith only [ih,hc]

theorem singleton_losses (u : ℝ) (hu : 0≤ u ∧ u≤ 1) (K : Finset V) (g : Finset V → ℝ)
    (hg : ∀ Q⊆K, 0≤ g Q ∧ g Q≤ 1) :
    u^K.card*(1-g ∅) + (1-u)*u^(K.card-1)*(∑ c∈K, (1-g {c})) ≤
      1-∑ Q∈K.powerset, atom u K Q*g Q := by
  let loss (Q : Finset V) := atom u K Q*(1-g Q)
  let S := K.image (fun c => ({c}:Finset V))
  have hsub : insert ∅ S ⊆ K.powerset := by
    intro Q hQ
    rcases mem_insert.mp hQ with rfl|hQ
    · exact mem_powerset.mpr (empty_subset _)
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hQ
      exact mem_powerset.mpr (singleton_subset_iff.mpr hc)
  have hn (Q : Finset V) (hQ : Q ∈ K.powerset) : 0≤ loss Q := by
    dsimp [loss,atom]
    exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (pow_nonneg hu.1 _))
      (sub_nonneg.mpr (hg _ (mem_powerset.mp hQ)).2)
  have hsmall : (∑ Q ∈ insert ∅ S, loss Q) ≤ ∑ Q∈K.powerset, loss Q :=
    sum_le_sum_of_subset_of_nonneg hsub (fun Q hQ _ => hn Q hQ)
  have hsum : (∑ Q∈K.powerset, loss Q)=1-∑ Q∈K.powerset, atom u K Q*g Q := by
    simp [loss,mul_sub,sum_sub_distrib,atom_sum]
  rw [hsum] at hsmall
  rw [sum_insert (by simp [S])] at hsmall
  have he : (∑ Q∈S, loss Q)=∑ c∈K, loss {c} := sum_image (fun _ _ _ _ he => singleton_injective he)
  rw [he] at hsmall
  simpa only [loss,atom,card_empty,pow_zero,one_mul,Nat.sub_zero,card_singleton,pow_one,Finset.mul_sum,mul_assoc] using hsmall

theorem finite_leaf_average (s : ℕ) (hs : 0< s) (K : Finset V) (hk : K.card≤ s) (g : Finset V → ℝ)
    (hg : ∀ Q⊆K, 0≤ g Q ∧ g Q≤ 1) (hmono : ∀ c∈K, g ∅≤ g {c}) :
    let a := (K.card:ℝ)/s
    marking s K g - a^2/2 ≤ (1-a)*g ∅ + (∑ c∈K, g {c})/s := by
  let u := Real.exp (-(1/(s:ℝ)))
  let q := 1-u
  let d : ℝ := K.card
  let z := u^K.card
  let w := q*u^(K.card-1)
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hu : 0≤ u ∧ u≤ 1 := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have hneg : -(1/(s:ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    simpa [u] using Real.exp_le_exp.mpr hneg
  have hq : 0≤ q := sub_nonneg.mpr hu.2
  have hqs : q≤ 1/s := by dsimp [q,u]; linarith [Real.one_sub_le_exp_neg (1/(s:ℝ))]
  have hw : w≤ 1/s := (mul_le_of_le_one_right hq (show u^(K.card-1) ≤ 1 from pow_le_one₀ hu.1 hu.2)).trans hqs
  let G := ∑ c∈K, g {c}
  have hG : d*g ∅ ≤ G := by simpa [d,G] using sum_le_sum (fun c (hc : c∈K) => hmono c hc)
  have hL := singleton_losses u hu K g hg
  rw [sum_sub_distrib] at hL
  change z*(1-g ∅)+w*((∑ _∈K,(1:ℝ))-G) ≤ 1-marking s K g at hL
  simp only [sum_const,nsmul_eq_mul,mul_one] at hL
  change z*(1-g ∅)+w*(d-G) ≤ _ at hL
  have htail := two_mark_tail hu.1 hu.2 K.card
  change 1-z-d*q*u^(K.card-1)≤ d*(d-1)/2*q^2 at htail
  have hcnt : 0≤ 1-z-d*w := by
    have hh := singleton_losses u hu K (fun _ => 0) (by intro Q hQ; norm_num)
    simp [atom] at hh
    dsimp [z,d,w,q]
    linarith
  have hp := (hg ∅ (empty_subset _)).1
  have hx := mul_nonneg hcnt hp
  have hcmp := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hG)
  have hd : 0≤ d := by dsimp [d]; positivity
  have hsmall : d*(d-1)/2*q^2 ≤ (d/s)^2/2 := by
    have hqa : d*q ≤ d/s := by simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hqs hd
    nlinarith [sq_nonneg q,mul_nonneg hd (sq_nonneg q),
      mul_self_le_mul_self (mul_nonneg hd hq) hqa]
  dsimp only
  change marking s K g - (d/s)^2/2 ≤ (1-d/s)*g ∅+G/s
  rw [show d/s = d*(1/s) by ring,show G/s=G*(1/s) by ring] at *
  dsimp only [w] at *
  nlinarith only [hL,hx,hcmp,htail,hsmall]

end TransversalLeaf
open Finset TransversalLeaf

theorem finite_marking_single_leaf_average {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0<s) (K : Finset V) (hk : K.card≤ s) (g : Finset V → ℝ)
    (hg : ∀ Q ⊆ K, 0≤ g Q ∧ g Q≤ 1) (hmono : ∀ c∈K, g ∅≤ g {c}) :
    let a := (K.card:ℝ)/s
    TransversalLeaf.marking s K g - a^2/2 ≤
      (1-a)*g ∅ + (∑ c ∈ K, g {c})/s := by exact TransversalLeaf.finite_leaf_average s hs K hk g hg hmono
