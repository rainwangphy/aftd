import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPartyScoreRigidity
import AFTD.Kb.GameTheoryEconomics.EjrReachablePavStuck
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.EjrPartyReachable
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrPartyScoreTrade

/-!
# ejr_no_reachable_score_extension

Topic: social_choice   Node: a0ff3f01388d

Provenance: original. Related work: IN-3681, OP-22, arXiv:2007.01795 §7.1 Q2. AFTD ejr_reachable_pav_stuck excludes the harmonic score after requiring prior EJR prefixes. Compare arXiv:1407.8269 Theorem 10 for unconstrained harmonic maximization and arXiv:2302.01989 Proposition 8 for adjacent EJR committees. Here any common real-valued score is tested only over reachable prefixes.

For every function f from natural numbers to real numbers with f(0) strictly less than f(1), there exist natural numbers n, m, k with n positive and k less than m, an approval profile A for n voters on m candidates, and a candidate set W such that EJRReach.reached A k W holds and the following is true for every X satisfying EJRReach.reached A k X. EJRReach.value f A X is at most EJRReach.value f A W, and for every candidate set Y with is_ejr_committee A (k+1) Y and X contained in Y, EJRReach.value f A X is strictly less than EJRReach.value f A W. Here reached means that a monotone sequence of EJR committees through k has the given set at k. Value sums f of the approval count in the set over all voters.
-/

namespace EJRReach
open Finset
variable {n m k : ℕ}

lemma anchored {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} (r : reached A k W) :
    is_ejr_committee A k W := by
  obtain ⟨P,_,rfl,ok⟩ := r
  exact ok _ le_rfl

lemma affine (f : ℕ → ℝ) (h : advances f) (A : Fin n → Finset (Fin m))
    (X : Finset (Fin m)) :
    value f A X = (n:ℝ)*f 0 + (f 1 - f 0)*(EJRHarm.score A X:ℝ) := by
  unfold value EJRHarm.score
  simp_rw [fun i : Fin n => ejr_party_score_rigidity f h (A i ∩ X).card]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,Rat.cast_sum]

lemma obstruction (f : ℕ → ℝ) (hf : f 0 < f 1) :
    ∃ (n m k : ℕ) (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)), 0 < n ∧
      k < m ∧ reached A k W ∧ ∀ X, reached A k X → extendsAt A k X → value f A X < value f A W := by
  classical
  by_cases h : advances f
  · obtain ⟨m,B,P,sz,mon,ok,low⟩ := ejr_reachable_pav_stuck
    refine ⟨164032,m,351,B,P 351,by decide,sz,⟨P,mon,rfl,ok⟩,?_⟩
    rintro X ⟨Q,mq,x,o⟩ ⟨ex,Y,ey,xy⟩
    have sub : Q 134 ⊆ X := by rw [← x]; exact mq (by decide)
    have lt := (low _ _ (o _ (by decide)) ex.1 sub).2 Y ey xy
    rw [affine f h,affine f h]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast lt) (sub_pos.mpr hf)) _
  unfold advances at h
  push Not at h
  obtain ⟨n,m,k,A,hn,km,_,W,r,win⟩ := h
  exact ⟨n,m,k,A,W,hn,km,r,fun X _ e => win X e⟩
end EJRReach

open EJRReach Finset

theorem ejr_no_reachable_score_extension (f : ℕ → ℝ) (hf : f 0 < f 1) :
    ∃ (n m k : ℕ) (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)),
      0 < n ∧ k < m ∧ reached A k W ∧
      ∀ X, reached A k X → value f A X ≤ value f A W ∧
        ∀ Y, is_ejr_committee A (k+1) Y → X ⊆ Y → value f A X < value f A W := by
  classical
  obtain ⟨n,m,k,A,U,hn,km,r,bad⟩ := obstruction f hf
  let F := univ.filter (reached A k)
  have uf : U ∈ F := mem_filter.mpr ⟨mem_univ _,r⟩
  obtain ⟨W,wf,opt⟩ := F.exists_max_image (value f A) ⟨U,uf⟩
  refine ⟨n,m,k,A,W,hn,km,(mem_filter.mp wf).2,fun X rx => ⟨opt _ (mem_filter.mpr
    ⟨mem_univ _,rx⟩),fun Y ey xy => ?_⟩⟩
  exact (bad X rx ⟨anchored rx,Y,ey,xy⟩).trans_le (opt U uf)
