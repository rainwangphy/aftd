import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed

/-!
# matching_retention_interval_count

Topic: combinatorics   Node: 9043f3182bc0

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. One-sided case of the butterfly inequality for disjoint occurrence (https://math.dartmouth.edu/~pw/Math100/reimer.pdf, Theorem 4.1), with body X and tip X minus E.

Let S and K be finite families of finite subsets of a vertex type and W a finite ground set containing all members of S as subsets. Let U be a downward closed property of finite sets. For each X in S let E(X) be a subset of X such that W minus E(X) has property U. Suppose every Y between X minus E(X) and X, inclusively, that has property U belongs to K. Then the cardinality of S is at most the cardinality of K.
-/

namespace Retain.Intervals
open Finset
variable {V : Type} [DecidableEq V]

def coeff (S : Finset (Finset V)) (E : Finset V → Finset V)
    (f : Finset V → ZMod 2) (Y : Finset V) :=
  ∑ X ∈ S, if X \ E X ⊆ Y ∧ Y ⊆ X then f X else 0

lemma toggle (S : Finset (Finset V)) (E : Finset V → Finset V)
    (f : Finset V → ZMod 2) (B : Finset V)
    (h : ∀ X ∈ S, E X ⊆ X ∧ ∃ i ∈ B, i ∈ E X) :
    ∑ Y ∈ B.powerset, coeff S E f Y = 0 := by
  unfold coeff
  rw [sum_comm]
  apply sum_eq_zero
  intro X hx
  obtain ⟨sub,i,ib,ie⟩ := h X hx
  let g (Y : Finset V) := if X \ E X ⊆ Y ∧ Y ⊆ X then f X else 0
  have he (Y : Finset V) : g (insert i Y) = g Y := by
    have a : X \ E X ⊆ insert i Y ↔ X \ E X ⊆ Y := by
      constructor
      · intro u v hv
        rcases mem_insert.mp (u hv) with rfl|m
        · exact False.elim ((mem_sdiff.mp hv).2 ie)
        exact m
      exact fun u => u.trans (subset_insert _ _)
    simp only [g,a,insert_subset_iff,sub ie,true_and]
  change (∑ Y ∈ B.powerset, g Y) = 0
  rw [← insert_erase ib,sum_powerset_insert (notMem_erase _ _)]
  simp_rw [he]
  rw [← two_mul,show (2 : ZMod 2) = 0 from by decide,zero_mul]

lemma recover {S : Finset (Finset V)} {W : Finset V}
    (inside : S ⊆ W.powerset) (E : Finset V → Finset V)
    (f : Finset V → ZMod 2)
    (h : ∀ X ∈ S, E X ⊆ X)
    (hzero : ∀ B ⊆ W, (∃ X ∈ S, Disjoint B (E X)) → coeff S E f B = 0) :
    ∀ X ∈ S, f X = 0 := by
  have allzero (B : Finset V) : B ⊆ W → coeff S E f B = 0 := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro bw
      by_cases u : ∃ X ∈ S, Disjoint B (E X)
      · exact hzero B bw u
      have eq : ∑ Y ∈ B.powerset, coeff S E f Y = 0 := by
        refine toggle S E f B ?_
        intro X hx
        refine ⟨h X hx,?_⟩
        by_contra! hn
        exact u ⟨X,hx,disjoint_left.mpr (by intro a ha hb; exact hn a ha hb)⟩
      rw [sum_eq_single B] at eq
      · exact eq
      · intro Y hy ne
        have yb := mem_powerset.mp hy
        exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨yb,ne⟩) (yb.trans bw)
      · intro hn
        exact False.elim (hn (mem_powerset.mpr (Subset.refl _)))
  intro A ha
  by_contra bad
  obtain ⟨X,hx,large⟩ := exists_max_image (S.filter fun X => f X ≠ 0)
    Finset.card ⟨A,mem_filter.mpr ⟨ha,bad⟩⟩
  obtain ⟨x,nz⟩ := mem_filter.mp hx
  have eq := allzero X (mem_powerset.mp (inside x))
  unfold coeff at eq
  rw [sum_eq_single X] at eq
  · exact nz (by simpa [sdiff_subset] using eq)
  · intro Y hy ne
    split_ifs with hyx
    · by_contra bad'
      exact ne (eq_of_subset_of_card_le hyx.2 (large Y (mem_filter.mpr ⟨hy,bad'⟩))).symm
    rfl
  · exact fun hn => (hn x).elim

end Retain.Intervals

open Finset Retain.Intervals

theorem matching_retention_interval_count {V : Type} [DecidableEq V]
    (W : Finset V) (S K : Finset (Finset V)) (U : Finset V → Prop)
    (E : Finset V → Finset V) (inside : S ⊆ W.powerset)
    (down : ∀ ⦃Y B⦄, Y ⊆ B → U B → U Y)
    (base : ∀ X ∈ S, E X ⊆ X ∧ U (W \ E X))
    (hit : ∀ X ∈ S, ∀ Y, X \ E X ⊆ Y → Y ⊆ X → U Y → Y ∈ K) :
    S.card ≤ K.card := by
  classical
  let lift (f : ↥S → ZMod 2) (X : Finset V) :=
    if h : X ∈ S then f ⟨X,h⟩ else 0
  let code (f : ↥S → ZMod 2) (B : ↥K) := coeff S E (lift f) B
  have inj : Function.Injective code := by
    intro f g eq
    let d (X : Finset V) := lift f X - lift g X
    have vanish (B : Finset V) (bw : B ⊆ W) (hb : ∃ X ∈ S, Disjoint B (E X)) :
        coeff S E d B = 0 := by
      by_cases hk : B ∈ K
      · have he : coeff S E (lift f) B = coeff S E (lift g) B := congrFun eq ⟨B,hk⟩
        rw [← sub_eq_zero] at he
        unfold coeff at he ⊢
        rw [← sum_sub_distrib] at he
        refine Eq.trans ?_ he
        refine sum_congr rfl ?_
        intro X hx
        split_ifs <;> simp [d]
      obtain ⟨X,hx,hd⟩ := hb
      have u := down (show B ⊆ W \ E X from
        fun i hi => mem_sdiff.mpr ⟨bw hi,fun he => disjoint_left.mp hd hi he⟩) (base X hx).2
      refine sum_eq_zero ?_
      intro A ha
      exact if_neg (fun t => hk (hit A ha B t.1 t.2 u))
    have recov := recover inside E d (fun X hx => (base X hx).1) vanish
    funext X
    simpa [d,lift,X.property,sub_eq_zero] using recov X X.property
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_coe,ZMod.card] at bound
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp bound
