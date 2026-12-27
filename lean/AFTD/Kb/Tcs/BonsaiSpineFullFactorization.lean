import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiPrimeForestInjective
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BonsaiSparseHookDifference

/-!
# bonsai_spine_full_factorization

Topic: combinatorics   Node: c034a42e5299

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Separate interior components from the ends of an almost spanning path.

Suppose two products agree, each consisting of the upper code top of a ready list of sides of an ancestor order, a power of the outer indeterminate, the sample form of an induced forest and the body polynomial of an induced forest. Assume neither body is divisible by the outer indeterminate. Then the exponents agree and the corresponding top, form and body factors agree separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

lemma diagonal_step (p : Base) (k : ℕ) (hd : p.natDegree ≤ k) (hp : 1 ≤ p.coeff k) :
    (X*p+(X-1)*X^k).natDegree ≤ k+1 ∧ 2 ≤ (X*p+(X-1)*X^k).coeff (k+1) := by
  have h : (X-1 : Base).natDegree ≤ 1 := by
    simpa using (natDegree_X_sub_C (1 : ℤ)).le
  constructor
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      omega
  · have hc : (X-1 : Base).coeff 1 = 1 := by simp [coeff_one]
    rw [coeff_add, coeff_X_mul, Nat.add_comm k 1, coeff_mul_X_pow, hc]
    omega

lemma diagonal_forest {n : ℕ} {A : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (U : Finset (Fin n)) :
    ((form A U).eval X).natDegree ≤ U.card ∧ 1 ≤ ((form A U).eval X).coeff U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · simp [BonsaiLeaf.empty]
    obtain ⟨W,hw⟩ := peel ha hu
    by_cases e : W = U
    · subst W
      obtain ⟨r,hr,hh⟩ := hw.2.1
      obtain ⟨d,c⟩ := ih (U.erase r) (erase_ssubset hr)
      obtain ⟨u,b⟩ := diagonal_step _ _ d c
      rw [tree_form ha hr hh, eval_add, eval_mul, eval_X, eval_C, ← card_erase_add_one hr]
      exact ⟨u, le_trans (by decide : (1 : ℤ) ≤ 2) b⟩
    · obtain ⟨d,c⟩ := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hw.1,e⟩)
      obtain ⟨r,hr,_⟩ := hw.2.1
      have lt : U \ W ⊂ U :=
        ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hw.1 hr))).2 hr⟩
      obtain ⟨d',c'⟩ := ih _ lt
      have sz : U.card = W.card + (U \ W).card := by
        rw [card_sdiff_of_subset hw.1]
        have := card_le_card hw.1
        omega
      rw [part_form hw, eval_mul, sz, coeff_mul_add_eq_of_natDegree_le d d']
      exact ⟨natDegree_mul_le.trans (Nat.add_le_add d d'), one_le_mul_of_one_le_of_one_le c c'⟩

lemma diagonal {n : ℕ} {A : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    {I : Finset (Fin n)} (hi : rooted A I) :
    2 ≤ ((form A I).eval X).leadingCoeff := by
  obtain ⟨r,hr,hh⟩ := hi
  obtain ⟨d,c⟩ := diagonal_forest ha (I.erase r)
  obtain ⟨u,b⟩ := diagonal_step _ _ d c
  rw [tree_form ha hr hh, eval_add, eval_mul, eval_X, eval_C, leadingCoeff,
    natDegree_eq_of_le_of_coeff_ne_zero u (by omega)]
  exact b

end
end BonsaiFull

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {n : ℕ} {A : Fin n → Fin n → Prop}

lemma relTree (ha : is_bonsai_ancestor_order A) (B : Fin n → Fin n → Prop)
    {I : Finset (Fin n)} (V : Finset (Fin n)) (hi : rooted A I) :
    IsRelPrime (form A I) (body B V) := by
  have e : eval₂RingHom (Int.castRingHom Base) (X:Base) = RingHom.id Base := by
    ext <;> simp [Polynomial.coe_eval₂RingHom]
  have pr : Prime (X-1:Base) := by simpa using prime_X_sub_C (1:ℤ)
  have irr := BonsaiPrime.primeTree pr ha hi
  rw [BonsaiPrime.imageForm,e,Polynomial.map_id] at irr
  apply irr.isRelPrime_iff_not_dvd.mpr
  intro bad
  have q : (form A I).eval X ∣ (X-1:Base) * X^V.card := by
    have g := map_dvd (evalRingHom (X:Base)) bad
    simp [body,BonsaiLeaf.delta,residue] at g
    exact g
  have m : ((X-1:Base) * X^V.card).Monic := by
    simpa using (monic_X_sub_C (1:ℤ)).mul (monic_X_pow V.card)
  have z := Int.isUnit_iff.mp (m.isUnit_leadingCoeff_of_dvd q)
  have w := diagonal ha hi
  omega

lemma relBody (ha : is_bonsai_ancestor_order A) (B : Fin n → Fin n → Prop)
    (I V : Finset (Fin n)) : IsRelPrime (form A I) (body B V) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hi
    · rw [BonsaiLeaf.empty]
      exact fun _ e _ => isUnit_of_dvd_one e
    obtain ⟨W,hw⟩ := BonsaiLeaf.peel ha hi
    obtain ⟨r,hr,_⟩ := hw.2.1
    have lt : I \ W ⊂ I := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hr))).2 hr⟩
    rw [BonsaiLeaf.part_form hw]
    exact (relTree ha B V hw.2.1).mul_left (ih _ lt)

end
end BonsaiFull

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {n : ℕ} {A : Fin n → Fin n → Prop} {L : List (Finset (Fin n))}
local notation "ch" => BonsaiChain.collapse

lemma relSpan (ha : is_bonsai_ancestor_order A) (u : ℕ) (I T : Finset (Fin n))
    (B : Fin n → Fin n → Prop) (hl : ready L) :
    IsRelPrime (X^u * form A I * body A T) (top B L) := by
  refine IsRelPrime.mul_left ?_ (BonsaiLong.rel ha T B hl)
  obtain ⟨q,hq⟩ := topReduce B L hl
  have hx : ch X = X := by simp [BonsaiChain.collapse]
  have cp : IsCoprime (ch (X^u * form A I)) (ch (top B L)) := by
    rw [map_mul,map_pow,hx,BonsaiChain.lowForm,hq,← pow_add]
    apply IsCoprime.pow_left
    exact ⟨-((X-1)*q),1,by ring⟩
  have m : (X^u * form A I).Monic := (monic_X_pow u).mul (fd ha I).1
  intro f h k
  apply isUnit_of_isUnit_leadingCoeff_of_isUnit_map (evalRingHom (1:ℤ))
    (m.isUnit_leadingCoeff_of_dvd h)
  exact cp.isRelPrime (map_dvd ch h) (map_dvd ch k)

/-- A one-vertex tree has body divisible by X, so relBody excludes X
from the interior forest as well. -/
lemma relShift (ha : is_bonsai_ancestor_order A) (I : Finset (Fin n))
    {T : Finset (Fin n)} (ht : ¬ (X : Plane) ∣ body A T) :
    IsRelPrime (X : Plane) (form A I * body A T) := by
  apply IsRelPrime.mul_right
  · obtain ⟨x,hx⟩ := ha.2.2.2.1
    have d : (X : Plane) ∣ body A {x} := by
      rw [(doRoot ha (mem_singleton_self x) (fun y _ => hx y)).1]
      exact dvd_mul_right _ _
    exact (relBody ha A I {x}).symm.of_dvd_left d
  · exact prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ht

lemma splitMonic {p q a b : Plane} (hp : p.Monic) (hq : q.Monic)
    (r : IsRelPrime p b) (s : IsRelPrime q a) (eq : a*p = b*q) :
    p = q ∧ a = b := by
  have d : p ∣ q := by
    apply r.dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_left _ _
  have d' : q ∣ p := by
    apply s.dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_left _ _
  have e := eq_of_monic_of_associated hp hq (associated_of_dvd_dvd d d')
  rw [e] at eq
  exact ⟨e,mul_right_cancel₀ hq.ne_zero eq⟩

end
end BonsaiFull

set_option maxHeartbeats 600000 in
open Polynomial BonsaiLeaf BonsaiLong BonsaiFull in
theorem bonsai_spine_full_factorization {n u v : ℕ}
    {A B : Fin n → Fin n → Prop} {I J T V : Finset (Fin n)}
    {L M : List (Finset (Fin n))}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : ready L) (hm : ready M)
    (ht : ¬ (X : Plane) ∣ body A T) (hv : ¬ (X : Plane) ∣ body B V)
    (eq : top A L * (X^u * form A I * body A T) =
          top B M * (X^v * form B J * body B V)) :
    u = v ∧ top A L = top B M ∧ form A I = form B J ∧ body A T = body B V := by
  obtain ⟨e,et⟩ := splitMonic
    (((monic_X_pow u).mul (fd ha I).1).mul (bm ha T))
    (((monic_X_pow v).mul (fd hb J).1).mul (bm hb V))
    (relSpan ha u I T B hm) (relSpan hb v J V A hl) eq
  have e' : form A I * body A T * X^u = form B J * body B V * X^v := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using e
  obtain ⟨ep,er⟩ := splitMonic (monic_X_pow u) (monic_X_pow v)
    (relShift hb J hv).pow_left (relShift ha I ht).pow_left e'
  have eu := congrArg Polynomial.natDegree ep
  rw [natDegree_X_pow,natDegree_X_pow] at eu
  obtain ⟨eb,ef⟩ := splitMonic (bm ha T) (bm hb V)
    (relBody hb A J T).symm (relBody ha B I V).symm er
  exact ⟨eu,et,ef,eb⟩
