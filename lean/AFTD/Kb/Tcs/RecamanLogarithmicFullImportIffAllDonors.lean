import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentBudgetIffTwoExtremeDonors
import AFTD.Kb.Tcs.RecamanFullFloorImportTestImpliesWitnessDescent
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation

/-!
# recaman_logarithmic_full_import_iff_all_donors

Topic: combinatorics   Node: d86eb7da4fb1

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Integer rounding of the full import price at a permanent ascent.

For every nonnegative receiver ending strictly above zero, a single test with all floor demands paid at their minimum cost is equivalent to the score bound for every donor ending at its maximum, when boundary credits are the floor logarithms to base two of one plus the ceiling descent counts. The outgoing credit and the descent allowance can be chosen arbitrarily.
-/

namespace RecamanIntegerBudget
open RecamanSharp RecamanWordInterface RecamanFullImports RecamanFullReceiver

theorem rounded {p I C D : Nat} :
    p+I ≤ Nat.log 2 (C+1)+D ↔ 2^p*2^I ≤ (C+1)*2^D := by
  rw [← pow_add]
  constructor
  · intro h
    apply le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  · intro h
    have b:=Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1<(2:Nat)) (C+1))
      (show 0<(2:Nat)^D by positivity)
    rw [←pow_add] at b
    by_contra! no
    exact (not_le_of_gt (h.trans_lt b)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem logarithmic (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) (high : 0<atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ sums (1::l)=insert 0 (demands y) ∧
      ∀ p D : Nat,
        (∀ x : List Bool, (∀ i, path x i≤path x (Fin.last x.length)) →
           p+score (x++[true]) y ≤ Nat.log 2 ((roofDown x).card+1)+D) ↔
        p+(score [] y+(1::l).length) ≤ Nat.log 2 (total (1::l)+1)+D := by
  obtain ⟨l,lp,lr,iff⟩:=RecamanDonorRealization.extremes_iff y pos high
  refine ⟨l,lp,lr,?_⟩
  intro p D
  have pp : 0<(2:Nat)^p := by positivity
  have eq:=iff (2^p-1) D
  rw [Nat.sub_add_cancel pp] at eq
  constructor
  · intro all
    exact rounded.mpr ((eq.mp (fun x hx => rounded.mp (all x hx))).2)
  · intro full x hx
    have logBound : Nat.log 2 (total (1::l)+1)<(1::l).length+1 :=
      Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (slack l)
    have empty : 2^p*2^(score [] y)≤2^D := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact rounded.mpr (eq.mpr ⟨empty,rounded.mp full⟩ x hx)
end RecamanIntegerBudget

theorem recaman_logarithmic_full_import_iff_all_donors (y : List Bool) (pos : ∀ i≤y.length, 0≤RecamanWordInterface.atHeight y i) (high : 0<RecamanWordInterface.atHeight y y.length) :
    ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧ RecamanFullImports.sums (1::l)=insert 0 (RecamanWordInterface.demands y) ∧
      ∀ p D : Nat,
        (∀ x : List Bool, (∀ i, RecamanSharp.path x i≤RecamanSharp.path x (Fin.last x.length)) →
           p+RecamanSharp.score (x++[true]) y ≤ Nat.log 2 ((RecamanWordInterface.roofDown x).card+1)+D) ↔
        p+(RecamanSharp.score [] y+(1::l).length) ≤ Nat.log 2 (RecamanFullImports.total (1::l)+1)+D := by
  exact RecamanIntegerBudget.logarithmic y pos high
