import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinRaiseMinimum
import AFTD.Kb.GameTheoryEconomics.EfxTwinTwoShareBound
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_strict_maximin_gap

Topic: fair_division   Node: 9626d25101d6

Provenance: helper lemma. OP-7, IN-3967. Application to the maximizing triple of efx_twin_three_reserves via efx_twin_two_share_bound and efx_twin_raise_minimum. No failure assumption.

Take three positive additive helper rows and a positive additive comparison row w on finitely many goods. Call a triple of disjoint sets free when two distinct helpers divide all remaining goods in mutual EFX and cover every one-good deletion of each free set. The pair of helpers may be chosen. For at least three goods and distinct subset sums under w, there exists a free triple A,B,T whose minimum w(T) is maximal and strictly exceeds the minimum w-value in every five-way partition. A and B can be chosen above T with all w-deletions at most w(T), minimizing at this T the sum over helpers and over D=A,B of the maximum between the full T value and the deletion values of D for the same helper among such free pairs.
-/

set_option maxHeartbeats 900000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {P Q A B T J : Bag m}

lemma minToTwin (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (inj : Function.Injective (EfxTwin.V w)) (cap : Cap u w (EfxTwin.V w T))
    (p : 0 < EfxTwin.V w T) (e : Pack P T A B J)
    (hp : EfxTwin.V w T ≤ EfxTwin.V w P)
    (ha : EfxTwin.V w T ≤ EfxTwin.V w A) (hb : EfxTwin.V w T ≤ EfxTwin.V w B)
    (hj : EfxTwin.V w T ≤ EfxTwin.V w J) :
    False := by
  have up {X : Bag m} (d : Disjoint T X) (hi : EfxTwin.V w T ≤ EfxTwin.V w X) :
      EfxTwin.V w T < EfxTwin.V w X := by
    refine hi.lt_of_ne fun eq => ?_
    have z := inj eq
    subst X
    rw [disjoint_self.mp d] at p
    exact p.not_ge (by simp [EfxTwin.V,additive_valuation])
  obtain ⟨X,Y,Z,free,x,y,z⟩ := efx_twin_raise_minimum hu hw e (up e.1.symm hp) (up e.2.2.2.2.1 ha)
    (up e.2.2.2.2.2.1 hb) (up e.2.2.2.2.2.2.1 hj)
  exact cap X Y Z free x y z

lemma lowInFive (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (inj : Function.Injective (EfxTwin.V w)) (cap : Cap u w (EfxTwin.V w T))
    (p : 0 < EfxTwin.V w T)
    (e : Pack P Q A B J) :
    ∃ D ∈ ({P,Q,A,B,J} : Finset (Bag m)), EfxTwin.V w D < EfxTwin.V w T := by
  by_contra! bad
  have hp := bad P (by simp)
  have hq := bad Q (by simp)
  have ha := bad A (by simp)
  have hb := bad B (by simp)
  have hj := bad J (by simp)
  rcases hp.eq_or_lt with eq|hp
  · have z := inj eq
    subst P
    exact minToTwin hu hw inj cap p (packRev e) hq ha hb hj
  rcases hq.eq_or_lt with eq|hq
  · have z := inj eq
    subst Q
    exact minToTwin hu hw inj cap p e hp.le ha hb hj
  rcases ha.eq_or_lt with eq|ha
  · have z := inj eq
    subst A
    exact minToTwin hu hw inj cap p (packRev (packA e)) hq.le hp.le hb hj
  rcases hb.eq_or_lt with eq|hb
  · have z := inj eq
    subst B
    exact minToTwin hu hw inj cap p (packRev (packA (packRot e))) hq.le hp.le hj ha.le
  rcases hj.eq_or_lt with eq|hj
  · have z := inj eq
    subst J
    exact minToTwin hu hw inj cap p (packRev (packA (packRot (packRot e)))) hq.le hp.le ha.le hb.le
  exact noFive hu hw cap e hp hq ha hb hj
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_strict_maximin_gap {m : ℕ} (hm : 3 ≤ m) (u : Rows m) (w : Row m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (inj : Function.Injective (EfxTwin.V w)) :
    ∃ T A B, Minimum u w T A B ∧ Cap u w (EfxTwin.V w T) ∧
      ∀ P Q X Y Z, Pack P Q X Y Z →
      ∃ D ∈ ({P,Q,X,Y,Z} : Finset (Bag m)), EfxTwin.V w D < EfxTwin.V w T := by
  obtain ⟨T,A,B,p,cap,mn⟩ := start hm hu hw inj
  exact ⟨T,A,B,mn,cap,fun _ _ _ _ _ e => lowInFive hu hw inj cap p e⟩
