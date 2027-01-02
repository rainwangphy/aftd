import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamOrderBoundary
import AFTD.Kb.Tcs.UlamHeadProjection
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity

/-!
# ulam_bounded_order_cost

Topic: combinatorics   Node: f5e6a2a2f20d

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Let 2 ≤ t ≤ n, J an anticode of diameter at most n−t. Suppose F satisfies UShadow.Flat m F J. Let P be a nonempty anticode of the same diameter bound determined by the relative order on some C of size at most m. If P ⊆ H ⊆ F ∪ P then n! + 2 m! |H| ≤ 2 m! t! times the maximum number of occupied t-layouts of H.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow
variable {n t m : ℕ}

noncomputable def hull (S : Pool n) (F : Fam n) : Fam n :=
  UGapMass.up S (F.image (UGapMass.canon S))

lemma mem_hull {S : Pool n} {F : Fam n} {a : Word n} :
    a ∈ hull S F ↔ ∃ b ∈ F, Agree S b a := by
  rw [hull,UGapMass.mem_up,mem_image]
  constructor
  · rintro ⟨b,hb,h⟩
    have e := (UGapMass.agree S b).symm
    rw [h] at e
    exact ⟨_,hb,e.trans (UGapMass.agree _ _)⟩
  rintro ⟨b,hb,h⟩
  exact ⟨_,hb,UGapMass.same h⟩

lemma hull_size (S : Pool n) (F : Fam n) :
    (hull S F).card = (F.image (UGapMass.canon S)).card * S.card.factorial :=
  UGapMass.card_up _ _ (image_subset_iff.mpr fun a _ => UGapMass.mem _ _)

lemma hull_bound (F : Fam n) {S : Pool n} (st : S.card = t) :
    (hull S F).card ≤ occupied t F * t.factorial := by
  classical
  let f := UGapMass.canon S
  let I := F.image f
  have inv (x : ↥I) : ∃ b ∈ F, f b = x.val := mem_image.mp x.property
  choose r hr er using inv
  let G := univ.image r
  have inj : Function.Injective r := by
    intro x y e
    exact Subtype.ext ((er x).symm.trans ((congrArg f e).trans (er y)))
  have wit : Witness t F G := by
    refine ⟨image_subset_iff.mpr (fun x _ => hr x),S,st,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    have h : f (r x) = f (r y) := UGapMass.same (S:=S) eq
    rw [er x,er y] at h
    exact congrArg r (Subtype.ext h)
  have le := UChoice.bound wit
  unfold G at le
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
  rw [hull_size,st]
  exact Nat.mul_le_mul_right _ le

lemma bill {F : Fam n} (tn : t ≤ n) (i : Fin n) (A : Pool n) (sub : F ⊆ starts i A) :
    occupied t F * t.factorial ≤ (A.card+t)*(n-1).factorial := by
  obtain ⟨G,⟨gf,S,st,uniq⟩,eq⟩ := realize tn F
  have inj : Set.InjOn (UGapMass.canon S) ↑G := by
    intro a ha b hb h
    have e := (UGapMass.agree S a).symm
    rw [h] at e
    exact uniq a ha b hb (e.trans (UGapMass.agree _ _))
  have incl : hull S G ⊆ starts i (A ∪ S) := by
    intro w hw
    obtain ⟨v,hv,h⟩ := mem_hull.mp hw
    apply mem_starts.mpr
    by_cases ws : w i ∈ S
    · exact mem_union_right _ ws
    have e : v.symm (w i) = i := by
      have f := h (w i) ws
      unfold pos at f
      rw [Equiv.symm_apply_apply] at f
      exact Fin.ext f
    exact mem_union_left _ (by rw [← show v i = w i from (congrArg v e.symm).trans
      (Equiv.apply_symm_apply v _)]; exact mem_starts.mp (sub (gf hv)))
  have cap := card_le_card incl
  rw [hull_size,card_image_of_injOn inj,eq,st,heads] at cap
  exact cap.trans (Nat.mul_le_mul_right _ ((card_union_le A S).trans_eq (by rw [st])))

lemma Flat.half_of {F J : Fam n} (flat : Flat m F J) (hj : 2*J.card ≤ n.factorial)
    {C : Pool n} (cm : C.card ≤ m) {P : Fam n} (h : ClosedOn C P) :
    2*(F ∩ P).card ≤ P.card := by
  have v := Nat.mul_le_mul_left 2 (flat C cm P h)
  have u := Nat.mul_le_mul_right P.card hj
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  rw [← mul_assoc,← mul_assoc] at v
  exact v.trans (u.trans_eq (mul_comm _ _))

end UShadow

theorem ulam_bounded_order_cost {n t m : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (J F P H : Fam n) (hj : Anti J (n-t)) (flat : Flat m F J)
    (C : Pool n) (cm : C.card ≤ m) (ne : P.Nonempty) (sat : ClosedOn C P)
    (anti : Anti P (n-t)) (keep : P ⊆ H) (onlyP : H ⊆ F ∪ P) :
    n.factorial + 2*m.factorial*H.card ≤ 2*m.factorial*(occupied t H * t.factorial) := by
  classical
  obtain ⟨S,D,st,dn,dc,dis,move⟩ := ulam_order_boundary ht tn C P ne sat anti
  have incl : H ∪ (D \ F) ⊆ hull S H := by
    intro a ha
    apply mem_hull.mpr
    rcases mem_union.mp ha with ah|ad
    · exact ⟨a,ah,fun _ _ => rfl⟩
    obtain ⟨b,hb,h⟩ := move a (mem_sdiff.mp ad).1
    exact ⟨b,keep hb,h⟩
  have d : Disjoint H (D \ F) := by
    apply disjoint_left.mpr
    intro a ha af
    obtain ⟨ad,nf⟩ := mem_sdiff.mp af
    exact disjoint_left.mp dis ad ((mem_union.mp (onlyP ha)).resolve_left nf)
  have lb : D.card ≤ 2 * (D \ F).card := by
    have cap := flat.half_of (UShadow.half ht tn hj) cm dc
    rw [inter_comm] at cap
    have := card_sdiff_add_card_inter D F
    omega
  have cost := (min_block C cm D dn dc).trans (Nat.mul_le_mul_left _ lb)
  have high := (card_le_card incl).trans (hull_bound H st)
  rw [card_union_of_disjoint d] at high
  have step := Nat.mul_le_mul_left (2*m.factorial) high
  rw [mul_add] at step
  rw [← mul_assoc,mul_comm m.factorial 2] at cost
  omega
