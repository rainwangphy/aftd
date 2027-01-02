import AFTD.Prelude
import AFTD.Kb.Tcs.UlamInsertionVotes

/-!
# ulam_urn_strict_envelope

Topic: combinatorics   Node: 484479ee86c5

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/strict-urn.md. The auxiliary statement is not asserted by those papers.

Let I be a finite type with an arbitrary edge relation. Fix real 0≤c≤1 and real functions w,p,a on I with 0<pᵢ≤1 and 0≤aᵢ≤1. On every edge ij require pᵢ+pⱼ+c≤1 and aᵢaⱼ ≤ pᵢpⱼ(1−aᵢ)(1−aⱼ)/((1−pᵢ)(1−pⱼ)). Put uᵢ=UBallot.turn pᵢ aᵢ, namely (aᵢ−pᵢ)/(1−pᵢ) for pᵢ<aᵢ and (pᵢ−aᵢ)/pᵢ otherwise. Then one can choose gᵢ from 0,1,pᵢ at every index, with gᵢ=1 forcing gⱼ=0 on every edge ij, such that the sum of wᵢgᵢ is at least the sum of wᵢ times (aᵢ+(c/2)|aᵢ−pᵢ|(1−uᵢ)).
-/

open Finset UBallot
open scoped Classical BigOperators

namespace UStrictUrn
set_option maxHeartbeats 550000

noncomputable def shift (c p a : ℝ) : ℝ :=
  let u := turn p a
  u + if p < a then c/2*u*(1-u) else -(c/2*u*(1-u))

lemma rangeShift {p a c : ℝ} (hc : 0 ≤ c) (uc : c ≤ 1)
    (hp : 0 < p) (pl : p ≤ 1) (ha : 0 ≤ a) (al : a ≤ 1) :
    0 ≤ shift c p a ∧ shift c p a ≤ 1 := by
  let u := turn p a
  obtain ⟨h,k,_⟩ := basic hp pl ha al
  change 0 ≤ u at h
  change u ≤ 1 at k
  have cu : 0 ≤ c/2*u := mul_nonneg (by linarith) h
  have cu' : c/2*u ≤ 1 := mul_le_one₀ (by linarith) h k
  have cl' : c/2*(1-u) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
  have uo := mul_nonneg cu (sub_nonneg.mpr k)
  have upper := mul_le_mul_of_nonneg_right cu' (sub_nonneg.mpr k)
  have lower := mul_le_mul_of_nonneg_right cl' h
  change 0 ≤ u + (if p < a then c/2*u*(1-u) else -(c/2*u*(1-u))) ∧
    u + (if p < a then c/2*u*(1-u) else -(c/2*u*(1-u))) ≤ 1
  split <;> constructor <;> linarith only [uo,upper,lower,h,k]

lemma charges {p q a b c : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (cap : p+q+c ≤ 1) (ha : 0 ≤ a) (al : a ≤ 1) (hb : 0 ≤ b) (bl : b ≤ 1)
    (od : a*b ≤ (p*q/((1-p)*(1-q)))*(1-a)*(1-b)) (pa : p < a) :
    b < q ∧ shift c p a ≤ shift c q b := by
  have pl : p < 1 := by linarith
  have ql : q < 1 := by linarith
  obtain ⟨bq,uv⟩ := charge hp pl hq (by linarith) hb od pa
  refine ⟨bq,?_⟩
  let u := turn p a
  let v := turn q b
  obtain ⟨u0,u1,ap⟩ := basic hp pl.le ha al
  obtain ⟨v0,v1,bp⟩ := basic hq ql.le hb bl
  rw [changeTo,if_pos pa] at ap
  rw [changeTo,if_neg bq.not_gt] at bp
  change p + u*(1-p) = a at ap
  change q + v*(0-q) = b at bp
  change u ≤ v at uv
  change 0 ≤ u at u0
  change u ≤ 1 at u1
  change 0 ≤ v at v0
  change v ≤ 1 at v1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀
    (mul_pos (sub_pos.mpr pl) (sub_pos.mpr ql)),← ap,← bp] at od
  have key : (1-p-q)*u*(1-v) ≤ p*(v-u) := by
    apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr pl) hq)
    linarith only [od]
  have small : c*u*(1-v) ≤ p*(v-u) := by
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c ≤ 1-p-q by linarith) u0) (sub_nonneg.mpr v1)) key
  have h1 : c*u*(1-u) ≤ v-u := by
    have upper : c*u ≤ 1-p := by
      exact (mul_le_of_le_one_right hc u1).trans (by linarith)
    linarith only [small,mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr uv)]
  have h2 : c*v*(1-v) ≤ v-u := by
    have upper : c*(1-v) ≤ 1-p := by
      exact (mul_le_of_le_one_right hc (show 1-v ≤ 1 by linarith)).trans (by linarith)
    linarith only [small,mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr uv)]
  simp only [shift,if_pos pa,if_neg bq.not_gt]
  change u + c/2*u*(1-u) ≤ v + -(c/2*v*(1-v))
  linarith only [h1,h2]
lemma account {p a c : ℝ} (hp : 0 < p) (pl : p ≤ 1) (ha : 0 ≤ a) (al : a ≤ 1) :
    a + c/2 * |a-p| * (1-turn p a) =
      shift c p a * (changeTo p a - p) + p := by
  have e := (basic hp pl ha al).2.2
  unfold shift
  by_cases pa : p < a
  · rw [changeTo,if_pos pa] at e
    simp only [abs_of_pos (sub_pos.mpr pa),if_pos pa,changeTo]
    linear_combination (-(1+c/2*(1-turn p a))) * e
  · rw [changeTo,if_neg pa] at e
    simp only [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt pa)),if_neg pa,changeTo]
    linear_combination (-(1-c/2*(1-turn p a))) * e
end UStrictUrn

theorem ulam_urn_strict_envelope {I : Type} [Fintype I] (edge : I → I → Prop)
    (c : ℝ) (hc : 0 ≤ c) (uc : c ≤ 1) (w p a : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (cap : ∀ i j, edge i j → p i + p j + c ≤ 1)
    (od : ∀ i j, edge i j → a i * a j ≤
      (p i*p j/((1-p i)*(1-p j)))*(1-a i)*(1-a j)) :
    ∃ g : I → ℝ, (∀ i, g i = 0 ∨ g i = 1 ∨ g i = p i) ∧
      (∀ i j, edge i j → g i = 1 → g j = 0) ∧
      (∑ i, w i * (a i + c/2 * |a i - p i| * (1 - turn (p i) (a i)))) ≤
        ∑ i, w i * g i := by
  let d (i : I) := UStrictUrn.shift c (p i) (a i)
  let z (i : I) := w i * (changeTo (p i) (a i) - p i)
  obtain ⟨t,_,_,pay⟩ := layer d z (fun i =>
    UStrictUrn.rangeShift hc uc (hp i).1 (hp i).2 (ha i).1 (ha i).2)
  let g (i) := if t < d i then changeTo (p i) (a i) else p i
  refine ⟨g,?_,?_,?_⟩
  · intro i
    unfold g changeTo
    split_ifs <;> simp
  · intro i j ij yes
    have pl : p i < 1 := by linarith only [cap i j ij,(hp j).1,hc]
    have hit : t < d i := by
      by_contra h
      rw [show g i = p i from if_neg h] at yes
      exact pl.ne yes
    have pa : p i < a i := by
      by_contra h
      simp [g,hit,changeTo,h] at yes
    obtain ⟨l,k⟩ := UStrictUrn.charges hc (hp i).1 (hp j).1 (cap i j ij)
      (ha i).1 (ha i).2 (ha j).1 (ha j).2 (od i j ij) pa
    have forced : t < d j := hit.trans_le k
    simp [g,forced,changeTo,l.not_gt]
  · have l (i : I) : w i * (a i + c/2 * |a i - p i| * (1 - turn (p i) (a i))) =
        d i * z i + w i * p i := by
      rw [UStrictUrn.account (hp i).1 (hp i).2 (ha i).1 (ha i).2]
      unfold z d
      ring
    have r (i : I) : w i * g i = (if t < d i then z i else 0) + w i * p i := by
      unfold g z
      split <;> ring
    simp_rw [l,r]
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add pay le_rfl
