import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_adaptive_surplus_prices

Topic: social_choice   Node: 1922cfc7af42

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Applies ejr_prepaid_adaptive in the absence of an integrality gap for the maximum fresh coverage surplus. Only a direct weight certificate is assumed. It permits overlaps of both fresh voters and the seed.

Let n,t,k be positive integers, a natural, S a subset of n voters, D a subset of S and F a family of subsets of S with ta times their cardinalities at least (t+1)n each. Choose P in F. Put natural weights w≤k on S vanishing on D. In every member of F let a times the sum of weights be at most kn. In S require a times their sum at least k times the sum of n times the number of promotions P and a times the number of voters in S outside D and their union. Then those promotions cover a fresh union whose cardinality times a pays n times their number. For every subset J of S outside D and the promotions, one hit is added on J. A list from F containing all promotions can then be chosen so that initial, J and list hits give each demand a voter with at least t+1 total hits. The sum of total hits truncated at t on S and multiplied by a must pay n times the length of this list and a times the combined sizes of D and J.
-/

namespace EJRPrepaid
open Finset EJRThree
set_option maxHeartbeats 1600000
variable {n a t k : ℕ} {S D : Finset (Fin n)} {F P : Finset (Finset (Fin n))}

lemma funded {w : Fin n → ℕ} (ht : 1≤t) (hw : ∀ i ∈ S, w i ≤ k)
    {G : Finset (Fin n)} (gs : G ⊆ S) (size : (t+1)*n ≤ G.card*(t*a))
    (bd : (∑ i ∈ G, w i)*a ≤ k*n) :
    t*k*n ≤ (∑ i ∈ G, (t*k-w i))*a := by
  have e : (∑ i ∈ G, (t*k-w i)) + (∑ i ∈ G, w i) = G.card*(t*k) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ G, t*k := sum_congr rfl (fun i ig => Nat.sub_add_cancel
        ((hw i (gs ig)).trans (Nat.le_mul_of_pos_left _ ht)))
      _ = _ := by rw [sum_const,smul_eq_mul]
  linarith only [congrArg (fun b => b*a) e,bd,Nat.mul_le_mul_left k size]

lemma residual (S D : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    rest S D P ⊆ S := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1

lemma hasHit (i : Fin n) (u : i ∈ P.biUnion id) : 0 < deg P.toList i := by
  obtain ⟨G,g,b⟩ := mem_biUnion.mp u
  have he : G ∈ P.toList.filter (fun U => decide (i ∈ U)) :=
    List.mem_filter.mpr ⟨mem_toList.mpr g,decide_eq_true b⟩
  exact List.length_pos_iff.mpr (fun e => by rw [e] at he; exact List.not_mem_nil he)

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_adaptive_surplus_prices {n a t k : ℕ} {S D : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} (w : Fin n → ℕ)
    (hn : 0<n) (ht : 1≤t) (hk : 0<k) (ds : D ⊆ S) (pf : P ⊆ F)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (hw : ∀ i ∈ S, w i ≤ k) (wd : ∀ i ∈ D, w i=0)
    (cover : k*(P.card*n+(rest S D P).card*a) ≤ (∑ i ∈ S, w i)*a)
    (unit : ∀ G ∈ F, (∑ i ∈ G, w i)*a ≤ k*n) :
    P ⊆ F ∧ afford S D a P ∧ ∀ J ⊆ rest S D P, ∃ L, works S D J F P a t L := by
  let E := S \ rest S D P
  let r := fun i => t * (w i + k*jr E i + k*jr D i)
  have es : E ⊆ S := sdiff_subset
  have q : afford S D a P := by
    have up : ∑ i ∈ S, w i ≤ k*(S \ D).card := by
      rw [← sumJ (show S \ D ⊆ S from sdiff_subset),mul_sum]
      refine sum_le_sum (fun i hi => ?_)
      by_cases d : i ∈ D
      · simp [wd i d]
      simpa [jr,hi,d] using hw i hi
    unfold afford
    apply Nat.le_of_mul_le_mul_left _ hk
    linarith only [cover,Nat.mul_le_mul_right a up]
  refine ejr_prepaid_adaptive (K:=t*k) (M:=P.toList) (c:=fun i => t*k-w i) (r:=r) ?_
    ⟨by positivity,pf,q,fun G g => pf (mem_toList.mp g),fun G g => mem_toList.mpr g,?_,?_,?_⟩
  · intro G g
    refine ⟨(h G g).1,card_pos.mp ?_⟩
    exact Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.succ_pos _) hn).trans_le (h G g).2)
  · intro i hi
    dsimp only
    have wk := hw i hi
    have v := Nat.sub_add_cancel (wk.trans (Nat.le_mul_of_pos_left k ht))
    refine ⟨Nat.sub_le _ _,?_⟩
    by_cases d : i ∈ D
    · have z : i ∉ rest S D P := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 d
      have e : i ∈ E := mem_sdiff.mpr ⟨hi,z⟩
      simp only [r,jr,initial,bonus,if_pos d,if_pos e,if_neg z,wd i d,add_zero,zero_add,
        mul_one,mul_zero,Nat.sub_zero]
      constructor
      · nlinarith
      have l : t+1-(2+deg P.toList i)+1≤t := by omega
      linarith only [Nat.mul_le_mul_left (t*k) l]
    by_cases z : i ∈ rest S D P
    · have e : i ∉ E := fun l => (mem_sdiff.mp l).2 z
      simp only [r,jr,initial,bonus,if_neg d,if_neg e,if_pos z,add_zero,zero_add,
        mul_one,mul_zero]
      constructor
      · nlinarith
      have l : t+1-deg P.toList i-1≤t := by omega
      linarith only [Nat.mul_le_mul_left (t*k-w i) l,congrArg (fun j => t*j) v]
    have e : i ∈ E := mem_sdiff.mpr ⟨hi,z⟩
    have lt : 0 < deg P.toList i := by
      apply hasHit
      by_contra u
      exact z (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,d⟩,u⟩)
    simp only [r,jr,initial,bonus,if_neg d,if_pos e,if_neg z,add_zero,zero_add,
      mul_one,mul_zero,Nat.sub_zero]
    constructor
    · nlinarith [Nat.mul_le_mul_left (t*k) lt]
    have l : t+1-deg P.toList i≤t := by omega
    linarith only [Nat.mul_le_mul_left (t*k-w i) l,congrArg (fun j => t*j) v]
  · have e : E.card+(rest S D P).card=S.card := card_sdiff_add_card_eq_card (residual S D P)
    simp only [r,← mul_sum,sum_add_distrib,sumJ ds,sumJ es,length_toList]
    linarith only [Nat.mul_le_mul_left t cover,congrArg (fun x => t*k*a*x) e]
  intro G g _
  exact EJRPrepaid.funded ht hw (h G g).1 (h G g).2 (unit G g)
