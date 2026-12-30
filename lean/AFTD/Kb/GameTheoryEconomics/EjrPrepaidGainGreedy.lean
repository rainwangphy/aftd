import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainMany
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainFew
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_greedy

Topic: social_choice   Node: 97d1169228c3

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

If every demand avoiding the seeds of K meets more than 2/t of its fresh voters and K can be promoted, a zero-price completion can retain its seed count as surplus.
-/

namespace EJRBoost
open Finset EJRPrepaid EJRThree
variable {n a t : ℕ} {S D K W : Finset (Fin n)} {L : Blocks n}

/-- A continuation has fewer than t purchases if each one uses more
than a 1/t share of the two remaining hits on the marked fresh voters. -/
lemma greedy_short (ht : 0 < t) (ws : W ⊆ S)
    (cap : ∀ i ∈ W, deg L i ≤ 2)
    (heavy : ∀ G ∈ L, G ⊆ S ∧ 2 * W.card < t * (G ∩ W).card) :
    L.length < t := by
  have lo := priceSum (S := S) (a := t) L (jr W) (2 * W.card + 1) (by
    intro G g
    obtain ⟨gs, hg⟩ := heavy G g
    refine ⟨gs, ?_⟩
    have eq : G.filter (fun i => i ∈ W) = G ∩ W := by ext i; simp
    unfold jr
    rw [← sum_filter, eq, sum_const, smul_eq_mul, mul_one, mul_comm (G ∩ W).card t]
    exact hg)
  have hi : (∑ i ∈ S, jr W i * deg L i) ≤ 2 * W.card := by
    calc
      _ ≤ ∑ i ∈ S, 2 * jr W i := by
        refine sum_le_sum fun i _ => ?_
        by_cases iw : i ∈ W
        · simpa [jr, iw] using cap i iw
        · simp [jr, iw]
      _ = _ := by rw [← mul_sum, sumJ ws]
  by_contra! ge
  have bad := ((Nat.mul_le_mul_right (2 * W.card + 1) ge).trans lo).trans
    (Nat.mul_le_mul_right t hi)
  linarith only [ht, bad]

/-- The first t−1 purchases fill the marked seeds.  At most one hit
per marked fresh voter is lost, and none if the continuation has length ≤ 1. -/
lemma greedy_local (ht : 4 ≤ t) (short : L.length < t) (i : Fin n)
    (cap : deg L i ≤ t+1-initial D (copies [K] (t-1)) i) :
    (t-1) * jr K i + deg L i ≤
      net D {K} (copies [K] (t-1) ++ L) t i +
        (if 2 ≤ L.length then jr (K \ D) i else 0) := by
  have le : deg L i ≤ L.length := List.length_filter_le _ _
  by_cases ik : i ∈ K <;> by_cases idm : i ∈ D <;> by_cases hl : 2 ≤ L.length <;>
    simp [net, initial, plus, often, more, EJRThree.nil, bonus, jr, rest, ik, idm, hl] at cap ⊢ <;>
    omega

lemma greedy_payment (ht : 4 ≤ t) (ks : K ⊆ S)
    (hk : (t+1)*n ≤ K.card*(t*a)) (hw : n ≤ a*(K \ D).card)
    (short : L.length < t) (validL : claim S a t L)
    (cap : ∀ i ∈ S, deg L i ≤ t+1-initial D (copies [K] (t-1)) i) :
    n * (copies [K] (t-1) ++ L).length + a * (K ∩ D).card ≤
      a * ∑ i ∈ S, net D {K} (copies [K] (t-1) ++ L) t i := by
  let u := if 2 ≤ L.length then (K \ D).card else 0
  have ws : K \ D ⊆ S := sdiff_subset.trans ks
  have collect : (t-1) * K.card + (∑ i ∈ S, deg L i) ≤
      (∑ i ∈ S, net D {K} (copies [K] (t-1) ++ L) t i) + u := by
    have all := sum_le_sum (s := S) (fun i hi => greedy_local ht short i (cap i hi))
    by_cases hl : 2 ≤ L.length
    · simpa only [u, if_pos hl, sum_add_distrib, ← mul_sum, sumJ ks, sumJ ws] using all
    · simpa only [u, if_neg hl, sum_add_distrib, ← mul_sum, sumJ ks, sum_const_zero] using all
  have mark : (t+1)*n ≤ t*a*((K \ D).card + (K ∩ D).card) := by
    rw [card_sdiff_add_card_inter, mul_comm (t*a)]
    exact hk
  have mass : L.length*(t+1)*n ≤ t*a*(∑ i ∈ S, deg L i) := by
    unfold claim at validL
    rw [mul_comm L.length, mul_right_comm t a]
    exact validL
  have pay : n*(t-1+L.length) + a*((K ∩ D).card+u) ≤
      a*((t-1)*((K \ D).card+(K ∩ D).card)+(∑ i ∈ S, deg L i)) := by
    by_cases hl : 2 ≤ L.length
    · exact ejr_prepaid_gain_many ht mark hw mass hl (by simp [u, hl])
    · exact ejr_prepaid_gain_few ht mark hw mass (by omega) (by simp [u, hl])
  rw [card_sdiff_add_card_inter, mul_add a (K ∩ D).card u, ← add_assoc] at pay
  rw [List.length_append, EJRThree.long, List.length_singleton, mul_one]
  have total := pay.trans (Nat.mul_le_mul_left a collect)
  rw [mul_add a _ u] at total
  exact Nat.le_of_add_le_add_right total

end EJRBoost

open Finset EJRPrepaid EJRThree

theorem ejr_prepaid_gain_greedy {n a t : ℕ} {S D K : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0 < n) (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (b : K ∈ F)
    (hw : n ≤ a*(K \ D).card)
    (hi : ∀ G ∈ F, Disjoint G (K ∩ D) → 2*(K \ D).card < t*(G ∩ (K \ D)).card) :
    EJRBoost.surplus S D F a t (K ∩ D).card := by
  have ks := (h K b).1
  have good : ∀ G ∈ F, G ⊆ S ∧ G.Nonempty := by
    intro G hg
    refine ⟨(h G hg).1, card_pos.mp ?_⟩
    have pos := (Nat.mul_pos (Nat.succ_pos t) hn).trans_le (h G hg).2
    by_contra! z
    have zg : G.card = 0 := by omega
    simp [zg] at pos
  let M := copies [K] (t-1)
  obtain ⟨L, insideL, before, cap, meet⟩ := walk good t (initial D M)
  have short : L.length < t := by
    refine EJRBoost.greedy_short (S := S) (W := K \ D) (by omega) (sdiff_subset.trans ks) ?_ ?_
    · intro i iw
      obtain ⟨ik, idm⟩ := mem_sdiff.mp iw
      have bd := cap i (ks ik)
      simp [initial, M, often, more, EJRThree.nil, bonus, ik, idm] at bd
      omega
    intro G hg
    have gf := insideL G hg
    refine ⟨(h G gf).1, hi G gf (disjoint_left.mpr ?_)⟩
    intro i ig iseed
    obtain ⟨ik, idm⟩ := mem_inter.mp iseed
    have bd := before G hg i ig
    simp [initial, M, often, more, EJRThree.nil, bonus, ik, idm] at bd
    omega
  refine ⟨{K}, M ++ L, singleton_subset_iff.mpr b, ejr_boost_afford ks hw, ?_, ?_, ?_, ?_⟩
  · intro G hg
    rcases List.mem_append.mp hg with hm | hl
    · have eq : G = K := List.mem_singleton.mp ((EJRThree.mem [K] (t-1) G).mp hm).2
      exact eq.symm ▸ b
    · exact insideL G hl
  · intro G hg
    have eq : G = K := mem_singleton.mp hg
    exact List.mem_append.mpr (.inl ((EJRThree.mem [K] (t-1) G).mpr
      ⟨by omega, List.mem_singleton.mpr eq⟩))
  · intro G hg
    obtain ⟨i, ig, hi'⟩ := meet G hg
    exact ⟨i, ig, by simpa only [initial, plus, add_assoc] using hi'⟩
  exact EJRBoost.greedy_payment ht ks (h K b).2 hw short (valid h insideL) cap
