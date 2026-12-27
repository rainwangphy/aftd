import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhAuction
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_sixth_iid_auction

Topic: fair_division   Node: 76f66f2e0c91

Provenance: helper lemma. OP-4106, IN-3050. Direction 3 of the subadditive_one_sixth_mms campaign. Uses the AFTD charge auction of mms_seventh_auction.

On nonempty finite goods, n positive, take nonnegative antitone charges for n players. Set c = n minus 7/8. For each player, positive multiplier l, bid cap and finite law of nonnegative integer rival bid vectors up to that cap, allow a finite mixture of targets D and sample counts k chosen knowing the law and l. Bid one above the coordinatewise maximum of k independent draws on D, zero outside, with empty maximum zero. Win by strict inequality against an independent further draw. Suppose the mean charge plus l times the difference between c times the mean sum of the maxima on D and the mean total rival bid is at most one. Then disjoint bundles with total charge at most n exist.
-/

set_option maxHeartbeats 1200000
namespace MmsIid
open Finset MmsBids MmsSeventhAuction
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {M : ℕ}

def raiseBid (Y : ι → α → Fin (M+1)) (D : Finset α) {k : ℕ} (z : Fin k → ι) :=
  bid D (Fin.cons (fun _ => 0) (fun j => Y (z j)) : Fin (k+1) → α → Fin (M+1))

omit [Fintype ι] in
lemma exact_cost (Y : ι → α → Fin (M+1)) (D : Finset α) {k : ℕ} (z : Fin k → ι) :
    cost (raiseBid Y D z) = (D.card : ℝ) +
      ∑ e ∈ D, ((univ.sup fun j => (Y (z j) e).val : ℕ) : ℝ) := by
  have eq := sum_subset (f := fun e => ((raiseBid Y D z e).val : ℝ)) (subset_univ D)
    (fun e _ h => by simp [raiseBid, bid, h])
  unfold cost
  rw [← eq, show (D.card : ℝ) = ∑ _e ∈ D, (1:ℝ) by simp, ← sum_add_distrib]
  exact sum_congr rfl fun e h => by simp [raiseBid, bid, h, add_comm]

noncomputable def score (f : Finset α → ℝ) (l c : ℝ) (q : ι → ℝ)
    (Y : ι → α → Fin (M+1)) (D : Finset α) (k : ℕ) : ℝ :=
  (∑ z : Fin k → ι, (∏ j, q (z j)) *
    ∑ a, payment f l c (raiseBid Y D z) (Y a) * q a) - l*c*D.card

def Offer (f : Finset α → ℝ) (l c : ℝ) (q : ι → ℝ) (Y : ι → α → Fin (M+1)) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℝ) (D : Fin r → Finset α) (k : Fin r → ℕ),
    (∀ j, 0 ≤ t j) ∧ (∑ j, t j) = 1 ∧
    ∑ j, t j * score f l c q Y (D j) (k j) ≤ 1

lemma extract (f : Finset α → ℝ) (l c : ℝ) (hc : 0 ≤ l*c) (q : ι → ℝ)
    (q0 : ∀ a, 0 ≤ q a) (q1 : ∑ a, q a = 1) (Y : ι → α → Fin (M+1))
    (h : Offer f l c q Y) :
    ∃ x, ∑ a, payment f l c x (Y a) * q a ≤ 1 + l*c*Fintype.card α := by
  classical
  obtain ⟨r,t,D,k,t0,t1,good⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, score f l c q Y (D i) (k i) ≤ 1 := by
    by_contra! bad
    have ht : ∃ j, 0 < t j := by
      by_contra! h
      have a := sum_nonpos (s := univ) fun j _ => h j
      rw [t1] at a
      norm_num at a
    obtain ⟨j,hj⟩ := ht
    have lt : ∑ i, t i < ∑ i, t i * score f l c q Y (D i) (k i) :=
      sum_lt_sum (fun i _ => le_mul_of_one_le_right (t0 i) (bad i).le)
        ⟨j,mem_univ _,lt_mul_of_one_lt_right hj (bad j)⟩
    rw [t1] at lt
    exact (not_lt_of_ge good) lt
  unfold score at hi
  have bound := sub_le_iff_le_add.mp hi
  obtain ⟨z,hz⟩ := pick (fun _ : Fin (k i) => q) (fun _ => q0) (fun _ => q1)
    (fun z => ∑ a, payment f l c (raiseBid Y (D i) z) (Y a) * q a) _ bound
  exact ⟨_, hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_le_univ (D i)) hc))⟩
end MmsIid

theorem mms_sixth_iid_auction {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (hn : 0 < n) (f : Fin n → Finset α → ℝ)
    (nn : ∀ i S, 0 ≤ f i S) (anti : ∀ i, Antitone (f i))
    (offers : ∀ i (l : ℝ), 0 < l → ∀ (M : ℕ) (ι : Type) [Fintype ι]
      (q : ι → ℝ) (Y : ι → α → Fin (M+1)), (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      MmsIid.Offer (f i) l ((n:ℝ)-7/8) q Y) :
    ∃ S : Fin n → Finset α, (Pairwise fun i j => Disjoint (S i) (S j)) ∧ ∑ i, f i (S i) ≤ n := open Finset MmsSeventhAuction MmsBids in by
  classical
  let c := (n:ℝ)-7/8
  have hc : 0 < c := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold c
    linarith
  let total (S : Fin n → Finset α) : ℝ := ∑ i, f i (S i)
  let valid (S : Fin n → Finset α) := Pairwise fun i j => Disjoint (S i) (S j)
  obtain ⟨S,hS,least⟩ := exists_min_image (univ.filter valid) total
    ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => disjoint_empty_left _⟩⟩
  refine ⟨S,(mem_filter.mp hS).2,?_⟩
  change total S ≤ n
  by_contra! gt
  let d := (n:ℝ) * (1+c*Fintype.card α)
  have hd : 0 < d := by unfold d; positivity
  let l := (total S - n) / (d+d)
  have hl : 0 < l := div_pos (sub_pos.mpr gt) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ i, f i ∅) * 8 / l)
  have cap : (∑ i, f i ∅) ≤ l*M/8 := by
    linarith only [(div_lt_iff₀ hl).mp hM]
  obtain ⟨x,hx⟩ := combine (L := M) f l c hl fun i q q0 q1 =>
    MmsIid.extract _ l c (mul_pos hl hc).le q q0 q1 id (offers i l hl M _ q id q0 q1)
  have pair : valid (share x) := by
    intro i j ne
    refine disjoint_left.mpr fun e hi hj => ?_
    exact ((mem_filter.mp hi).2 j ne.symm).asymm ((mem_filter.mp hj).2 i ne)
  have bound := (least _ (mem_filter.mpr ⟨mem_univ _,pair⟩)).trans
    ((charge_le f nn anti l hl cap x).trans hx)
  have eq : l*(d+d) = total S - n := div_mul_cancel₀ _ (by positivity)
  unfold d at eq
  linarith only [eq,bound,gt]
