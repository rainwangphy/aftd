import AFTD.Prelude

/-!
# carousel_sample_density_sum

Topic: combinatorics   Node: 2aa62cd3d5f3

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

For a uniform family of r-sets the sum of its densities in all one-vertex deletions of a set of order greater than r is the original density times the order.
-/

namespace CrSample
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {r m b t : ℕ}

noncomputable def density (F : Finset (Finset V)) (r : ℕ) (U : Finset V) : ℝ :=
  ((F.filter (· ⊆ U)).card : ℝ) / (U.card.choose r : ℝ)

theorem sum_deletions (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = r) (U : Finset V) :
    ∑ v ∈ U, (F.filter (· ⊆ U.erase v)).card =
      (U.card - r) * (F.filter (· ⊆ U)).card := by
  have cut (v : V) :
      F.filter (· ⊆ U.erase v) = (F.filter (· ⊆ U)).filter (fun X => v ∉ X) := by
    ext X
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,sub⟩
      exact ⟨⟨hx,sub.trans (erase_subset v U)⟩,fun hv => notMem_erase v U (sub hv)⟩
    · rintro ⟨⟨hx,sub⟩,nv⟩
      exact ⟨hx,fun _ hy => mem_erase.mpr ⟨ne_of_mem_of_not_mem hy nv,sub hy⟩⟩
  have term (X) (hX : X ∈ F.filter (· ⊆ U)) :
      (∑ v ∈ U, if v ∉ X then 1 else 0 : ℕ) = U.card - r := by
    obtain ⟨hx,sub⟩ := mem_filter.mp hX
    rw [sum_boole,Nat.cast_id,← sdiff_eq_filter,card_sdiff_of_subset sub,hf X hx]
  have count (v : V) : (F.filter (· ⊆ U.erase v)).card =
      ∑ X ∈ F.filter (· ⊆ U), if v ∉ X then (1:ℕ) else 0 := by
    rw [cut,sum_boole,Nat.cast_id]
  simp_rw [count]
  rw [sum_comm,sum_const_nat term,mul_comm]

theorem sum_density (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = r) (hr : r < U.card) :
    ∑ v ∈ U, density F r (U.erase v) = (U.card : ℝ) * density F r U := by
  have d := Nat.choose_mul_succ_eq (U.card-1) r
  rw [show U.card-1+1 = U.card by omega] at d
  have h : ((U.card-1).choose r : ℝ) * (U.card : ℝ) =
      (U.card.choose r : ℝ) * ((U.card-r : ℕ) : ℝ) := by exact_mod_cast d
  have eq (v) (hv : v ∈ U) : density F r (U.erase v) =
      ((F.filter (· ⊆ U.erase v)).card : ℝ) / ((U.card-1).choose r : ℝ) := by
    rw [density,card_erase_of_mem hv]
  have ha : (0 : ℝ) < (U.card-1).choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : (0 : ℝ) < U.card.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr.le)
  rw [sum_congr rfl eq,← sum_div,← Nat.cast_sum,sum_deletions F hf,Nat.cast_mul,density,
    ← mul_div_assoc,div_eq_div_iff ha.ne' hb.ne']
  linarith only [congrArg (fun x : ℝ => x * ((F.filter (· ⊆ U)).card : ℝ)) h]

theorem select (F G Q : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m)
    (hg : ∀ X ∈ G, X.card = b) (hq : ∀ X ∈ Q, X.card = 4)
    (a c e : ℝ) (hm : m ≤ t) (hb : b ≤ t) (h4 : 4 ≤ t) (ht : t ≤ U.card) :
    ∃ W ⊆ U, W.card = t ∧
      a * density F m W + c * density G b W + e * density Q 4 W ≤
      a * density F m U + c * density G b U + e * density Q 4 U := by
  let P (W : Finset V) := a * density F m W + c * density G b W + e * density Q 4 W
  induction n : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hn : U.card = t
    · exact ⟨U,Subset.rfl,hn,le_rfl⟩
    have avg : (∑ v ∈ U, P (U.erase v)) = ∑ _v ∈ U, P U := by
      rw [sum_const,nsmul_eq_mul]
      dsimp only [P]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
        sum_density F hf (by omega : m < U.card),sum_density G hg (by omega : b < U.card),
        sum_density Q hq (by omega : 4 < U.card)]
      ring
    obtain ⟨v,hv,le⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < U.card)) avg.le
    have cv := card_erase_add_one hv
    obtain ⟨W,hw,ww,lw⟩ := ih (U.erase v).card (by omega) (U := U.erase v) (by omega) rfl
    exact ⟨W,hw.trans (erase_subset _ _),ww,lw.trans le⟩

theorem exclude_sparse (F G Q : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m)
    (hg : ∀ X ∈ G, X.card = b) (hq : ∀ X ∈ Q, X.card = 4)
    (hm : m ≤ t) (hb : b ≤ t) (h4 : 4 ≤ t) (ht : t ≤ U.card)
    {L ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hF : L - ε*δ/16 ≤ density F m U)
    (hG : (t.choose b : ℝ) * density G b U ≤ ε/8)
    (hQ : density Q 4 U ≤ 1/2 - ε)
    (hmax : ∀ W ⊆ U, W.card = t → density F m W ≤ L + ε*δ/16) :
    ∃ W ⊆ U, W.card = t ∧ (∀ X ∈ G, ¬ X ⊆ W) ∧
      L - δ ≤ density F m W ∧ density Q 4 W ≤ 1/2 - ε/2 := by
  obtain ⟨W,hw,wt,s⟩ := select F G Q hf hg hq (-2) (δ * (t.choose b : ℝ)) δ hm hb h4 ht
  have hg' : (t.choose b : ℝ) * density G b W = ((G.filter (· ⊆ W)).card : ℝ) := by
    have pos : (0 : ℝ) < t.choose b := Nat.cast_pos.mpr (Nat.choose_pos hb)
    rw [density,wt,mul_div_cancel₀ _ pos.ne']
  rw [mul_assoc δ (t.choose b : ℝ),hg'] at s
  have avg : 2 * (L - density F m W) + δ * ((G.filter (· ⊆ W)).card : ℝ) +
      δ * density Q 4 W ≤ δ * (1/2 - 3*ε/4) := by
    linarith only [s,hF,mul_le_mul_of_nonneg_left hG hd.le,mul_le_mul_of_nonneg_left hQ hd.le]
  have bound : ((G.filter (· ⊆ W)).card : ℝ) + density Q 4 W ≤ 1/2 - ε/2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [avg,hmax W hw wt,mul_pos he hd]
  have qn : 0 ≤ density Q 4 W := by unfold density; positivity
  have gn : 0 ≤ ((G.filter (· ⊆ W)).card : ℝ) := Nat.cast_nonneg _
  refine ⟨W,hw,wt,?_,?_,by linarith only [bound,gn]⟩
  · intro X hx sub
    have p : 1 ≤ (G.filter (· ⊆ W)).card := card_pos.mpr ⟨X,mem_filter.mpr ⟨hx,sub⟩⟩
    have : (1 : ℝ) ≤ (G.filter (· ⊆ W)).card := by exact_mod_cast p
    linarith only [this,qn,bound,he]
  · have := mul_le_mul_of_nonneg_right he' hd.le
    linarith only [hF,avg,mul_nonneg hd.le qn,mul_nonneg hd.le gn,mul_pos he hd,hd,this]

end CrSample

theorem carousel_sample_density_sum {V : Type} [DecidableEq V] {U : Finset V} {r : ℕ}
    (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = r) (hr : r < U.card) :
    (∑ v ∈ U, CrSample.density F r (U.erase v)) = (U.card : ℝ) * CrSample.density F r U := by
  exact CrSample.sum_density F hf hr
