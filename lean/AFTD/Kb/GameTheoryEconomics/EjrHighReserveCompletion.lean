import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrCompletionFromPooledReserve

/-!
# ejr_high_reserve_completion

Topic: social_choice   Node: 84b54205b00f

Provenance: helper lemma. OP-22, IN-3090. Sufficient condition for the late set in ejr_high_after_early_jr. Adapts the descending payment of ejr_completion_from_pooled_reserve, related to arXiv:2302.01989 Proposition 7, to preserve the lower-level reserves while paying high claims.

Let n be positive. For a profile A, voter subset S and current committee W, suppose voters in S have rational credits q with total at most b|S|−n|W|. For each voter with v hits the credit covers b−va if (v+1)a≤b and is nonnegative otherwise. For every unmet b-cohesive group in S at a level r with ra>b the sum of credits divided by the individual deficits r−v is at least n. Then W extends to a V meeting all these high claims with n|V| plus the sum of the same minimum credits at V at most b|S|.
-/

namespace EJRBalance
open Finset
variable {n m a b : ℕ}

private def reserve (a b v : ℕ) := if b < (v+1)*a then 0 else b-v*a

private def paid (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (W : Finset (Fin m)) (q : Fin n → ℚ) :=
  (∀ i ∈ S, (reserve a b (A i ∩ W).card : ℚ) ≤ q i) ∧
  W.card*(n : ℚ) + ∑ i ∈ S, q i ≤ S.card*(b : ℚ) ∧
  ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
    (∀ i ∈ G, (A i ∩ W).card < r) →
    (n : ℚ) ≤ ∑ i ∈ G, q i / ((r-(A i ∩ W).card : ℕ) : ℚ)

private lemma anti {x y a b : ℕ} (h : x ≤ y) :
    reserve a b y ≤ reserve a b x := by
  have hmul := Nat.mul_le_mul_right a h
  have hs := Nat.mul_le_mul_right a (show x+1 ≤ y+1 by omega)
  unfold reserve
  split_ifs <;> omega

private lemma retain {x l a b : ℕ} {q : ℚ}
    (high : b < l*a) (low : x < l) (ready : (reserve a b x : ℚ) ≤ q) :
    (reserve a b (x+1) : ℚ) ≤ q - q / ((l-x : ℕ) : ℚ) := by
  have nn : 0 ≤ q := le_trans (by positivity) ready
  have hl : (1 : ℚ) ≤ ((l-x : ℕ) : ℚ) := by
    exact_mod_cast (show 1 ≤ l-x by omega)
  by_cases tight : b < (x+1+1)*a
  · rw [reserve, if_pos tight, Nat.cast_zero]
    exact sub_nonneg.mpr (div_le_self nn hl)
  have lo : (x+1)*a ≤ b := by
    rw [add_mul (x+1),one_mul] at tight
    omega
  have v : x*a ≤ b := by rw [add_mul,one_mul] at lo; omega
  rw [reserve, if_neg (not_lt.mpr lo)] at ready
  rw [reserve, if_neg tight]
  let u : ℚ := ((b-x*a : ℕ) : ℚ)
  let d : ℚ := ((l-x : ℕ) : ℚ)
  have hd : 1 ≤ d := hl
  have cap : u ≤ a*d := by
    dsimp [u,d]
    exact_mod_cast (show b-x*a ≤ a*(l-x) by rw [Nat.mul_comm a, Nat.sub_mul]; omega)
  have eq : ((b-(x+1)*a : ℕ) : ℚ) = u - a := by
    unfold u
    rw [Nat.cast_sub lo,Nat.cast_sub v,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    ring
  have small : u/d ≤ a := (div_le_iff₀ (by linarith : 0 < d)).mpr cap
  have diff := div_le_self (sub_nonneg.mpr (show u ≤ q from ready)) hd
  rw [sub_div] at diff
  rw [eq]
  change u - a ≤ q - q / d
  linarith only [small,diff]

set_option maxHeartbeats 1800000 in
private theorem extend (A : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) (hn : 0 < n) (W : Finset (Fin m)) (q : Fin n → ℚ)
    (pay : paid A a b S W q) :
    ∃ V : Finset (Fin m), W ⊆ V ∧
      V.card*n + (∑ i ∈ S, reserve a b (A i ∩ V).card) ≤ S.card*b ∧
      ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        ∃ i ∈ G, r ≤ (A i ∩ V).card := by
  classical
  suffices grow : ∀ j : ℕ, ∀ W : Finset (Fin m), ∀ q : Fin n → ℚ,
      m ≤ W.card + j → paid A a b S W q →
      ∃ V : Finset (Fin m), W ⊆ V ∧
      V.card*n + (∑ i ∈ S, reserve a b (A i ∩ V).card) ≤ S.card*b ∧
      ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        ∃ i ∈ G, r ≤ (A i ∩ V).card by
    exact grow m W q (by omega) pay
  clear W q pay
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro W q room pay
    obtain ⟨ready,budget,rate⟩ := pay
    have nn (i) (hi : i ∈ S) : 0 ≤ q i := le_trans (by positivity) (ready i hi)
    let Active := fun (l : ℕ) (G : Finset (Fin n)) =>
      b < l*a ∧ G ⊆ S ∧ is_ejr_cohesive_group A b l G ∧ ∀ i ∈ G, (A i ∩ W).card < l
    let levels := (range (m+1)).filter fun l => ∃ G, Active l G
    have inL (l) (G) (a : Active l G) : l ∈ levels := by
      have le := a.2.2.1.2.trans (card_le_univ _)
      rw [Fintype.card_fin] at le
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),G,a⟩
    by_cases h : levels.Nonempty
    · let l := levels.max' h
      obtain ⟨G,high,gs,co,low⟩ : ∃ G, Active l G := (mem_filter.mp (max'_mem levels h)).2
      have one : 1 ≤ l := by by_contra! hzero; rw [show l = 0 by omega, zero_mul] at high; omega
      have hg : G.Nonempty := card_pos.mp (by
        have := lt_of_lt_of_le (Nat.mul_pos one hn) co.1
        by_contra! bad
        simp [show G.card = 0 by omega] at this)
      have pick : ∃ c, c ∉ W ∧ ∀ i ∈ G, c ∈ A i := by
        by_contra! no
        obtain ⟨i,hi⟩ := hg
        apply (low i hi).not_ge
        refine co.2.trans (card_le_card ?_)
        intro c hc
        have a := (mem_filter.mp hc).2
        refine mem_inter.mpr ⟨a i hi,?_⟩
        by_contra miss
        obtain ⟨j,hj,notin⟩ := no c miss
        exact notin (a j hj)
      obtain ⟨c,miss,all⟩ := pick
      let price (i : Fin n) := if i ∈ G then q i / ((l - (A i ∩ W).card : ℕ) : ℚ) else 0
      let next (i : Fin n) := q i - price i
      have step (i) (g : i ∈ G) : (A i ∩ insert c W).card = (A i ∩ W).card+1 := by
        rw [inter_insert_of_mem (all i g),card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
      have bound : W.card < m := by
        have := card_le_univ (insert c W)
        rw [card_insert_of_notMem miss,Fintype.card_fin] at this
        omega
      have pos : 0 < j := by omega
      have big : m ≤ (insert c W).card + (j-1) := by
        rw [card_insert_of_notMem miss]
        omega
      obtain ⟨V,hV,paidV,ok⟩ := ih (j-1) (by omega) (insert c W) next big (by
        refine ⟨?_,?_,?_⟩
        · intro i hi
          unfold next price
          by_cases g : i ∈ G
          · rw [if_pos g, step i g]
            exact retain high (low i g) (ready i hi)
          · rw [if_neg g, sub_zero]
            refine le_trans ?_ (ready i hi)
            exact_mod_cast anti (a:=a) (b:=b)
              (card_le_card (inter_subset_inter_left (s:=A i) (subset_insert c W)))
        · have payment : (n : ℚ) ≤ ∑ i ∈ S, price i := by
            unfold price
            rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr gs]
            exact rate l high G gs co low
          unfold next
          rw [sum_sub_distrib,card_insert_of_notMem miss,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
          linarith only [payment,budget]
        · intro r hr H hs hco hlow
          have old (j) (hj : j ∈ H) : (A j ∩ W).card < r :=
            lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (hlow j hj)
          have rl : r ≤ l := le_max' levels r (inL r H ⟨hr,hs,hco,old⟩)
          apply (rate r hr H hs hco old).trans
          apply sum_le_sum
          intro i hi
          let x := (A i ∩ W).card
          let y := (A i ∩ insert c W).card
          have xy : x ≤ y := card_le_card (inter_subset_inter_left (subset_insert c W))
          have yr : y < r := hlow i hi
          have h₁ : (0 : ℚ) < ((r-x : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-x by omega)
          have h₂ : (0 : ℚ) < ((r-y : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-y by omega)
          change q i / ((r-x : ℕ) : ℚ) ≤ next i / ((r-y : ℕ) : ℚ)
          by_cases g : i ∈ G
          · have step : y = x+1 := by
              unfold y x
              rw [inter_insert_of_mem (all i g),card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
            have eq : ((r-x : ℕ) : ℚ) = ((r-y : ℕ) : ℚ)+1 :=
              by exact_mod_cast (show r-x = r-y+1 by omega)
            have d : ((r-x : ℕ) : ℚ) ≤ ((l-x : ℕ) : ℚ) := by
              exact_mod_cast (show r-x ≤ l-x by omega)
            have v : (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ) ≤ q i := by
              rw [div_mul_eq_mul_div]
              exact (div_le_iff₀ (h₁.trans_le d)).mpr (mul_le_mul_of_nonneg_left d (nn i (hs hi)))
            rw [div_le_div_iff₀ h₁ h₂]
            unfold next price
            rw [if_pos g,sub_mul]
            change q i * ((r-y : ℕ) : ℚ) ≤ q i * ((r-x : ℕ) : ℚ) -
              (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ)
            rw [eq] at v ⊢
            linarith only [v]
          · unfold next price
            rw [if_neg g,sub_zero]
            exact div_le_div_of_nonneg_left (nn i (hs hi)) h₂
              (by exact_mod_cast (show r-y ≤ r-x by omega)))
      exact ⟨V,(subset_insert c W).trans hV,paidV,ok⟩
    · refine ⟨W,Subset.rfl,?_,?_⟩
      · have k := (add_le_add_right (sum_le_sum ready) ((W.card : ℚ)*n)).trans budget
        exact_mod_cast k
      intro r hr G gs co
      by_contra! low
      exact h ⟨r,inL r G ⟨hr,gs,co,low⟩⟩

end EJRBalance

theorem ejr_high_reserve_completion {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (S : Finset (Fin n)) (W : Finset (Fin m)) (q : Fin n → ℚ)
    (ready : ∀ i ∈ S, ((if b < ((A i ∩ W).card+1)*a then 0
        else b-(A i ∩ W).card*a : ℕ) : ℚ) ≤ q i)
    (budget : W.card*(n : ℚ) + ∑ i ∈ S, q i ≤ S.card*(b : ℚ))
    (price : ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      (∀ i ∈ G, (A i ∩ W).card < r) →
      (n : ℚ) ≤ ∑ i ∈ G, q i / ((r-(A i ∩ W).card : ℕ) : ℚ)) :
    ∃ V : Finset (Fin m), W ⊆ V ∧
      V.card*n + (∑ i ∈ S,
        let v := (A i ∩ V).card
        if b < (v+1)*a then 0 else b-v*a) ≤ S.card*b ∧
      ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        ∃ i ∈ G, r ≤ (A i ∩ V).card := by
  exact EJRBalance.extend A S hn W q (a:=a) (b:=b) ⟨ready,budget,price⟩
