import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrGridFeeBound
import AFTD.Kb.GameTheoryEconomics.EjrGridSpace
import AFTD.Kb.GameTheoryEconomics.EjrGridRowHits
import AFTD.Kb.GameTheoryEconomics.EjrGridNoPromo
import AFTD.Kb.GameTheoryEconomics.EjrGridBlockBalance
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_grid_balance_cap

Topic: social_choice   Node: b71b38a99593

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

For all unions of a fresh row and a seed column in two partitions, with every row smaller than a quota, total balance is bounded by saturation less the cost of the missing purchases up to the smaller of the row and column capacities.
-/

open Finset EJRPrepaid EJRThree

theorem ejr_grid_balance_cap {n a t K : ℕ} {S D : Finset (Fin n)}
    {X Y F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (ds : D ⊆ S) (rows : X.biUnion id = S \ D) (cols : Y.biUnion id = D)
    (px : ∀ B ∈ X, ∀ C ∈ X, B ≠ C → Disjoint B C)
    (py : ∀ B ∈ Y, ∀ C ∈ Y, B ≠ C → Disjoint B C)
    (small : ∀ B ∈ X, a * B.card < n)
    (splitF : ∀ G ∈ F, ∃ B ∈ X, ∃ C ∈ Y, G = B ∪ C)
    (prod : ∀ B ∈ X, ∀ C ∈ Y, B ∪ C ∈ F)
    (test : scheme S D F P a t K M c r) :
    (∑ i ∈ S, r i)*a + min (X.card*t) (Y.card*(t-1))*(K*n) ≤
      K*(M.length*n + (S.card*t + D.card)*a) := by
  classical
  have fresh (B) (b : B ∈ X) : B ⊆ S \ D := by
    rw [← rows]
    exact fun i h => mem_biUnion.mpr ⟨B,b,h⟩
  have seeds (C) (e : C ∈ Y) : C ⊆ D := by
    rw [← cols]
    exact fun i h => mem_biUnion.mpr ⟨C,e,h⟩
  have cross B (b : B ∈ X) C (e : C ∈ Y) : Disjoint B C :=
    disjoint_left.mpr fun _ hb he => (mem_sdiff.mp (fresh B b hb)).2 (seeds C e he)
  have empty := ejr_grid_no_promo small seeds splitF test.2.1 test.2.2.1
  subst P
  obtain ⟨d,dx,hd⟩ := ejr_grid_row_hits px cross splitF test.2.2.2.1
  obtain ⟨f,fy,hf⟩ := ejr_grid_row_hits py (fun C e B b => (cross B b C e).symm) (by
    intro G g
    obtain ⟨B,b,C,e,rfl⟩ := splitF G g
    exact ⟨C,e,B,b,union_comm _ _⟩) test.2.2.2.1
  have bx := ejr_grid_block_balance (u:=0) test px hd (by
    rw [rows]
    intro i h
    exact ⟨(mem_sdiff.mp h).1,by simp [jr,(mem_sdiff.mp h).2]⟩)
  have by' := ejr_grid_block_balance (u:=1) test py hf (by
    rw [cols]
    intro i h
    exact ⟨ds h,by simp [jr,h]⟩)
  simp only [rows,Nat.sub_zero,Nat.add_zero] at bx
  rw [cols] at by'
  let N := min (X.card*t) (Y.card*(t-1))
  have a1 : N - M.length ≤ ∑ B ∈ X, (t - d B) := by
    have e := ejr_grid_space (X:=X) d t
    rw [dx] at e
    exact (Nat.sub_le_sub_right (min_le_left _ _) _).trans e
  have a2 : N - M.length ≤ ∑ C ∈ Y, (t-1 - f C) := by
    have e := ejr_grid_space (X:=Y) f (t-1)
    rw [fy] at e
    exact (Nat.sub_le_sub_right (min_le_right _ _) _).trans e
  let price := fun B : Finset (Fin n) => (∑ i ∈ B, c i)*a
  have fees := ejr_grid_fee_bound (q:=K*n) (p:=price) (r:=price) a1 a2 (by
    intro B b C e x y
    have z := test.2.2.2.2.2.2.2 (B ∪ C) (prod B b C e) (by
      intro i hi
      rcases mem_union.mp hi with h|h
      · rw [initial,hd B b i h,bonus,if_neg (mem_sdiff.mp (fresh B b h)).2]
        omega
      · rw [initial,hf C e i h,bonus,if_pos (seeds C e h)]
        omega)
    rwa [sum_union (cross B b C e),add_mul] at z)
  have count : (S \ D).card + D.card = S.card := card_sdiff_add_card_eq_card ds
  have split : (∑ i ∈ S \ D, r i) + (∑ i ∈ D, r i) = ∑ i ∈ S, r i := sum_sdiff ds
  have le : N*(K*n) ≤ (N-M.length)*(K*n) + M.length*(K*n) := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change (∑ i ∈ S, r i)*a + N*(K*n) ≤ _
  unfold price at fees
  rw [← count,← split]
  linarith only [bx,by',le,fees]
