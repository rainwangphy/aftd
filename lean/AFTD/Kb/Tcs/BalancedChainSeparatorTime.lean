import AFTD.Prelude

/-!
# balanced_chain_separator_time

Topic: combinatorics   Node: d4cc82bd4eb5

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

In a nested sequence of finite sets of naturals of size i at time i between u and v inclusive, assume twice the count from N differs from i by at most s. Suppose B disjoint from N goes from absent at u to full at v and has size at least 2s+3. Some subinterval of these times has B partially filled throughout, with at least |B|−2s−2 newly added elements of N between its endpoints.
-/

namespace BalancedSeparator

open Finset

private theorem charge (U V N B : Finset ℕ) (s : ℕ)
    (hm : U ⊆ V) (hBN : Disjoint B N)
    (hu : 2 * (U ∩ N).card ≤ U.card + s)
    (hv : V.card ≤ 2 * (V ∩ N).card + s) :
    ((V \ U) ∩ B).card ≤ ((V \ U) ∩ N).card + 2*s := by
  have e : ((V \ U) ∩ B) ∪ ((V \ U) ∩ N) ⊆ V \ U := by
    intro x hx
    rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).1
  have d : Disjoint ((V \ U) ∩ B) ((V \ U) ∩ N) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hBN (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have h₁ := card_le_card e
  rw [card_union_of_disjoint d] at h₁
  have h₂ := card_sdiff_add_card_eq_card hm
  have h₃ := card_sdiff_add_card_eq_card (show U ∩ N ⊆ V ∩ N from
    fun _ hx => mem_inter.mpr ⟨hm (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)
  have eq : (V ∩ N) \ (U ∩ N) = (V \ U) ∩ N := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at h₃
  omega

end BalancedSeparator

open Finset BalancedSeparator in

theorem balanced_chain_separator_time (A : ℕ → Finset ℕ) (N B : Finset ℕ) (u v s : ℕ)
    (huv : u ≤ v) (hm : Monotone A)
    (hd : ∀ i, u ≤ i → i ≤ v → i ≤ 2 * (A i ∩ N).card + s ∧ 2 * (A i ∩ N).card ≤ i + s)
    (hc : ∀ i, u ≤ i → i ≤ v → (A i).card = i)
    (hb : 2*s+3 ≤ B.card) (hBN : Disjoint B N)
    (hb0 : Disjoint B (A u)) (hb1 : B ⊆ A v) :
    ∃ a b : ℕ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ B.card ≤ ((A b \ A a) ∩ N).card + (2*s+2) ∧
      ∀ i, a ≤ i → i ≤ b → (A i ∩ B).Nonempty ∧ ¬ B ⊆ A i := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  have hit : ∃ i, u ≤ i ∧ i ≤ v ∧ (A i ∩ B).Nonempty :=
    ⟨v,huv,le_rfl,w,mem_inter.mpr ⟨hb1 hw,hw⟩⟩
  have doneB : ∃ i, u ≤ i ∧ i ≤ v ∧ B ⊆ A i := ⟨v,huv,le_rfl,hb1⟩
  let a := Nat.find hit
  let q := Nat.find doneB
  obtain ⟨ua,av,aw,haw⟩ : u ≤ a ∧ a ≤ v ∧ (A a ∩ B).Nonempty := Nat.find_spec hit
  obtain ⟨uq,qv,hq⟩ : u ≤ q ∧ q ≤ v ∧ B ⊆ A q := Nat.find_spec doneB
  have au : u < a := by
    refine lt_of_le_of_ne ua fun e => ?_
    exact disjoint_left.mp hb0 (mem_inter.mp haw).2 (e.symm ▸ (mem_inter.mp haw).1)
  have aq : a ≤ q := Nat.find_min' hit ⟨uq,qv,w,mem_inter.mpr ⟨hq hw,hw⟩⟩
  have step (t : ℕ) (ht : u < t) (tv : t ≤ v) : (A t \ A (t-1)).card = 1 := by
    have h := card_sdiff_add_card_eq_card (show A (t-1) ⊆ A t from hm (by omega))
    rw [hc t ht.le tv, hc (t-1) (by omega) (by omega)] at h
    omega
  have before : Disjoint B (A (a-1)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact Nat.find_min hit (show a-1 < a by omega)
      ⟨by omega,by omega,x,mem_inter.mpr ⟨hy,hx⟩⟩
  have first : (A a ∩ B).card ≤ 1 := by
    rw [← step a au av]
    exact card_le_card fun x hx => mem_sdiff.mpr
      ⟨(mem_inter.mp hx).1, disjoint_left.mp before (mem_inter.mp hx).2⟩
  have lt : a < q := by
    by_contra! h
    have e : B ⊆ A a ∩ B := fun x hx => mem_inter.mpr ⟨hm h (hq hx),hx⟩
    have := card_le_card e
    omega
  let b := q-1
  have ab : a ≤ b := by unfold b; omega
  have bv : b ≤ v := by unfold b; omega
  refine ⟨a,b,ua,ab,bv,?_,?_⟩
  · have cover : B ⊆ (A q \ A b) ∪ ((A a ∩ B) ∪ ((A b \ A a) ∩ B)) := by
      intro x hx
      by_cases h : x ∈ A b
      · apply mem_union_right
        by_cases g : x ∈ A a
        · exact mem_union_left _ (mem_inter.mpr ⟨g,hx⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,g⟩,hx⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hq hx,h⟩)
    have e₁ := (card_le_card cover).trans (card_union_le _ _)
    have e₂ := card_union_le (A a ∩ B) ((A b \ A a) ∩ B)
    have e₃ : (A q \ A b).card = 1 := step q (by omega) qv
    have e₄ := charge (A a) (A b) N B s (hm ab) hBN
      (by rw [hc a ua av]; exact (hd a ua av).2)
      (by rw [hc b (ua.trans ab) bv]; exact (hd b (ua.trans ab) bv).1)
    omega
  · intro i hi hj
    refine ⟨⟨aw,mem_inter.mpr ⟨hm hi (mem_inter.mp haw).1,(mem_inter.mp haw).2⟩⟩,fun h => ?_⟩
    exact Nat.find_min doneB (show i < q by unfold b at hj; omega)
      ⟨ua.trans hi,hj.trans bv,h⟩
