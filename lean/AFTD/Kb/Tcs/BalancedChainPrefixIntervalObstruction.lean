import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainThreeCursorObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_prefix_interval_obstruction

Topic: combinatorics   Node: ad09880b945d

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

On the ordered labels 0 through 57 there is a 29-set Y for which no saturated inclusion chain from empty to full keeps discrepancy at most one if every member must be a prefix union one interval. Either part may be empty.
-/

namespace PrefixIntervalTest

open Finset
set_option maxHeartbeats 1200000

private def side : Finset (Fin 58) :=
  univ.filter fun a => a.val < 12 ∨ 20 ≤ a.val ∧ a.val < 26 ∨ 34 ≤ a.val ∧ a.val < 45

private def height (x : ℕ) : ℕ :=
  if x ≤ 12 then x else if x ≤ 20 then 24-x else if x ≤ 26 then x-16
  else if x ≤ 34 then 36-x else if x ≤ 45 then x-32 else 58-x

private def part (V : Finset (Fin 58)) (x : ℕ) := V.filter fun a => a.val < x

private theorem increment (V : Finset (Fin 58)) (x : ℕ) (hx : x < 58) :
    (part V (x+1)).card = (part V x).card + if (⟨x,hx⟩ : Fin 58) ∈ V then 1 else 0 := by
  split
  · next h =>
      have e : part V (x+1) = insert (⟨x,hx⟩ : Fin 58) (part V x) := by
        ext a
        simp only [part, mem_insert, mem_filter]
        by_cases ha : a = (⟨x,hx⟩ : Fin 58)
        · subst a
          simp [h]
        · have ne : a.val ≠ x := fun he => ha (Fin.ext he)
          rw [or_iff_right ha]
          exact and_congr_right fun _ => by omega
      rw [e, card_insert_of_notMem (by simp [part])]
  · next h =>
      have e : part V (x+1) = part V x := by
        ext a
        simp only [part, mem_filter]
        refine and_congr_right fun ha => ?_
        have ne : a.val ≠ x := fun he => h ((Fin.ext he : a = (⟨x,hx⟩ : Fin 58)) ▸ ha)
        omega
      rw [e, Nat.add_zero]

private theorem counts (x : ℕ) (hx : x ≤ 58) :
    (part univ x).card = x ∧ 2*(part side x).card = x + height x := by
  induction x with
  | zero => simp [part,height]
  | succ x ih =>
    obtain ⟨hu,hv⟩ := ih (by omega)
    constructor
    · rw [increment univ x hx, if_pos (mem_univ _), hu]
    · rw [increment side x hx]
      simp only [side, mem_filter, mem_univ, true_and] at *
      unfold height at hv ⊢
      split_ifs at * <;> omega

private theorem side_card : side.card = 29 := by
  have e : part side 58 = side := by
    ext a
    simp [part]
  have h := (counts 58 le_rfl).2
  rw [e, show height 58 = 0 by rfl] at h
  omega

private theorem combine {S : Finset (Fin 58)} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (shape : ∀ a : Fin 58, a ∈ S ↔ a.val < i ∨ j ≤ a.val ∧ a.val < k)
    (V : Finset (Fin 58)) :
    (part V k).card + (part V i).card = (S ∩ V).card + (part V j).card := by
  have hu : (S ∩ V) ∪ part V j = part V k := by
    ext a
    by_cases h : a ∈ V
    · simp only [mem_union, mem_inter, part, mem_filter, h, shape, and_true, true_and]
      omega
    · simp [part,h]
  have hi : (S ∩ V) ∩ part V j = part V i := by
    ext a
    by_cases h : a ∈ V
    · simp only [mem_inter, part, mem_filter, h, shape, and_true, true_and]
      omega
    · simp [part,h]
  have eq := card_union_add_card_inter (S ∩ V) (part V j)
  rw [hu, hi] at eq
  exact eq

-- No balanced set of size 2 through 56 is a pure prefix.
private theorem interior {S : Finset (Fin 58)} {i j k t : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ 58)
    (shape : ∀ a : Fin 58, a ∈ S ↔ a.val < i ∨ j ≤ a.val ∧ a.val < k)
    (size : S.card = t) (ht : 2 ≤ t) (hu : t ≤ 56)
    (hl : t ≤ 2*(S ∩ side).card+1) (hr : 2*(S ∩ side).card ≤ t+1) :
    i < j ∧ j < k ∧ i+k = j+t ∧
      height i + height k ≤ height j + 1 ∧ height j ≤ height i + height k + 1 := by
  have e := combine hij hjk shape univ
  rw [inter_univ] at e
  have f := combine hij hjk shape side
  have := counts i (by omega)
  have := counts j (by omega)
  have := counts k hk
  have hlen : i+k = j+t := by omega
  have h₁ : height i + height k ≤ height j + 1 := by omega
  have h₂ : height j ≤ height i + height k + 1 := by omega
  have h : 2 ≤ height t := by unfold height; split_ifs <;> omega
  refine ⟨?_, ?_, hlen, h₁, h₂⟩
  · by_contra! h'
    have : i = j := by omega
    have : k = t := by omega
    subst i k
    omega
  · by_contra! h'
    have : j = k := by omega
    have : i = t := by omega
    subst j i
    omega

-- Nesting forces each cursor to move in the prescribed direction.
private theorem motion {S T : Finset (Fin 58)} {i j k a b c t : ℕ}
    (hS : ∀ u : Fin 58, u ∈ S ↔ u.val < i ∨ j ≤ u.val ∧ u.val < k)
    (hT : ∀ u : Fin 58, u ∈ T ↔ u.val < a ∨ b ≤ u.val ∧ u.val < c)
    (hs : S ⊆ T) (hij : i < j) (hjk : j < k) (hk : k ≤ 58)
    (hab : a < b) (hbc : b < c) (hc : c ≤ 58)
    (e : i+k = j+t) (f : a+c = b+(t+1)) :
    i ≤ a ∧ a ≤ i+1 ∧ b ≤ j ∧ j ≤ b+1 ∧ k ≤ c ∧ c ≤ k+1 := by
  have nesting (m : ℕ) (hm : m < 58) (h : m < i ∨ j ≤ m ∧ m < k) :
      m < a ∨ b ≤ m ∧ m < c :=
    (hT ⟨m,hm⟩).mp (hs ((hS ⟨m,hm⟩).mpr h))
  have fa : ¬ (a < i ∨ j ≤ a ∧ a < k) := by
    intro h
    have := nesting a (by omega) h
    omega
  have := nesting j (by omega) (by omega)
  have := nesting (k-1) (by omega) (by omega)
  omega

end PrefixIntervalTest

open PrefixIntervalTest in

theorem balanced_chain_prefix_interval_obstruction :
    ¬ (∀ Y : Finset (Fin 58), Y.card = 29 →
      ∃ A : Fin 59 → Finset (Fin 58), Monotone A ∧
        ∀ t, (∃ i j k : ℕ, i ≤ j ∧ j ≤ k ∧ k ≤ 58 ∧
          ∀ a : Fin 58, a ∈ A t ↔ a.val < i ∨ j ≤ a.val ∧ a.val < k) ∧
          (A t).card = t.val ∧ t.val ≤ 2 * (A t ∩ Y).card + 1 ∧
          2 * (A t ∩ Y).card ≤ t.val + 1) := by
  intro h
  obtain ⟨A,mono,ok⟩ := h side side_card
  let ix (t : ℕ) : Fin 59 := ⟨min t 58, by omega⟩
  have index (t : ℕ) (ht : t ≤ 56) : (ix t).val = t := min_eq_left (by omega)
  choose i j k triple using fun t : ℕ => (ok (ix t)).1
  have info (t : ℕ) (ht : 2 ≤ t) (hu : t ≤ 56) :
      i t < j t ∧ j t < k t ∧ i t + k t = j t + t ∧
      height (i t) + height (k t) ≤ height (j t) + 1 ∧
      height (j t) ≤ height (i t) + height (k t) + 1 := by
    obtain ⟨e,l,r⟩ := (ok (ix t)).2
    rw [index t hu] at e l r
    obtain ⟨p,q,o,s⟩ := triple t
    exact interior p q o s e ht hu l r
  refine balanced_chain_three_cursor_obstruction height (fun _ _ => rfl) i j k
    (fun t _ _ => ⟨(triple t).1, (triple t).2.1, (triple t).2.2.1⟩)
    (info 2 le_rfl (by omega)).2.2.1.le (info 56 (by omega) le_rfl).2.2.1.ge
    ?_ (fun t ht hu => (info t ht hu).2.2.2)
  intro t ht hu
  obtain ⟨p,q,e,_⟩ := info t ht (by omega)
  obtain ⟨p',q',e',_⟩ := info (t+1) (by omega) hu
  have le : ix t ≤ ix (t+1) := by
    rw [Fin.le_def, index t (by omega), index (t+1) hu]
    omega
  exact motion (triple t).2.2.2 (triple (t+1)).2.2.2 (mono le) p q (triple t).2.2.1
    p' q' (triple (t+1)).2.2.1 e e'
