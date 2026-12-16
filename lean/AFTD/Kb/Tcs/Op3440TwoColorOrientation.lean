import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MulticomponentCutBudget
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Bit

/-!
# op3440_two_color_orientation

Topic: graphs   Node: cf1611f3e13f

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Two exterior components may both meet the same vertex of the longest path. This step serves op3440_mixed_intersection_two_cycle_regions.

Take a permutation j of a finite set Y without cycles of length one or two. Give each mark two Boolean colors, different at a positive even number of marks. Order them as R and L. This can be done so that neither type of change from R at a mark to L at its successor occurs exactly once. Moreover either both change counts are even or, in each direction, the number of changes strictly exceeds the number of marks with R and L in that order and every mark with two different colors starts a change.
-/

set_option maxHeartbeats 3000000
set_option maxHeartbeats 3000000
namespace OP3440.Ports
open Finset
variable {V : Type*} [DecidableEq V] {Y : Finset V} {A B R L : V → Bool}
def hit (a b c : Bool) : ℕ := if b = a ∧ c ≠ a then 1 else 0

def count (Y : Finset V) (R L : V → Bool) (a : Bool) :=
  ∑ x ∈ Y, hit a (R x) (L x)

def orient (A B R L : V → Bool) :=
  ∀ x, (R x = A x ∧ L x = B x) ∨ (R x = B x ∧ L x = A x)

lemma cntPair {j : V → V} (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y)
    (R L : V → Bool) (a : Bool) :
    count Y R (L ∘ j) a + count Y R L (!a) = count Y R (L ∘ j) (!a) + count Y R L a := by
  let w (b : Bool) := if b = a then 1 else 0
  have point : ∀ b u v : Bool, hit a b u + hit (!a) b v + w u =
      hit (!a) b u + hit a b v + w v := by
    unfold w hit
    cases a <;> decide
  have h := sum_congr (s₁ := Y) rfl (fun x _ => point (R x) (L (j x)) (L x))
  simp only [sum_add_distrib] at h
  rw [Forest.sameSum hi hj (fun x => w (L x))] at h
  exact Nat.add_right_cancel h

lemma labelSum (h : orient A B R L) (Y : Finset V) :
    count Y R L true + count Y R L false = ∑ x ∈ Y, Forest.bit (A x) (B x) := by
  unfold count
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rcases h x with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;>
    cases A x <;> cases B x <;> decide

lemma flipCost {j : V → V} (hj : ∀ x ∈ Y, j x ∈ Y)
    (hi : Set.InjOn j ↑Y) (hn : ∀ x ∈ Y, x ≠ j x) (R L : V → Bool)
    {x : V} (hx : x ∈ Y) (a : Bool) :
    let R' := Function.update R (j x) (L (j x))
    let L' := Function.update L (j x) (R (j x))
    count Y R' (L' ∘ j) a + (hit a (R x) (L (j x)) + hit a (R (j x)) (L (j (j x)))) =
      count Y R (L ∘ j) a + (hit a (R x) (R (j x)) + hit a (L (j x)) (L (j (j x)))) := by
  let R' := Function.update R (j x) (L (j x))
  let L' := Function.update L (j x) (R (j x))
  let S : Finset V := {x, j x}
  have hs : S ⊆ Y := insert_subset hx (singleton_subset_iff.mpr (hj x hx))
  have h (u v : V → Bool) : count Y u (v ∘ j) a =
      (∑ y ∈ Y \ S, hit a (u y) (v (j y))) + (hit a (u x) (v (j x)) +
       hit a (u (j x)) (v (j (j x)))) := by
    have he := sum_sdiff hs (f := fun y => hit a (u y) (v (j y)))
    unfold S at he
    rw [sum_pair (hn x hx)] at he
    exact he.symm
  have he : (∑ y ∈ Y \ S, hit a (R' y) (L' (j y))) =
      ∑ y ∈ Y \ S, hit a (R y) (L (j y)) := by
    apply sum_congr rfl
    intro y hy
    obtain ⟨hy,hout⟩ := mem_sdiff.mp hy
    simp only [S,mem_insert,mem_singleton,not_or] at hout
    have hne : j y ≠ j x := fun e => hout.1 (hi hy hx e)
    simp [R',L',hout.2,hne]
  dsimp only
  rw [h R' L',h R L,he]
  simp only [R',L',Function.update_of_ne (hn _ hx),Function.update_self,
    Function.update_of_ne (hn _ (hj _ hx)).symm]
  omega
end OP3440.Ports

open OP3440.Ports in
theorem op3440_two_color_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (Y : Finset V) (j : V → V) (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y)
    (hn : ∀ x ∈ Y, x ≠ j x) (hn2 : ∀ x ∈ Y, x ≠ j (j x))
    (A B : V → Bool)
    (hev : (∑ x ∈ Y, OP3440.Forest.bit (A x) (B x)) % 2 = 0)
    (hpos : 0 < ∑ x ∈ Y, OP3440.Forest.bit (A x) (B x)) :
    ∃ R L, orient A B R L ∧ (∀ a, OP3440.Ports.count Y R (L ∘ j) a ≠ 1) ∧
      ((∀ a, OP3440.Ports.count Y R (L ∘ j) a % 2 = 0) ∨
        ((∀ a, OP3440.Ports.count Y R L a < OP3440.Ports.count Y R (L ∘ j) a) ∧
          ∀ x ∈ Y, R x ≠ L x → R x ≠ L (j x))) := by
  classical
  have evenOr (R L : V → Bool) (h : orient A B R L) :
      (∀ a, OP3440.Ports.count Y R (L ∘ j) a % 2 = 0) ∨
      (∀ a, OP3440.Ports.count Y R (L ∘ j) a % 2 = 1) := by
    have h1 := labelSum h Y
    have h2 := cntPair hj hi R L true
    simp only [Bool.not_true] at h2
    by_cases he : OP3440.Ports.count Y R (L ∘ j) true % 2 = 0
    · left; intro a; cases a <;> omega
    · right; intro a; cases a <;> omega
  by_cases he : ∃ R L, orient A B R L ∧ ∀ a, OP3440.Ports.count Y R (L ∘ j) a % 2 = 0
  · obtain ⟨R,L,h,he⟩ := he
    exact ⟨R,L,h,fun a => by have := he a; omega,.inl he⟩
  have odd (R L : V → Bool) (h : orient A B R L) :=
    (evenOr R L h).resolve_left (fun e => he ⟨R,L,h,e⟩)
  have swap (R L : V → Bool) (h : orient A B R L) (z : V) :
      orient A B (Function.update R z (L z)) (Function.update L z (R z)) := by
    intro y
    by_cases h' : y = z
    · subst y
      simp only [Function.update_self]
      exact (h z).symm.imp And.symm And.symm
    simp only [Function.update_of_ne h']
    exact h y
  have opp (R L : V → Bool) (h : orient A B R L) (x) (hx : x ∈ Y)
      (hm : R (j x) ≠ L (j x)) : R x ≠ L (j (j x)) := by
    have h1 := odd R L h true
    have h2 := odd _ _ (swap R L h (j x)) true
    have h3 := flipCost hj hi hn R L hx true
    dsimp only at h3
    have point : ∀ a b c d : Bool, b ≠ c → a = d →
        (hit true a b + hit true c d) % 2 ≠ (hit true a c + hit true b d) % 2 := by decide
    intro e
    have hh := point _ _ _ _ hm.symm e
    omega
  let S := (Finset.univ : Finset ((V → Bool) × (V → Bool))).filter
    (fun p => orient A B p.1 p.2)
  have hs : S.Nonempty :=
    ⟨(A,B),Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => .inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨⟨R,L⟩,hr,hmax⟩ := Finset.exists_max_image S
    (fun p => OP3440.Ports.count Y p.1 (p.2 ∘ j) true + OP3440.Ports.count Y p.1 (p.2 ∘ j) false) hs
  have h : orient A B R L := (Finset.mem_filter.mp hr).2
  have jump (x) (hx : x ∈ Y) (hm : R (j x) ≠ L (j x)) :
      R x ≠ L (j x) ∧ R (j x) ≠ L (j (j x)) := by
    have hh := opp R L h x hx hm
    have ht := hmax (Function.update R (j x) (L (j x)),Function.update L (j x) (R (j x)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,swap R L h (j x)⟩)
    have h1 := flipCost hj hi hn R L hx true
    have h2 := flipCost hj hi hn R L hx false
    dsimp only at ht h1 h2
    have point : ∀ a b c d : Bool, b ≠ c → a ≠ d →
        hit true a c + hit true b d + (hit false a c + hit false b d) ≤
          hit true a b + hit true c d + (hit false a b + hit false c d) →
        a ≠ b ∧ c ≠ d := by decide
    exact point _ _ _ _ hm.symm hh (by omega)
  have act (x) (hx : x ∈ Y) (hm : R x ≠ L x) : R x ≠ L (j x) := by
    have hsur : Y.image j = Y := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hj)
      (Finset.card_image_of_injOn hi).ge
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show x ∈ Y.image j by rw [hsur]; exact hx)
    exact (jump z hz hm).2
  have sep (x) (hx : x ∈ Y) (hm : R (j x) ≠ L (j x)) : R (j (j x)) = L (j (j x)) := by
    have h1 := opp R L h x hx hm
    have h2 := opp _ _ (swap R L h (j (j x))) x hx
    simp only [Function.update_of_ne (hn2 x hx),Function.update_of_ne (hn _ (hj _ hx)),
      Function.update_self] at h2
    have h3 := h2 hm
    exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → c = b by decide) _ _ _ h1 h3
  have sep' (x) (hx : x ∈ Y) (hm : R x ≠ L x) : R (j x) = L (j x) := by
    have hsur : Y.image j = Y := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hj)
      (Finset.card_image_of_injOn hi).ge
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show x ∈ Y.image j by rw [hsur]; exact hx)
    exact sep z hz hm
  have twice (a : Bool) :
      2 * OP3440.Ports.count Y R L a ≤ OP3440.Ports.count Y R (L ∘ j) a := by
    have point : ∀ a b c d e : Bool, (b ≠ c → d = e) →
        (b ≠ c → b ≠ e) → (d ≠ e → b ≠ e) →
        hit a b c + hit a d e ≤ hit a b e := by decide
    have hh := Finset.sum_le_sum (s := Y) (fun x hx =>
      point a _ _ _ _ (sep' x hx) (act x hx) (fun hm => (jump x hx hm).1))
    rw [Finset.sum_add_distrib, OP3440.Forest.sameSum hi hj (fun x => hit a (R x) (L x))] at hh
    rw [two_mul]
    exact hh
  have h1 := labelSum h Y
  have h2 := cntPair hj hi R L true
  have h3 := twice true
  have h4 := twice false
  have h5 := odd R L h true
  have h6 := odd R L h false
  simp only [Bool.not_true] at h2
  refine ⟨R,L,h,?_,.inr ⟨?_,act⟩⟩ <;> intro a <;> cases a <;> omega
