import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# permutation_hit_bound_with_forbidden_positions

Topic: graphs   Node: f66d7a44e2ef

Provenance: helper lemma. Helper for the lower bound in OP-4039, proposed here after the existence theorem in arXiv:2612.24444, Theorem 1.12.

On a finite set of size n, forbid at most d entries in each row and column of a permutation matrix, with 2d < n. At least one permutation avoids the forbidden entries. For any two subsets S,T the number of avoiding permutations mapping S into T is at most the number of avoiding permutations times (|T|/(n−2d)) raised to |S|.
-/

set_option maxHeartbeats 1800000
open Finset
namespace BisectionPerm
variable {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

def block (a : α) (p : Equiv.Perm α) : Finset α :=
  (univ.filter (R a)) ∪ ((univ.filter fun b => R b (p a)).image p)

lemma block_bound {d : ℕ} (row : ∀ a, (univ.filter (R a)).card ≤ d)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ d)
    (a : α) (p : Equiv.Perm α) : (block R a p).card ≤ 2*d := by
  rw [two_mul]
  exact le_trans (card_union_le _ _) (Nat.add_le_add (row a) (card_image_le.trans (col _)))

lemma safe {a y : α} {p : Equiv.Perm α} (hy : y ∉ block R a p)
    (b : α) (hb : b = a ∨ ¬ R b (p b)) : ¬ R b ((Equiv.swap y (p a) * p) b) := by
  simp only [block,mem_union,mem_filter,mem_univ,true_and,mem_image,not_or] at hy
  rw [Equiv.Perm.mul_apply]
  by_cases e : b = a
  · subst b
    rw [Equiv.swap_apply_right] <;> exact hy.1
  by_cases f : p b = y
  · rw [f, Equiv.swap_apply_left]
    exact fun h => hy.2 ⟨b,h,f⟩
  rw [Equiv.swap_apply_of_ne_of_ne f (p.injective.ne e)]
  exact hb.resolve_left e

def legal : Finset (Equiv.Perm α) :=
  univ.filter fun p : Equiv.Perm α => ∀ b, ¬ R b (p b)

lemma exists_legal {d : ℕ} (row : ∀ a, (univ.filter (R a)).card ≤ d)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ d)
    (hd : 2*d < Fintype.card α) : (legal R).Nonempty := by
  let bad := fun p : Equiv.Perm α => univ.filter fun b => R b (p b)
  obtain ⟨p,_,hp⟩ := exists_min_image univ (fun p => (bad p).card) univ_nonempty
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro a ha
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    ((block_bound R row col a p).trans_lt (hd.trans_eq card_univ.symm))
  let q := Equiv.swap y (p a) * p
  have sub : bad q ⊆ (bad p).erase a := by
    intro b hb
    have h := (mem_filter.mp hb).2
    refine mem_erase.mpr ⟨fun e => safe R hy b (.inl e) h, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact Classical.byContradiction fun he => safe R hy b (.inr he) h
  exact (not_lt_of_ge (hp q (mem_univ _))) ((card_le_card sub).trans_lt
    (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _,ha⟩)))

def hit (S T : Finset α) : Finset (Equiv.Perm α) :=
  (legal R).filter fun p => ∀ b ∈ S, p b ∈ T

lemma step {d : ℕ} (row : ∀ a, (univ.filter (R a)).card ≤ d)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ d)
    (S T : Finset α) (a : α) (ha : a ∉ S) :
    (hit R (insert a S) T).card * (Fintype.card α - 2*d) ≤ (hit R S T).card * T.card := by
  classical
  let B := hit R (insert a S) T
  let C := hit R S T
  let U (p : Equiv.Perm α) := univ \ (T ∪ block R a p)
  let sw (p : Equiv.Perm α) (y : α) := Equiv.swap y (p a) * p
  let g : (Σ _ : Equiv.Perm α, α) → Equiv.Perm α × α :=
    fun z => (sw z.1 z.2, z.1 a)
  have sub : B ⊆ C := by
    intro p hp
    obtain ⟨h,f⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,fun b h => f b (mem_insert_of_mem h)⟩
  have maps : Set.MapsTo g ↑(B.sigma U) ↑((C \ B) ×ˢ T) := by
    rintro ⟨p,y⟩ hz
    obtain ⟨hp,hy⟩ := mem_sigma.mp hz
    obtain ⟨h,f⟩ := mem_filter.mp hp
    have hy' := not_or.mp ((mem_sdiff.mp hy).2 ∘ mem_union.mpr)
    have ya := f a (mem_insert_self _ _)
    refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩,ya⟩
    · exact mem_filter.mpr ⟨mem_univ _,fun b => safe R hy'.2 b (.inr ((mem_filter.mp h).2 b))⟩
    · intro b hb
      have vb := f b (mem_insert_of_mem hb)
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      change Equiv.swap y (p a) (p b) ∈ T
      rwa [Equiv.swap_apply_of_ne_of_ne (show p b ≠ y from fun e => hy'.1 (e ▸ vb))
        (p.injective.ne ne)]
    · intro bad
      have v := (mem_filter.mp bad).2 a (mem_insert_self _ _)
      change Equiv.swap y (p a) (p a) ∈ T at v
      exact hy'.1 (by simpa using v)
  have inj : Function.Injective g := by
    rintro ⟨p,y⟩ ⟨q,z⟩ he
    change (sw p y,p a) = (sw q z,q a) at he
    obtain ⟨e,f⟩ := Prod.mk.inj he
    have yz : y = z := by simpa [sw] using congrArg (fun w : Equiv.Perm α => w a) e
    subst z
    unfold sw at e
    rw [f] at e
    rw [mul_left_cancel e]
  have bound := card_le_card_of_injOn g maps inj.injOn
  rw [card_sigma,card_product,card_sdiff_of_subset sub] at bound
  have low : B.card * (Fintype.card α - 2*d - T.card) ≤ ∑ p ∈ B, (U p).card := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p _
    simp only [U,card_sdiff_of_subset (subset_univ _),card_univ]
    have hv := card_union_le T (block R a p)
    have hw := block_bound R row col a p
    omega
  change B.card * _ ≤ C.card * _
  calc
    _ ≤ B.card * (Fintype.card α - 2*d - T.card + T.card) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (C.card - B.card)*T.card + B.card*T.card := by
      rw [Nat.mul_add]; exact Nat.add_le_add_right (low.trans bound) _
    _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel (card_le_card sub)]

end BisectionPerm

open BisectionPerm in
theorem permutation_hit_bound_with_forbidden_positions
    {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (d : ℕ) (row : ∀ a, (univ.filter (R a)).card ≤ d)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ d)
    (hd : 2*d < Fintype.card α) (S T : Finset α) :
    (legal R).Nonempty ∧
    ((hit R S T).card : ℝ) ≤ (legal R).card *
      ((T.card : ℝ) / (Fintype.card α - 2*(d : ℝ))) ^ S.card := by
  refine ⟨exists_legal R row col hd,?_⟩
  have hd' : (0 : ℝ) < Fintype.card α - 2*(d : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert a S ha ih =>
    have b := step R row col S T a ha
    have b' : ((hit R (insert a S) T).card : ℝ) * (Fintype.card α - 2*(d : ℝ)) ≤
        (hit R S T).card * (T.card : ℝ) := by
      have t := (Nat.cast_le (α := ℝ)).mpr b
      rw [Nat.cast_mul, Nat.cast_sub hd.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at t
      exact t
    rw [card_insert_of_notMem ha,pow_succ,← mul_assoc,← mul_div_assoc]
    exact (le_div_iff₀ hd').mpr (b'.trans (mul_le_mul_of_nonneg_right ih (by positivity)))
