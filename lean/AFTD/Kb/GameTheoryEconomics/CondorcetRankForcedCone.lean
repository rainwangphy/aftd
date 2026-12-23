import AFTD.Prelude

/-!
# condorcet_rank_forced_cone

Topic: social_choice   Node: bc30823b39ef

Provenance: helper lemma. OP-4157, IN-2610. New estimates for the local rule approach to the election problem at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/forced_ranks.md and nested_anchors.md.

On a finite acyclic diagram let each vertex use its own independent uniform mark and its largest child rank. Fix threshold j. The part of the output above j must depend only on the part of the input above j and the mark. At vertex x marks in A pass j, and those in A outside B force j on every input at most j. Assume A is nonempty and the size of B is at most r times the size of A. Call a vertex eligible when its input is at most j and its mark belongs to A. The probability that the root is below j and at least h distinct vertices are reachable from it through eligible vertices is at most r to the power h, even with arbitrary overlap.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace RankForcing

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
def avoid (B : X → Finset Y) (D : Finset X) (s : Finset (X → Y)) :=
  s.filter (fun u => ∀ x ∈ D, u x ∈ B x)

lemma insert_bound (A B : X → Finset Y) (r : ℝ)
    (s : Finset (X → Y)) (D : Finset X) (x : X) (xd : x ∉ D)
    (live : (A x).Nonempty) (small : ((B x).card : ℝ) ≤ r*(A x).card)
    (stable : ∀ u ∈ s, ∀ z ∈ A x, Function.update u x z ∈ s) :
    ((avoid B (insert x D) s).card:ℝ) ≤ r*(avoid B D s).card := by
  let swap : ((X → Y) × Y) → ((X → Y) × Y) :=
    fun p => (Function.update p.1 x p.2,p.1 x)
  have inv : Function.Involutive swap := by
    rintro ⟨u,z⟩
    simp [swap,Function.update_idem]
  have h : ((avoid B (insert x D) s) ×ˢ A x).card ≤
      ((avoid B D s) ×ˢ B x).card := by
    apply card_le_card_of_injOn swap _ inv.injective.injOn
    rintro ⟨u,z⟩ hz
    obtain ⟨hu,ha⟩ := mem_product.mp hz
    obtain ⟨hs,hb⟩ := mem_filter.mp hu
    refine mem_product.mpr ⟨mem_filter.mpr ⟨stable u hs z ha,?_⟩,hb x (mem_insert_self _ _)⟩
    intro v hv
    have e : v ≠ x := fun h => xd (h ▸ hv)
    change Function.update u x z v ∈ B v
    rw [Function.update_of_ne e]
    exact hb v (mem_insert_of_mem hv)
  rw [card_product,card_product] at h
  apply le_of_mul_le_mul_right _ (by exact_mod_cast card_pos.mpr live : (0:ℝ) < (A x).card)
  calc
    _ ≤ ((avoid B D s).card:ℝ) * (B x).card := by exact_mod_cast h
    _ ≤ ((avoid B D s).card:ℝ) * (r * (A x).card) :=
      mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

lemma avoid_bound (A B : X → Finset Y) (r : ℝ) (hr : 0 ≤ r)
    (live : ∀ x, (A x).Nonempty)
    (small : ∀ x, ((B x).card : ℝ) ≤ r*(A x).card)
    (s : Finset (X → Y)) (D : Finset X)
    (stable : ∀ x ∈ D, ∀ u ∈ s, ∀ z ∈ A x, Function.update u x z ∈ s) :
    ((avoid B D s).card:ℝ) ≤ r^D.card*s.card := by
  induction D using Finset.induction_on with
  | empty => simp [avoid]
  | @insert x D h ih =>
    rw [card_insert_of_notMem h,pow_succ',mul_assoc]
    exact (insert_bound A B r s D x h (live x) (small x)
      (stable _ (mem_insert_self _ _))).trans
      (mul_le_mul_of_nonneg_left (ih (fun y hy => stable _ (mem_insert_of_mem hy))) hr)

lemma block_bound (A B : X → Finset Y) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (live : ∀ x, (A x).Nonempty)
    (small : ∀ x, ((B x).card : ℝ) ≤ r*(A x).card)
    (E : (X → Y) → Finset X)
    (stable : ∀ u, ∀ x ∈ E u, ∀ z ∈ A x, E (Function.update u x z) = E u)
    (bad : Finset (X → Y)) (h : ℕ)
    (need : ∀ u ∈ bad, h ≤ (E u).card ∧ ∀ x ∈ E u, u x ∈ B x) :
    (bad.card:ℝ) ≤ r^h*Fintype.card (X → Y) := by
  have expand (s : Finset (X → Y)) :
      (s.card:ℝ) = ∑ D : Finset X, ((s.filter fun u => E u=D).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=E)
      (fun _ _ => mem_univ _))
  rw [← card_univ,expand bad,expand univ,mul_sum]
  apply sum_le_sum
  intro D _
  let s := (univ : Finset (X → Y)).filter (fun u => E u = D)
  by_cases e : (bad.filter fun u => E u=D).Nonempty
  · obtain ⟨v,hv⟩ := e
    obtain ⟨bv,ev⟩ := mem_filter.mp hv
    have dh : h ≤ D.card := ev ▸ (need v bv).1
    have sub : (bad.filter fun u => E u=D) ⊆ avoid B D s := by
      intro u hu
      obtain ⟨bu,eu⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eu⟩,eu ▸ (need u bu).2⟩
    have closed : ∀ x ∈ D, ∀ u ∈ s, ∀ z ∈ A x, Function.update u x z ∈ s := by
      intro x hx u hu z hz
      have eu := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _,(stable u x (eu.symm ▸ hx) z hz).trans eu⟩
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      ((avoid_bound A B r hr live small s D closed).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' dh) (by positivity)))
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]
  positivity

end RankForcing

namespace RankForcing

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def paths (C : X → Finset X) (K : X → Prop) (root : X) (x : X) :=
  Relation.ReflTransGen (fun y z => K y ∧ z ∈ C y) root x

noncomputable def cone (C : X → Finset X) (K : X → Prop) (root : X) : Finset X := by
  classical
  exact univ.filter fun x => paths C K root x ∧ K x

lemma cone_mem (C : X → Finset X) (K : X → Prop) (root x : X) :
    x ∈ cone C K root ↔ paths C K root x ∧ K x := by
  classical
  simp [cone]

def safe (j : ℕ) (C : X → Finset X) (A : X → Finset Y)
    (S : (X → Y) → X → ℕ) (u : X → Y) (x : X) :=
  (C x).sup (S u) ≤ j ∧ u x ∈ A x

lemma high_sup {a b : X → ℕ} {s : Finset X} {j : ℕ}
    (h : ∀ y ∈ s, max j (a y) = max j (b y)) :
    max j (s.sup a) = max j (s.sup b) := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le_iff.mpr fun y hy => ?_)
    exact (le_max_right _ _).trans ((h y hy).trans_le
      (max_le_max le_rfl (le_sup hy)))
  refine max_le (le_max_left _ _) (Finset.sup_le_iff.mpr fun y hy => ?_)
  exact (le_max_right _ _).trans ((h y hy).symm.trans_le
    (max_le_max le_rfl (le_sup hy)))

lemma keep_safe (j : ℕ) (C : X → Finset X) (A : X → Finset Y)
    (S : (X → Y) → X → ℕ) (g : X → Y → ℕ → ℕ)
    (height : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, height y < height x)
    (gate : ∀ u x, S u x = g x (u x) ((C x).sup (S u)))
    (upper : ∀ x z m, max j (g x z m) = max j (g x z (max j m)))
    (pass : ∀ x, ∀ z ∈ A x, g x z j = j)
    (u : X → Y) (x : X) (hx : safe j C A S u x) (z : Y) (hz : z ∈ A x) :
    safe j C A S (Function.update u x z) = safe j C A S u := by
  let v := Function.update u x z
  have hi (n : ℕ) (y : X) (hy : height y < n) : max j (S v y) = max j (S u y) := by
    induction n generalizing y with
    | zero => omega
    | succ n ih =>
      have e := high_sup (s:=C y) (a:=S v) (b:=S u) (j:=j)
        (fun t ht => ih t ((dag y t ht).trans_le (Nat.lt_succ_iff.mp hy)))
      rw [gate v y,gate u y,upper y (v y), upper y (u y),e]
      by_cases xy : y=x
      · subst y
        have he : v x = z := Function.update_self _ _ _
        rw [he,max_eq_left hx.1,pass x z hz,pass x (u x) hx.2]
      rw [show v y = u y from Function.update_of_ne xy _ _]
  funext y
  apply propext
  have e := high_sup (s:=C y) (a:=S v) (b:=S u) (j:=j)
    (fun t _ => hi (height t+1) t (by omega))
  have f : (C y).sup (S v) ≤ j ↔ (C y).sup (S u) ≤ j := by omega
  change ((C y).sup (S v) ≤ j ∧ v y ∈ A y) ↔ (_ ∧ _)
  rw [f]
  by_cases xy : y=x
  · subst y
    have he : v x = z := Function.update_self _ _ _
    simp only [he,hz,hx.2]
  rw [show v y = u y from Function.update_of_ne xy _ _]

lemma low_path (j : ℕ) (C : X → Finset X) (A : X → Finset Y)
    (S : (X → Y) → X → ℕ) (g : X → Y → ℕ → ℕ)
    (gate : ∀ u x, S u x = g x (u x) ((C x).sup (S u)))
    (pass : ∀ x, ∀ z ∈ A x, g x z j = j)
    (u : X → Y) (root : X) (low : S u root < j)
    (x : X) (hx : paths C (safe j C A S u) root x) : S u x < j := by
  induction hx with
  | refl => exact low
  | @tail y z _ h ih =>
    have small : (C y).sup (S u) < j := by
      refine lt_of_le_of_ne h.1.1 ?_
      intro e
      rw [gate u y,e,pass y (u y) h.1.2] at ih
      exact (lt_irrefl j) ih
    exact lt_of_le_of_lt (le_sup h.2) small

end RankForcing

open RankForcing

theorem condorcet_rank_forced_cone
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (j h : ℕ) (C : X → Finset X) (A B : X → Finset Y)
    (S : (X → Y) → X → ℕ) (g : X → Y → ℕ → ℕ)
    (height : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, height y < height x)
    (gate : ∀ u x, S u x = g x (u x) ((C x).sup (S u)))
    (upper : ∀ x z m, max j (g x z m) = max j (g x z (max j m)))
    (pass : ∀ x, ∀ z ∈ A x, g x z j = j)
    (force : ∀ x, ∀ z ∈ A x, z ∉ B x → ∀ m ≤ j, g x z m = j)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (live : ∀ x, (A x).Nonempty)
    (small : ∀ x, ((B x).card : ℝ) ≤ r*(A x).card)
    (root : X) :
    ((Finset.univ.filter fun u : X → Y =>
      S u root < j ∧ h ≤ (RankForcing.cone C (RankForcing.safe j C A S u) root).card).card : ℝ)
        ≤ r^h*Fintype.card (X → Y) := by
  apply block_bound A B r hr hr' live small (fun u => cone C (safe j C A S u) root)
  · intro u x hx z hz
    have mem := ((cone_mem _ _ _ _).mp hx).2
    exact congrArg (fun k => cone C k root)
      (keep_safe j C A S g height dag gate upper pass u x mem z hz)
  intro u hu
  obtain ⟨lo,len⟩ := (mem_filter.mp hu).2
  refine ⟨len,?_⟩
  intro x hx
  obtain ⟨path,m,avail⟩ := (cone_mem _ _ _ _).mp hx
  have l := low_path j C A S g gate pass u root lo x path
  by_contra bad
  rw [gate u x,force x _ avail bad _ m] at l
  exact lt_irrefl j l
