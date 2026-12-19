import AFTD.Prelude
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.HasExternalBisectionTriple
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# external_bisection_triple_of_three_matchings

Topic: graphs   Node: c45820dad5ef

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Step towards the criterion for cyclically four-edge-connected cubic graphs.

If the adjacency relation of a finite simple graph is the union of the graphs of three involutive permutations of the vertices, it has three external bisections covering each edge at least twice. The matchings may overlap.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace CutTriple
variable {V : Type} [Fintype V]

lemma alternate (f g : Equiv.Perm V)
    (a : ∀ x, f (f x) = x) (b : ∀ x, g (g x) = x)
    (u : ∀ x, f x ≠ x) (v : ∀ x, g x ≠ x) :
    ∃ c : V → Bool, 2 * (Finset.univ.filter fun x => c x = true).card = Fintype.card V ∧
      ∀ x, c x ≠ c (f x) ∧ c x ≠ c (g x) := by
  classical
  let r := f * g
  have step (x : V) : r x = f (g x) := rfl
  have avoid (k : ℕ) (x : V) : (r ^ k) x ≠ f x := by
    induction k using Nat.twoStepInduction generalizing x with
    | zero => exact (u x).symm
    | one =>
      rw [pow_one,step]
      exact fun h => v x (f.injective h)
    | more k ih _ =>
      intro e
      rw [pow_succ',Equiv.Perm.mul_apply,step] at e
      have w := congrArg g (f.injective e)
      rw [b,pow_succ,Equiv.Perm.mul_apply] at w
      apply ih (r x)
      rw [w,step,a]
  let orbit (x : V) : Set V := {y | r.SameCycle x y}
  let rank := Fintype.equivFin (Set V)
  let p (x : V) := rank (orbit x)
  have fixed (x : V) : p (r x) = p x := by
    apply congrArg rank
    ext y
    exact Equiv.Perm.sameCycle_apply_left
  have diff (x : V) : p x ≠ p (f x) := by
    intro e
    have h : orbit x = orbit (f x) := rank.injective e
    have w : f x ∈ orbit x := by rw [h]; exact Equiv.Perm.SameCycle.refl _ _
    obtain ⟨k,hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (show r.SameCycle x (f x) from w)
    exact avoid k x hk
  let c (x : V) : Bool := decide (p x < p (f x))
  have flip (x : V) : c (f x) = !c x := by
    unfold c
    rw [a]
    rcases lt_or_gt_of_ne (diff x) with h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]
  refine ⟨c,?_,?_⟩
  · have hz : Fintype.card {x : V // c x = true} = Fintype.card {x : V // ¬ c x = true} :=
      Fintype.card_congr (Equiv.subtypeEquiv f (fun x => by simp [flip]))
    rw [Fintype.card_subtype_compl, Fintype.card_subtype] at hz
    have h := Finset.card_filter_le Finset.univ (fun x => c x = true)
    rw [Finset.card_univ] at h
    omega
  intro x
  have e : c (g x) = c (f x) := by
    have s := fixed (g x)
    rw [step,b] at s
    unfold c
    rw [a,s,← step,fixed]
  rw [e,flip]
  cases c x <;> decide

end CutTriple

theorem external_bisection_triple_of_three_matchings {V : Type} [Fintype V]
    (G : SimpleGraph V) (M : Fin 3 → Equiv.Perm V)
    (inv : ∀ i x, M i (M i x) = x)
    (cover : ∀ x y, G.Adj x y ↔ ∃ i, M i x = y) :
    has_external_bisection_triple G := by
  have nf (i : Fin 3) (x : V) : M i x ≠ x := fun h =>
    G.loopless.irrefl x ((cover x x).mpr ⟨i,h⟩)
  have one (i : Fin 3) : ∃ c : V → Bool,
      2 * (Finset.univ.filter fun x => c x = true).card = Fintype.card V ∧
      ∀ x j, c x = c (M j x) → j = i := by
    obtain ⟨s,t,away⟩ : ∃ s t : Fin 3, ∀ j, j = s ∨ j = t ∨ j = i := by
      revert i
      decide
    obtain ⟨c,hc,h⟩ := CutTriple.alternate (M s) (M t) (inv s) (inv t) (nf s) (nf t)
    refine ⟨c,hc,?_⟩
    intro x j e
    rcases away j with rfl|rfl|u
    · exact False.elim ((h x).1 e)
    · exact False.elim ((h x).2 e)
    exact u
  choose f hf h using one
  refine ⟨f,fun i => ⟨hf i,?_⟩,?_⟩
  · intro x y z xy xz e w
    obtain ⟨j,rfl⟩ := (cover _ _).mp xy
    obtain ⟨k,rfl⟩ := (cover _ _).mp xz
    rw [h i x j e,h i x k w]
  intro x y xy i j e w
  obtain ⟨k,rfl⟩ := (cover _ _).mp xy
  exact (h i x k e).symm.trans (h j x k w)
