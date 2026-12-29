import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1CommonCutSecretive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ef1_cut_support

Topic: fair_division   Node: 027bd64e3f52

Provenance: helper lemma. OP-4560, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. General reduction to simultaneous matchings in the campaign ef1_arbitrary_valuations_four_agents. Uses the geometry of ef1_common_cut_secretive, dropping its uniformity assumption for the support conclusion. Motivated by the unrestricted orders in experiments 89052 and 89065.

Consider any finite number of observers with arbitrary real valuations on the subsets of a rectangular array of goods with k positive rows and m columns. A common cut after t columns gives the k row prefixes and k row suffixes, with each good in exactly one piece. Say that an observer supports a side if some piece on that side can be taken with EF1 against every piece on both sides. Each comparison may delete one item total. There is a common cut where at least half the observers support the prefixes and at least half support the suffixes. The supporting observers need not be assigned distinct pieces.
-/

namespace EfRowVote
open EfCopies Finset
variable {k m : ℕ}
abbrev Slot (k : ℕ) := Bool × Fin k

/-- Some piece on this side passes all comparisons, including comparisons
with pieces on the same side. -/
def Backs (v : Piece k m → ℝ) (t : ℕ) (b : Bool) :=
  ∃ j : Fin k, ∀ p, Good v (strip m t (b,j)) (strip m t p)

lemma endpoints (v : Piece k m → ℝ) (b : Bool) : Backs v 0 b ↔ Backs v m (!b) := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    rintro ⟨c,l⟩
    simpa only [strip_end,Bool.not_not] using hj (!c,l)
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    rintro ⟨c,l⟩
    simp only [strip_end]
    exact hj (!c,l)

lemma best (hk : 0 < k) (v : Piece k m → ℝ) (A : Slot k → Piece k m) :
    ∃ p, ∀ q, v (A q) ≤ v (A p) := by
  have h : (univ : Finset (Slot k)).Nonempty := ⟨(true,⟨0,hk⟩),mem_univ _⟩
  obtain ⟨p,_,hp⟩ := exists_max_image _ (fun q => v (A q)) h
  exact ⟨p,fun q => hp q (mem_univ _)⟩

lemma some_side (hk : 0 < k) (v : Piece k m → ℝ) (t : ℕ) :
    Backs v t true ∨ Backs v t false := by
  obtain ⟨⟨b,j⟩,hj⟩ := best hk v (strip m t)
  have h : Backs v t b := ⟨j,fun q => Or.inl (hj q)⟩
  cases b
  · exact Or.inr h
  exact Or.inl h

/-- All pieces on side b may each receive one item. The side containing
an earlier favorite is still supported, possibly using a new favorite. -/
lemma fill (hk : 0 < k) (v : Piece k m → ℝ) (A : Slot k → Piece k m)
    (t : ℕ) (b : Bool) (p : Slot k) (hp : ∀ q, v (A q) ≤ v (A p))
    (same : ∀ q : Slot k, q.1 ≠ b → strip m t q = A q)
    (add : ∀ q : Slot k, q.1 = b → ∃ g ∈ strip m t q, (strip m t q).erase g = A q) :
    Backs v t p.1 := by
  by_cases e : p.1 = b
  · obtain ⟨r,hr⟩ := best hk v (strip m t)
    by_cases h : v (strip m t r) ≤ v (A p)
    · obtain ⟨g,hmemg,hg⟩ := add p e
      refine ⟨p.2, fun q => ?_⟩
      change Good v (strip m t p) (strip m t q)
      by_cases eq : p = q
      · subst q
        exact Or.inl le_rfl
      apply drop g
      rw [hg]
      by_cases hmem : g ∈ strip m t q
      · exact False.elim (eq ((sides_cover t g).unique hmemg hmem))
      rw [erase_eq_of_notMem hmem]
      exact (hr q).trans h
    have he : r.1 = b := by
      by_contra hne
      rw [same r hne] at h
      exact h (hp r)
    rw [e,← he]
    exact ⟨r.2,fun q => Or.inl (hr q)⟩
  refine ⟨p.2,fun q => ?_⟩
  change Good v (strip m t p) (strip m t q)
  rw [same p e]
  by_cases hq : q.1 = b
  · obtain ⟨g,hmemg,hg⟩ := add q hq
    apply drop g
    rw [hg]
    by_cases hm : g ∈ A p
    · rw [← same p e] at hm
      have eq := (sides_cover t g).unique hm hmemg
      exact False.elim (e ((congrArg Prod.fst eq).trans hq))
    rw [erase_eq_of_notMem hm]
    exact hp q
  rw [same q hq]
  exact Or.inl (hp q)

lemma step (hk : 0 < k) (v : Piece k m → ℝ) (x : Fin m) :
    ∃ b, Backs v x.val b ∧ Backs v (x.val+1) b := by
  let A : Slot k → Piece k m := fun p =>
    if p.1 then strip m x.val p else strip m (x.val+1) p
  obtain ⟨p,hp⟩ := best hk v A
  refine ⟨p.1,fill hk v A x.val false p hp ?_ ?_,
    fill hk v A (x.val+1) true p hp ?_ ?_⟩
  · rintro ⟨b,j⟩ e
    cases b <;> simp [A] at e ⊢
  · rintro ⟨b,j⟩ e
    change b = false at e
    subst b
    exact ⟨(j,x),by simp [strip],shrink x j⟩
  · rintro ⟨b,j⟩ e
    cases b <;> simp [A] at e ⊢
  · rintro ⟨b,j⟩ e
    change b = true at e
    subst b
    exact ⟨(j,x),by simp [strip],grow x j⟩

open scoped Classical in
lemma majority {I : Type} [Fintype I] (hk : 0 < k) (v : I → Piece k m → ℝ) :
    ∃ t, t ≤ m ∧ ∀ b,
      Fintype.card I ≤ 2 * (univ.filter fun i => Backs (v i) t b).card := by
  classical
  let V (t : ℕ) (b : Bool) := univ.filter fun i => Backs (v i) t b
  have cover (t s : ℕ) (b d : Bool) (h : ∀ i, Backs (v i) t b ∨ Backs (v i) s d) :
      Fintype.card I ≤ (V t b).card + (V s d).card := by
    have hu : (univ : Finset I) ⊆ V t b ∪ V s d := by
      intro i _
      rcases h i with hi|hi
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    simpa only [card_univ] using (card_le_card hu).trans (card_union_le _ _)
  by_contra! h
  obtain ⟨b,hb⟩ := h 0 (Nat.zero_le m)
  have small (t : ℕ) (ht : t ≤ m) : 2 * (V t b).card < Fintype.card I := by
    induction t with
    | zero => exact hb
    | succ t ih =>
      have hprev := ih (by omega)
      obtain ⟨d,hd⟩ := h (t+1) ht
      change 2 * (V (t+1) d).card < Fintype.card I at hd
      by_cases he : d = b
      · subst d
        exact hd
      have hu (i : I) : Backs (v i) t b ∨ Backs (v i) (t+1) d := by
        obtain ⟨c,hc,hc'⟩ := EfRowVote.step hk (v i) ⟨t,ht⟩
        have both : ∀ a b c : Bool, b ≠ a → c = a ∨ c = b := by decide
        rcases both b d c he with eq|eq
        · subst c
          exact Or.inl hc
        subst c
        exact Or.inr hc'
      have := cover t (t+1) b d hu
      omega
  have hu (i : I) : Backs (v i) 0 b ∨ Backs (v i) m b := by
    have h0 := some_side hk (v i) 0
    cases b
    · exact h0.symm.imp id (endpoints (v i) true).mp
    exact h0.imp id (endpoints (v i) false).mp
  have := cover 0 m b b hu
  have := small m le_rfl
  have := small 0 (Nat.zero_le m)
  omega

end EfRowVote

open EfCopies EfRowVote Finset in
open scoped Classical in
theorem ef1_cut_support {I : Type} [Fintype I] {k m : ℕ}
    (hk : 0 < k) (v : I → Piece k m → ℝ) :
    ∃ t, t ≤ m ∧ (∀ g : Fin k × Fin m, ∃! p, g ∈ strip m t p) ∧
      ∀ b, Fintype.card I ≤ 2 * (univ.filter fun i => Backs (v i) t b).card := by
  obtain ⟨t,ht,h⟩ := EfRowVote.majority hk v
  exact ⟨t,ht,sides_cover t,h⟩
