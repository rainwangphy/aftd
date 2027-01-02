import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_block_reversal

Topic: combinatorics   Node: 9effb6477a73

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Given a word w, two distinct labels x,y in S and a label r outside S, there is an order on S such that every extension avoiding the reversal of w on x,y,r has one of at most two orders on S plus r.
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint

namespace UBloom

private lemma two_codes {n : ℕ} (S : Pool n) (valid flag : Word n → Prop)
    (link : ∀ a b, valid a → valid b → (flag a ↔ flag b) → Same a b S) :
    ∃ q d : Word n, ∀ a, valid a → Same a q S ∨ Same a d S := by
  classical
  have pick (c : Prop) : ∃ q : Word n, ∀ a, valid a → (flag a ↔ c) → Same a q S := by
    by_cases h : ∃ b, valid b ∧ (flag b ↔ c)
    · obtain ⟨b,hb,cb⟩ := h
      exact ⟨b,fun a ha ca => link a b ha hb (ca.trans cb.symm)⟩
    exact ⟨1,fun a ha ca => (h ⟨a,ha,ca⟩).elim⟩
  obtain ⟨q,hq⟩ := pick True
  obtain ⟨d,hd⟩ := pick False
  refine ⟨q,d,fun a ha => ?_⟩
  by_cases h : flag a
  · exact Or.inl (hq a ha (iff_of_true h trivial))
  · exact Or.inr (hd a ha (iff_of_false h id))

-- If an endpoint separates r from i in both rows, the order of r and i is fixed.
private lemma separated {n : ℕ} {a b : Word n} {r i z : Fin n} {P : Prop}
    (same : Side a b r z) (left : pos a i < pos a z ↔ P)
    (right : pos b i < pos b z ↔ P) (bad : ¬ (pos a r < pos a z ↔ P)) :
    Side a b r i := by
  unfold Side at same ⊢
  by_cases h : P
  · have l := left.mpr h
    have u := right.mpr h
    have g : ¬ pos a r < pos a z := fun e => bad (iff_of_true e h)
    omega
  · have l := mt left.mp h
    have u := mt right.mp h
    have g : pos a r < pos a z := by
      by_contra e
      exact bad (iff_of_false e h)
    omega

-- Reverse x,y, and put the rest of S in the gap where r would give the reversed triple.
private lemma block_sorted {n : ℕ} (w : Word n) (S : Pool n) (x y r : Fin n)
    (hx : x ∈ S) (hy : y ∈ S) (hr : r ∉ S) (lt : pos w y < pos w x) :
    ∃ p q d : Word n, ∀ a : Word n, Same a p S →
      ¬ (∀ i ∈ ({x,y,r} : Pool n), ∀ j ∈ ({x,y,r} : Pool n),
          pos a i < pos a j ↔ pos w j < pos w i) →
      Same a q (insert r S) ∨ Same a d (insert r S) := by
  let key (i : Fin n) := if i = x ∨ i = y then n - pos w i else n - pos w r
  obtain ⟨p,hp⟩ := UChart.realizing key
  have lim (z : Fin n) : pos w z < n := (w.symm z).isLt
  have pxy : pos p x < pos p y := by
    apply hp
    have := lim x
    simp only [key,true_or,or_true,if_true]
    omega
  have mid (i : Fin n) (ix : i ≠ x) (iy : i ≠ y)
      (z : Fin n) (hz : z = x ∨ z = y) (zs : z ∈ S) :
      pos p i < pos p z ↔ pos w z < pos w r := by
    have nz := npos w hr zs
    have s := lim z
    have t := lim r
    have u : key i = n - pos w r := if_neg (not_or.mpr ⟨ix,iy⟩)
    have v : key z = n - pos w z := if_pos hz
    constructor
    · intro h
      by_contra hn
      exact h.asymm (hp z i (by rw [u,v]; omega))
    · exact fun h => hp i z (by rw [u,v]; omega)
  let valid (a : Word n) := Same a p S ∧
    ¬ ((pos a r < pos a x ↔ pos w x < pos w r) ∧
       (pos a r < pos a y ↔ pos w y < pos w r))
  -- Of the three possible slots relative to x,y, one is excluded.
  let flag (a : Word n) :=
    if pos w x < pos w r then pos a r < pos a y else pos a r < pos a x
  have link (a b : Word n) (va : valid a) (vb : valid b) (e : flag a ↔ flag b) :
      Same a b (insert r S) := by
    obtain ⟨ap,na⟩ := va
    obtain ⟨bp,nb⟩ := vb
    have ordA := (ap x hx y hy).mpr pxy
    have ordB := (bp x hx y hy).mpr pxy
    have sides : Side a b r x ∧ Side a b r y := by
      unfold Side
      by_cases cut : pos w x < pos w r
      · simp only [flag,if_pos cut] at e
        omega
      · simp only [flag,if_neg cut] at e
        omega
    refine UPoint.ins (ap.trans bp.symm) ?_
    intro i hi
    by_cases ix : i = x
    · subst i
      exact sides.1
    by_cases iy : i = y
    · subst i
      exact sides.2
    have mx := mid i ix iy x (Or.inl rfl) hx
    have my := mid i ix iy y (Or.inr rfl) hy
    rcases not_and_or.mp na with nx|ny
    · exact separated sides.1 ((ap i hi x hx).trans mx) ((bp i hi x hx).trans mx) nx
    · exact separated sides.2 ((ap i hi y hy).trans my) ((bp i hi y hy).trans my) ny
  obtain ⟨q,d,cover⟩ := two_codes (insert r S) valid flag link
  refine ⟨p,q,d,fun a ap bad => cover a ⟨ap,?_⟩⟩
  rintro ⟨ax,ay⟩
  apply bad
  have ord := (ap x hx y hy).mpr pxy
  have arx := npos a hr hx
  have ary := npos a hr hy
  have wrx := npos w hr hx
  have wry := npos w hr hy
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega

end UBloom

theorem ulam_block_reversal {n : ℕ} (w : Word n) (S : Pool n) (x y r : Fin n)
    (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) (hr : r ∉ S) :
    ∃ p q d : Word n, ∀ a : Word n, Same a p S →
      ¬ (∀ i ∈ ({x,y,r} : Pool n), ∀ j ∈ ({x,y,r} : Pool n),
          pos a i < pos a j ↔ pos w j < pos w i) →
      Same a q (insert r S) ∨ Same a d (insert r S) := by
  rcases lt_trichotomy (pos w y) (pos w x) with lt|eq|lt
  · exact UBloom.block_sorted w S x y r hx hy hr lt
  · exact (xy (pos_inj w eq.symm)).elim
  · rw [show ({x,y,r} : Pool n) = {y,x,r} by ext; simp [or_left_comm]]
    exact UBloom.block_sorted w S y x r hy hx hr lt
