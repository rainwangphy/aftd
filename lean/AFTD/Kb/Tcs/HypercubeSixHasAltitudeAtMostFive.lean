import AFTD.Prelude
import AFTD.Kb.Tcs.HasIncreasingPath
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.IsIncreasingWalk
import AFTD.Kb.Tcs.HasAltitudeAtMost

/-!
# hypercube_six_has_altitude_at_most_five

Topic: graphs   Node: 52e8f2f79ac2

Provenance: formalization of a published result. Source: arXiv:2612.43876, Theorem 5 -- Altitude of Hypercubes: A Counterexample to the Conjecture and an Improved Upper Bound

The 6-dimensional Boolean hypercube graph boolean_hypercube_graph 6 has altitude at most 5, meaning hasAltitudeAtMost (boolean_hypercube_graph 6) 5 holds.
-/

namespace CubeSix

abbrev V := Fin 6 → Bool
abbrev G := boolean_hypercube_graph 6

def flip (u : V) (i : Fin 6) : V := fun j => if j = i then !(u j) else u j

@[simp] lemma flip_flip (u : V) (i : Fin 6) : flip (flip u i) i = u := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

lemma flip_inj (u : V) : Function.Injective (flip u) := by
  intro i j e
  by_contra ne
  have h := congrFun e i
  simp [flip, ne] at h

lemma flip_adj (u : V) (i : Fin 6) : G.Adj u (flip u i) := by
  change hammingDist u (flip u i) = 1
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i <;> simp [flip, h]

lemma of_adj {u v : V} (a : G.Adj u v) : ∃ i, v = flip u i := by
  change hammingDist u v = 1 at a
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a
  refine ⟨i,?_⟩
  funext j
  have h : u j ≠ v j ↔ j = i := by
    simpa using (Finset.ext_iff.mp hi j)
  by_cases e : j = i
  · have hn := h.mpr e
    simp only [flip,if_pos e]
    cases h1 : u j <;> cases h2 : v j <;> simp [h1,h2] at hn ⊢
  · simpa [flip,e] using (not_not.mp (mt h.mp e)).symm

end CubeSix

namespace CubeSix

-- Refine finite integer ranks by assigning disjoint intervals to ranks.
private lemma refine_rank {E : Type*} [Fintype E] (rank : E → ℕ) :
    ∃ σ : E ≃ Fin (Fintype.card E), ∀ x y : E, σ x < σ y → rank x ≤ rank y := by
  classical
  let t := Fintype.equivFin E
  let f (x : E) := rank x * Fintype.card E + (t x).val
  have cmp (x y : E) (h : rank x < rank y) : f x < f y := by
    have h' := Nat.mul_le_mul_right (Fintype.card E) (show Nat.succ (rank x) ≤ rank y from h)
    rw [Nat.succ_mul] at h'
    have lo := (t x).isLt
    unfold f
    omega
  have inj : Function.Injective f := by
    intro x y eq
    have he : rank x = rank y := le_antisymm
      (le_of_not_gt (fun h => (cmp y x h).ne eq.symm))
      (le_of_not_gt (fun h => (cmp x y h).ne eq))
    apply t.injective
    apply Fin.ext
    unfold f at eq
    rw [he] at eq
    exact Nat.add_left_cancel eq
  let _ : LinearOrder E := LinearOrder.lift' f inj
  let e : E ≃o Fin (Fintype.card E) := (monoEquivOfFin E rfl).symm
  refine ⟨e.toEquiv, ?_⟩
  intro x y h
  have h' : f x < f y := (e.lt_iff_lt).mp h
  exact le_of_not_gt (fun hxy => h'.asymm (cmp y x hxy))

-- The two parity bits from the four-coordinate ordering.
private def state4 (u : V) : Bool × Bool := (u 0 != u 2, u 1 != u 3)

private def next4 (s : Bool × Bool) (i : Fin 6) : Bool × Bool :=
  if i = 0 ∨ i = 2 then (!s.1, s.2) else
  if i = 1 ∨ i = 3 then (s.1, !s.2) else s

private def slot (s : Bool × Bool) (i : Fin 6) : ℕ :=
  if i = 0 then (if s.2 then 2 else 5) else
  if i = 1 then (if s.1 then 3 else 7) else
  if i = 2 then (if s.2 then 6 else 1) else
  if i = 3 then (if s.1 then 8 else 4) else
  if i = 4 then 9 else 10

private lemma state4_flip (u : V) (i : Fin 6) :
    state4 (flip u i) = next4 (state4 u) i := by
  fin_cases i <;> simp [state4, flip, next4]

private lemma same_slot : ∀ (s : Bool × Bool) (i : Fin 6),
    slot (next4 s i) i = slot s i := by decide

private lemma slot_bound : ∀ (s : Bool × Bool) (i : Fin 6), slot s i ≤ 10 := by decide

private lemma slot_direction : ∀ (s t : Bool × Bool) (i j : Fin 6),
    slot s i = slot t j → i = j := by decide +kernel

-- Only the four alternating direction patterns from the paper's Table 2
-- survive in the first eight slots.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma four_slots : ∀ (s : Bool × Bool) (i j k l : Fin 6),
    slot s i < slot (next4 s i) j →
    slot (next4 s i) j < slot (next4 (next4 s i) j) k →
    slot (next4 (next4 s i) j) k < slot (next4 (next4 (next4 s i) j) k) l →
    slot (next4 (next4 (next4 s i) j) k) l ≤ 8 → i = k ∧ j = l := by
  decide +kernel

private def directed_slot (u v : V) : ℕ :=
  ∑ i : Fin 6, if v = flip u i then slot (state4 u) i else 0

private lemma directed_slot_eq (u : V) (i : Fin 6) :
    directed_slot u (flip u i) = slot (state4 u) i := by
  unfold directed_slot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have ne : flip u i ≠ flip u j := by
      intro eq
      have g := congrFun eq j
      simp [flip, h] at g
    exact if_neg ne
  · simp

private def edge_slot (e : G.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v => min (directed_slot u v) (directed_slot v u),
    fun _ _ => min_comm _ _⟩ e.val

private def arc {u v : V} (h : G.Adj u v) : G.edgeSet := ⟨s(u,v), h⟩

private lemma slot_arc (u : V) (i : Fin 6) :
    edge_slot (arc (flip_adj u i)) = slot (state4 u) i := by
  have rev := directed_slot_eq (flip u i) i
  rw [flip_flip, state4_flip, same_slot] at rev
  change min (directed_slot u (flip u i)) (directed_slot (flip u i) u) = _
  rw [directed_slot_eq, rev, min_self]

private lemma slot_inc (σ : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (hr : ∀ x y : G.edgeSet, σ x < σ y → edge_slot x ≤ edge_slot y)
    (u : V) (i j : Fin 6)
    (lt : σ (arc (flip_adj u i)) < σ (arc (flip_adj (flip u i) j))) :
    slot (state4 u) i < slot (state4 (flip u i)) j := by
  have cmp := hr _ _ lt
  rw [slot_arc, slot_arc] at cmp
  refine lt_of_le_of_ne cmp ?_
  intro eq
  have ij := slot_direction _ _ _ _ eq
  subst j
  apply lt.ne
  apply congrArg σ
  apply Subtype.ext
  change s(u, flip u i) = s(flip u i, flip (flip u i) i)
  rw [flip_flip]
  exact Sym2.eq_swap

private lemma four_return (u : V) (i j : Fin 6) :
    flip (flip (flip (flip u i) j) i) j = u := by
  have comm : flip (flip u i) j = flip (flip u j) i := by
    funext x
    simp only [flip]
    split_ifs <;> rfl
  rw [comm, flip_flip, flip_flip]

private lemma no_six_steps (σ : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (hr : ∀ x y : G.edgeSet, σ x < σ y → edge_slot x ≤ edge_slot y)
    {a b c d e f g : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f g) (ne : a ≠ e)
    (inc : [σ (arc h1), σ (arc h2), σ (arc h3), σ (arc h4), σ (arc h5),
      σ (arc h6)].Pairwise (· < ·)) : False := by
  obtain ⟨i, rfl⟩ := of_adj h1
  obtain ⟨j, rfl⟩ := of_adj h2
  obtain ⟨k, rfl⟩ := of_adj h3
  obtain ⟨l, rfl⟩ := of_adj h4
  obtain ⟨m, rfl⟩ := of_adj h5
  obtain ⟨n, rfl⟩ := of_adj h6
  simp only [List.pairwise_cons_cons_iff_of_trans] at inc
  obtain ⟨ij, jk, kl, lm, mn, _⟩ := inc
  have h₁ := slot_inc σ hr a i j ij
  have h₂ := slot_inc σ hr (flip a i) j k jk
  have h₃ := slot_inc σ hr (flip (flip a i) j) k l kl
  have h₄ := slot_inc σ hr (flip (flip (flip a i) j) k) l m lm
  have h₅ := slot_inc σ hr (flip (flip (flip (flip a i) j) k) l) m n mn
  have h₆ := slot_bound (state4 (flip (flip (flip (flip (flip a i) j) k) l) m)) n
  simp only [state4_flip] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨rfl, rfl⟩ := four_slots (state4 a) i j k l h₁ h₂ h₃ (by omega)
  exact ne (four_return _ _ _).symm

lemma upper_five : hasAltitudeAtMost G 5 := by
  obtain ⟨σ, hr⟩ := refine_rank edge_slot
  refine ⟨σ, ?_⟩
  rintro ⟨a,g,p,hp,len,inc⟩
  cases p with
  | nil => simp at len
  | @cons _ b _ h1 p =>
    cases p with
    | nil => simp at len
    | @cons _ c _ h2 p =>
      cases p with
      | nil => simp at len
      | @cons _ d _ h3 p =>
        cases p with
        | nil => simp at len
        | @cons _ e _ h4 p =>
          cases p with
          | nil => simp at len
          | @cons _ f _ h5 p =>
            cases p with
            | nil => simp at len
            | @cons _ g _ h6 p =>
              cases p with
              | cons _ _ => simp at len
              | nil =>
                have nd := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at nd
                exact no_six_steps σ hr h1 h2 h3 h4 h5 h6
                  (fun ha => nd.1 (by simp [ha])) inc

end CubeSix

/-- The 6-dimensional Boolean hypercube graph has altitude at most 5. -/
theorem hypercube_six_has_altitude_at_most_five :
    hasAltitudeAtMost (boolean_hypercube_graph 6) 5 := by
  exact CubeSix.upper_five
