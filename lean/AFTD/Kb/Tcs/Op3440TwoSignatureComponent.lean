import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op3440_two_signature_component

Topic: graphs   Node: 1dad205652f5

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2, session 9. Use the original decomposition if the component has a single original color. Otherwise find an edge changing original color on a walk in the component. By induction over reachable vertices the entire component then has only the two signatures at that edge. Choose one coloring by agree and apply op3440_pinned_tour_layout as in op3440_component_signature_obstruction.

Suppose the ends of every link have the same color in some complementary pair. Identify steps with identical colors across all complementary pairs. For each link of opposite original colors, suppose that every neighbor of either of its classes lies in these two classes. Then each component lies in a simple circuit.
-/

def op3440_two_signature_component_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (x y : Bool × V) : Prop :=
  ∀ A, OP3440.Sig.valid s A → A x = A y

theorem op3440_two_signature_component_color_eq_of_walk {α : Type*} (F : SimpleGraph α) (c : α → Bool) {a : α}
    (h : ∀ x y, F.Adj x y → F.Reachable a x → c x = c y)
    {b : α} (p : F.Walk a b) : c b = c a := by
  revert h
  induction p with
  | nil => intros; rfl
  | @cons u v w adj p' ih =>
    intro h
    have h1 : c u = c v := h u v adj ⟨SimpleGraph.Walk.nil⟩
    have h2 : c w = c v := by
      apply ih
      intro x y hadj hx
      apply h x y hadj
      exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons adj SimpleGraph.Walk.nil⟩ hx
    rw [h2, h1]

theorem op3440_two_signature_component_walk_step {α : Type*} (F : SimpleGraph α) (P : α → Prop)
    (h_step : ∀ u z, P u → F.Adj u z → P z)
    {x b : α} (hx : P x) (p : F.Walk x b) : P b := by
  induction p with
  | nil => exact hx
  | cons adj _ ih =>
    exact ih (h_step _ _ hx adj)

theorem op3440_two_signature_component_all_in_two_classes {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (F : SimpleGraph (Bool × V))
    (close : ∀ x y u z, F.Adj x y → x.1 ≠ y.1 → F.Adj u z →
      (∀ A, OP3440.Sig.valid s A → A x = A u) →
      (∀ A, OP3440.Sig.valid s A → A x = A z) ∨ (∀ A, OP3440.Sig.valid s A → A y = A z))
    {a x0 y0 : Bool × V} (hadj : F.Adj x0 y0) (hne : x0.1 ≠ y0.1)
    (hreach : F.Reachable a x0) :
    ∀ b, F.Reachable a b → op3440_two_signature_component_equiv s x0 b ∨ op3440_two_signature_component_equiv s y0 b := by
  intro b hb
  have h_step : ∀ u z, (op3440_two_signature_component_equiv s x0 u ∨ op3440_two_signature_component_equiv s y0 u) →
      F.Adj u z → (op3440_two_signature_component_equiv s x0 z ∨ op3440_two_signature_component_equiv s y0 z) := by
    intro u z hu hadj_uz
    cases hu with
    | inl hu => exact close x0 y0 u z hadj hne hadj_uz hu
    | inr hu => exact (close y0 x0 u z hadj.symm (Ne.symm hne) hadj_uz hu).symm
  have h_x0_b : F.Reachable x0 b := (SimpleGraph.Reachable.symm hreach).trans hb
  obtain ⟨p⟩ := h_x0_b
  exact op3440_two_signature_component_walk_step F (fun u => op3440_two_signature_component_equiv s x0 u ∨ op3440_two_signature_component_equiv s y0 u)
    h_step (Or.inl (fun _ _ => rfl)) p

theorem op3440_two_signature_component_case1_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (ho : OP3440.Cord.Orders s) (F : SimpleGraph (Bool × V))
    (agree : ∀ x y, F.Adj x y → ∃ A, OP3440.Sig.valid s A ∧ A x = A y)
    (a x0 y0 : Bool × V) (hadj : F.Adj x0 y0)
    (h_two : ∀ b, F.Reachable a b → op3440_two_signature_component_equiv s x0 b ∨ op3440_two_signature_component_equiv s y0 b)
    {x y : Bool × V} (hx : F.Reachable a x) (hy : F.Reachable a y)
    (h_diff : ∀ A, OP3440.Sig.valid s A → A x ≠ A y) : False := by
  have hfst : OP3440.Sig.valid s Prod.fst :=
    Exists.intro a.2 (Exists.intro (OP3440.Cord.pin a.2) ⟨fun d => OP3440.Cord.first s a.2 d, OP3440.Cord.original ho a.2⟩)
  have hx_class := h_two x hx
  have hy_class := h_two y hy
  cases hx_class with
  | inl hx0 =>
    cases hy_class with
    | inl hy0 =>
      have : Prod.fst x = Prod.fst y :=
        (hx0 Prod.fst hfst).symm.trans (hy0 Prod.fst hfst)
      exact h_diff Prod.fst hfst this
    | inr hy0 =>
      obtain ⟨A, hA, hA_eq⟩ := agree x0 y0 hadj
      have : A x = A y :=
        (hx0 A hA).symm.trans (hA_eq.trans (hy0 A hA))
      exact h_diff A hA this
  | inr hx0 =>
    cases hy_class with
    | inl hy0 =>
      obtain ⟨A, hA, hA_eq⟩ := agree x0 y0 hadj
      have : A x = A y :=
        (hx0 A hA).symm.trans (hA_eq.symm.trans (hy0 A hA))
      exact h_diff A hA this
    | inr hy0 =>
      have : Prod.fst x = Prod.fst y :=
        (hx0 Prod.fst hfst).symm.trans (hy0 Prod.fst hfst)
      exact h_diff Prod.fst hfst this

theorem op3440_two_signature_component_case2_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (x0 y0 : Bool × V)
    {x y z : Bool × V}
    (hx : op3440_two_signature_component_equiv s x0 x ∨ op3440_two_signature_component_equiv s y0 x)
    (hy : op3440_two_signature_component_equiv s x0 y ∨ op3440_two_signature_component_equiv s y0 y)
    (hz : op3440_two_signature_component_equiv s x0 z ∨ op3440_two_signature_component_equiv s y0 z)
    (s1 : OP3440.Sig.split (OP3440.Sig.valid s) x y z)
    (s2 : OP3440.Sig.split (OP3440.Sig.valid s) y z x)
    (s3 : OP3440.Sig.split (OP3440.Sig.valid s) z x y) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · obtain ⟨A, hA, hne, -⟩ := s1; exact hne ((hx A hA).symm.trans (hy A hA))
  · obtain ⟨A, hA, hne, -⟩ := s1; exact hne ((hx A hA).symm.trans (hy A hA))
  · obtain ⟨A, hA, hne, -⟩ := s3; exact hne ((hz A hA).symm.trans (hx A hA))
  · obtain ⟨A, hA, hne, -⟩ := s2; exact hne ((hy A hA).symm.trans (hz A hA))
  · obtain ⟨A, hA, hne, -⟩ := s2; exact hne ((hy A hA).symm.trans (hz A hA))
  · obtain ⟨A, hA, hne, -⟩ := s3; exact hne ((hz A hA).symm.trans (hx A hA))
  · obtain ⟨A, hA, hne, -⟩ := s1; exact hne ((hx A hA).symm.trans (hy A hA))
  · obtain ⟨A, hA, hne, -⟩ := s1; exact hne ((hx A hA).symm.trans (hy A hA))

open OP3440.Cord OP3440.Trace OP3440.Sig in
theorem op3440_two_signature_component {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (ho : Orders s) (F : SimpleGraph (Bool × V))
    (agree : ∀ x y, F.Adj x y → ∃ A, valid s A ∧ A x = A y)
    (close : ∀ x y u z, F.Adj x y → x.1 ≠ y.1 → F.Adj u z →
      (∀ A, valid s A → A x = A u) →
      (∀ A, valid s A → A x = A z) ∨ (∀ A, valid s A → A y = A z))
    (a : Bool × V) : inside (stars s) {b | F.Reachable a b} := by
  let K := {b | F.Reachable a b}
  have nk : K.Nonempty := ⟨a, ⟨SimpleGraph.Walk.nil⟩⟩
  by_cases h_edge : ∃ x y, F.Adj x y ∧ F.Reachable a x ∧ x.1 ≠ y.1
  · obtain ⟨x0, y0, hadj, hreach, hne⟩ := h_edge
    have h_two := op3440_two_signature_component_all_in_two_classes s F close hadj hne hreach
    by_contra hbad
    have h_obs := op3440_component_signature_obstruction s ho K nk hbad
    rcases h_obs with (⟨x, hx, y, hy, h_diff⟩ | ⟨x, hx, y, hy, z, hz, s1, s2, s3⟩)
    · exact op3440_two_signature_component_case1_contradiction s ho F agree a x0 y0 hadj h_two hx hy h_diff
    · exact op3440_two_signature_component_case2_contradiction s x0 y0 (h_two x hx) (h_two y hy) (h_two z hz) s1 s2 s3
  · have h_step : ∀ x y, F.Adj x y → F.Reachable a x → (x.1 : Bool) = y.1 := by
      intro x y hadj hx
      by_contra hne
      exact h_edge ⟨x, y, hadj, hx, hne⟩
    have h_mono : ∀ x y : Bool × V, F.Reachable a x → F.Reachable a y → x.1 = y.1 := by
      intro x y ⟨px⟩ ⟨py⟩
      have hx : x.1 = a.1 := op3440_two_signature_component_color_eq_of_walk F Prod.fst h_step px
      have hy : y.1 = a.1 := op3440_two_signature_component_color_eq_of_walk F Prod.fst h_step py
      rw [hx, hy]
    have hfst : valid s Prod.fst :=
      Exists.intro a.2 (Exists.intro (pin a.2) ⟨fun d => first s a.2 d, original ho a.2⟩)
    have hall : ∀ x ∈ K, ∀ y ∈ K, Prod.fst x = Prod.fst y := by
      intro x hx y hy
      exact h_mono x y hx hy
    obtain ⟨r, q, hq, t⟩ := hfst
    obtain ⟨n, x, f, c⟩ := op3440_pinned_tour_layout (stars s) (twice ho) r q hq Prod.fst t (Prod.fst a)
    exact ⟨n, x, f, c.distinct, c.each, c.ne, c.start, c.last, fun e he => c.covers e (hall e he a ⟨SimpleGraph.Walk.nil⟩)⟩
