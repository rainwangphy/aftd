import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts

/-!
# balanced_chain_splice_packing

Topic: combinatorics   Node: a2c33659bf90

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For a collection of graded paths on a finite state type that is closed under splicing at coincidences, avoidance of every cut of size less than p implies p paths with distinct states at every rank of the window.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_splice_packing {V W : Type} [Fintype V] [DecidableEq V]
    {l u p : ℕ} (le : l ≤ u) (valid : W → Prop) (step : W → ℕ → V)
    (rank : V → ℕ)
    (graded : ∀ a, valid a → ∀ i, l ≤ i → i ≤ u → rank (step a i) = i)
    (splice : ∀ a b, valid a → valid b → ∀ i, l ≤ i → i ≤ u → step a i = step b i →
      ∃ c, valid c ∧ (∀ j, l ≤ j → j ≤ i → step c j = step a j) ∧
        (∀ j, i ≤ j → j ≤ u → step c j = step b j))
    (avoid : ∀ D : Finset V, D.card < p →
      ∃ a, valid a ∧ ∀ i, l ≤ i → i ≤ u → step a i ∉ D) :
    ∃ f : Fin p → W, (∀ i, valid (f i)) ∧
      ∀ j, l ≤ j → j ≤ u → Function.Injective (fun i => step (f i) j) := by
  classical
  let G : SimpleGraph V := ⊤
  let A : Set V := {x | ∃ a, valid a ∧ step a l = x}
  let B : Set V := {y | ∃ a, valid a ∧ step a u = y}
  let E : Finset (V × V) := univ.filter (fun e =>
    ∃ a, valid a ∧ ∃ i, l ≤ i ∧ i < u ∧ step a i = e.1 ∧ step a (i+1) = e.2)
  have large : OP3440.Flow.Large G E A B p := by
    intro D hd
    obtain ⟨a,ha,havoid⟩ := avoid D hd
    have walk (i : ℕ) (hi : i ≤ u) : l ≤ i →
        ∃ w : G.Walk (step a i) (step a u), OP3440.Flow.Allows E w ∧
          ∀ z ∈ w.support, z ∉ D := by
      induction hi using Nat.decreasingInduction with
      | self =>
        intro _
        refine ⟨.nil, by simp [OP3440.Flow.Allows], ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.mem_support_nil_iff.mp hz]
        exact havoid u le le_rfl
      | of_succ i hi ih =>
        intro li
        obtain ⟨w,hw,hD⟩ := ih (by omega)
        have adj : G.Adj (step a i) (step a (i+1)) := by
          change step a i ≠ step a (i+1)
          intro eq
          have h := congrArg rank eq
          rw [graded a ha i li (by omega), graded a ha (i+1) (by omega) hi] at h
          omega
        have edge : (step a i,step a (i+1)) ∈ E :=
          mem_filter.mpr ⟨mem_univ _,a,ha,i,li,hi,rfl,rfl⟩
        refine ⟨w.cons adj, OP3440.Flow.allows_cons.mpr ⟨edge,hw⟩, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact havoid i li (by omega)
        exact hD z hz
    obtain ⟨w,hw,hD⟩ := walk l le le_rfl
    exact ⟨step a l,⟨a,ha,rfl⟩,step a u,⟨a,ha,rfl⟩,w,hw,hD⟩
  have recover : ∀ {x y : V} (w : G.Walk x y), y ∈ B → OP3440.Flow.Allows E w →
      ∃ a, valid a ∧ step a (rank x) = x ∧
        ∀ j, rank x ≤ j → j ≤ u → step a j ∈ w.support := by
    intro x y w
    induction w with
    | @nil x =>
      intro hB _
      obtain ⟨a,ha,he⟩ := hB
      have rx : rank x = u := (congrArg rank he).symm.trans (graded a ha u le le_rfl)
      refine ⟨a,ha,by rw [rx,he],?_⟩
      intro j hj ju
      have eq : j = u := by omega
      rw [eq,he]
      exact SimpleGraph.Walk.start_mem_support _
    | @cons x y z e w ih =>
      intro hB hw
      obtain ⟨edge,hw⟩ := OP3440.Flow.allows_cons.mp hw
      obtain ⟨a,ha,i,li,iu,hx,hy⟩ := (mem_filter.mp edge).2
      change step a i = x at hx
      change step a (i+1) = y at hy
      have rx : rank x = i := (congrArg rank hx).symm.trans (graded a ha i li iu.le)
      have ry : rank y = i+1 :=
        (congrArg rank hy).symm.trans (graded a ha (i+1) (by omega) iu)
      obtain ⟨b,hb,hy',hmem⟩ := ih hB hw
      rw [ry] at hy' hmem
      obtain ⟨c,hc,hpre,hpost⟩ :=
        splice a b ha hb (i+1) (by omega) iu (hy.trans hy'.symm)
      have hfirst : step c i = x := (hpre i li (by omega)).trans hx
      refine ⟨c,hc,by rw [rx,hfirst],?_⟩
      intro j hj ju
      by_cases eq : j = i
      · rw [eq,hfirst]
        exact List.mem_cons_self ..
      rw [hpost j (by omega) ju]
      exact List.mem_cons_of_mem _ (hmem j (by omega) ju)
  obtain ⟨x,y,w,hw,hdis⟩ := OP3440.Flow.pack large
  have family : ∀ t : Fin p, ∃ a, valid a ∧ ∀ j, l ≤ j → j ≤ u → step a j ∈ (w t).support := by
    intro t
    obtain ⟨ha,hb,he,-⟩ := hw t
    obtain ⟨a,ha,heq⟩ := ha
    have rx : rank (x t) = l := (congrArg rank heq).symm.trans (graded a ha l le_rfl le)
    obtain ⟨b,hb,-,hmem⟩ := recover (w t) hb he
    rw [rx] at hmem
    exact ⟨b,hb,hmem⟩
  choose f hf hmem using family
  refine ⟨f,hf,?_⟩
  intro j lj ju s t heq
  change step (f s) j = step (f t) j at heq
  by_contra hne
  exact hdis s t hne (hmem s j lj ju) (heq.symm ▸ hmem t j lj ju)
