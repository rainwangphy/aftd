import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.TerminalPermutationSlotCard
import AFTD.Kb.Tcs.TerminalCountExpansion
import AFTD.Kb.Tcs.FixedCoreDwellObservationInversion
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FixedCoreRecordCount

/-!
# uniform_spine_prefix_coupling

Topic: graphs   Node: 99a9a946569d

Provenance: helper lemma. Equal-group spine application of arXiv:2612.02091v1, Corollary 4.6, with the path orientation ambiguity of Theorem G.4.

For any finite tree on at least two vertices with an enumerated terminal set, two placements positive on the terminals and giving the same complete leaf length law admit a bijection on terminal orders preserving both their prefix hull size and attachment mass at every positive prefix.
-/

open Finset SimpleGraph
open scoped Classical

noncomputable def spinePrefixPair {v m q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (p : Equiv.Perm (Fin q)) (j : ℕ) : ℕ × ℕ :=
  ((coreDrawHull G (fun i => t (p i)) j).card,terminalHullMass G a (fun i => t (p i)) j)

open Finset SimpleGraph in
theorem uniform_spine_prefix_coupling {v m q : ℕ} (hv : 2 ≤ v)
    (K : SimpleGraph (Fin v)) [DecidableRel K.Adj] (ht : K.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x, K.degree x=1 ↔ ∃ z, t z=x)
    (a b : Fin m → Fin v) (ha : ∀ z, ∃ i, a i=t z) (hb : ∀ z, ∃ i, b i=t z)
    (hlaw : ∀ w, fixed_core_record_count K a w = fixed_core_record_count K b w) :
    ∃ E : Equiv.Perm (Equiv.Perm (Fin q)), ∀ p j, 1 ≤ j → j ≤ q →
      spinePrefixPair K t b (E p) j = spinePrefixPair K t a p j := by
  classical
  by_cases hq : q = 0
  · subst q
    exact ⟨1, fun p j hj hj0 => by omega⟩
  have hd (i : Fin q) := (henum (t i)).mpr ⟨i, rfl⟩
  let z (p : Equiv.Perm (Fin q)) i := t (p i)
  let D (p : Equiv.Perm (Fin q)) (i : Fin q) := (coreDrawHull K (z p) (i.val+1)).card
  let U (c : Fin m → Fin v) (h : ∀ i, ∃ l, c l = t i) (p : Equiv.Perm (Fin q)) :=
    terminalMassSchedule ht c (z p) (t.injective.comp p.injective) (fun i => hd (p i)) (fun i => h (p i))
  have full (c : Fin m → Fin v) (p : Equiv.Perm (Fin q)) : terminalHullMass K c (z p) q = m := by
    have nz : (coreDrawPrefix (z p) q).Nonempty := by
      let j : Fin q := ⟨0, by omega⟩
      exact ⟨_, (coreDrawPrefix_mem ..).mpr ⟨j, j.isLt, rfl⟩⟩
    have cover (x) (h : K.degree x = 1) : x ∈ coreDrawPrefix (z p) q := by
      obtain ⟨i, rfl⟩ := (henum x).mp h
      exact (coreDrawPrefix_mem ..).mpr ⟨p.symm i, (p.symm i).isLt, by simp [z]⟩
    simp [terminalHullMass, coreDrawHull, tree_metric_hull_of_all_terminals ht nz cover]
  have hc : 0 < terminalMassProduct a t := by
    unfold terminalMassProduct
    apply prod_pos
    intro i _
    obtain ⟨l, hl⟩ := ha i
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
  have counts (d : Fin q → ℕ) (e : dwellSchedule q m) :
      (∑ p, if D p=d then terminalMassProduct a t*dwellKernel e (U a ha p) else 0) =
        ∑ p, if D p=d then terminalMassProduct b t*dwellKernel e (U b hb p) else 0 := by
    exact (terminal_count_expansion ht a t hd ha (full a) d e).symm.trans
      ((terminal_raw_of_record_law K ht a b hlaw d e).trans
      (terminal_count_expansion ht b t hd hb (full b) d e))
  obtain ⟨E,hE⟩ := fixed_core_dwell_observation_inversion D (U a ha) (U b hb) hc counts
  have pair (p : Equiv.Perm (Fin q)) (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ q) :
      ((coreDrawHull K (z (E p)) j).card, terminalHullMass K b (z (E p)) j) =
      ((coreDrawHull K (z p) j).card, terminalHullMass K a (z p) j) := by
    apply Prod.ext
    · let k : Fin q := ⟨j-1, by omega⟩
      have hh := congrFun (hE p).1 k
      change (coreDrawHull K (z (E p)) ((j-1)+1)).card = (coreDrawHull K (z p) ((j-1)+1)).card at hh
      rwa [show j-1+1 = j by omega] at hh
    · by_cases hjq : j < q
      · let k : Fin q := ⟨j, hjq⟩
        exact congrArg (fun u : dwellSchedule q m => (u.val k).val) (hE p).2
      · have hjq' : j = q := by omega
        simp [hjq', full]
  exact ⟨E, fun p j hj hm => by simpa [spinePrefixPair, z] using pair p j hj hm⟩
