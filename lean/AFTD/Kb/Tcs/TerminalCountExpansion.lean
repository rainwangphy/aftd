import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalFitsIffRecordOrder
import AFTD.Kb.Tcs.FixedCoreDwellObservationInversion
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.TerminalPermutationSlotCard

/-!
# terminal_count_expansion

Topic: graphs   Node: 37010b79edf0

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

In a finite tree with a given injective terminal enumeration, suppose each listed terminal has positive attachment multiplicity and its full terminal hull contains all attachment mass. The number of leaf permutations with prescribed growth times and hull sizes expands as a sum over terminal permutations with those sizes, each contributing the product of terminal multiplicities times its dwell kernel.
-/

open Finset SimpleGraph

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q m : ℕ}

noncomputable def terminalMassProduct (a : Fin m → V) (t : Fin q ↪ V) : ℕ :=
  ∏ i, (univ.filter fun j => a j=t i).card

noncomputable def terminalRawCount (G : SimpleGraph V) (a : Fin m → V) (d : Fin q → ℕ)
    (e : dwellSchedule q m) : ℕ := by
  classical
  exact (univ.filter (fun p : Equiv.Perm (Fin m) => terminalScheduledRecord G (fun j => a (p j)) e d)).card

theorem core_dwell_checked_terminal_count_expansion (ht : G.IsTree) (a : Fin m → V) (t : Fin q ↪ V)
    (hd : ∀ i, G.degree (t i)=1) (ha : ∀ i, ∃ l, a l=t i)
    (hfull : ∀ p : Equiv.Perm (Fin q), terminalHullMass G a (fun i => t (p i)) q=m)
    (d : Fin q → ℕ) (e : dwellSchedule q m) :
    terminalRawCount G a d e = ∑ s : Equiv.Perm (Fin q),
      if (fun i : Fin q => (coreDrawHull G (fun j => t (s j)) (i.val+1)).card) = d then
        terminalMassProduct a t * dwellKernel e
          (terminalMassSchedule ht a (fun i => t (s i)) (t.injective.comp s.injective) (fun i => hd (s i))
            (fun i => ha (s i))) else 0 := by
  classical
  let z := fun (s : Equiv.Perm (Fin q)) i => t (s i)
  let D := fun (s : Equiv.Perm (Fin q)) (i : Fin q) => (coreDrawHull G (z s) (i.val+1)).card
  let fits := fun (s : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin m)) => terminalFits G a (z s) e p
  let raw := fun p : Equiv.Perm (Fin m) => terminalScheduledRecord G (fun i => a (p i)) e d
  let start := fun (s : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin m)) =>
    ∀ i, a (p (e.val i)) = t (s i)
  have HR (s : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin m)) :
      fits s p ∧ D s=d ↔ raw p ∧ start s p := by
    simpa only [fits,D,raw,start,z,funext_iff] using
      terminalFits_iff_record_order ht a (z s) (t.injective.comp s.injective) (fun i => hd (s i)) e p d
  have classified (p : Equiv.Perm (Fin m)) :
      (if raw p then 1 else 0 : ℕ) = ∑ s : Equiv.Perm (Fin q), if fits s p ∧ D s=d then 1 else 0 := by
    by_cases H : raw p
    · have ha' (i : Fin q) : ∃ j, a (p j)=t i := by
        obtain ⟨j,hj⟩ := ha i
        exact ⟨p.symm j,by simpa using hj⟩
      obtain ⟨s,hs⟩ := terminal_order_of_observed_growth ht t hd _ ha' e H.1
      have hgood := (HR s p).mpr ⟨H,hs⟩
      rw [if_pos H,sum_eq_single s,if_pos hgood]
      · intro s' _ hne
        rw [if_neg]
        intro hh
        apply hne
        apply Equiv.ext
        intro i; exact t.injective (((HR s' p).mp hh).2 i |>.symm.trans (hs i))
      · simp
    · have hbad (s : Equiv.Perm (Fin q)) : ¬(fits s p ∧ D s=d) := fun hh => H ((HR s p).mp hh).1
      simp [H,hbad]
  unfold terminalRawCount
  change (univ.filter raw).card = _
  rw [Finset.card_filter]
  change (∑ p : Equiv.Perm (Fin m), if raw p then 1 else (0:ℕ)) = _
  rw [sum_congr rfl (fun p (_ : p ∈ univ) => classified p)]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases he : D s=d
  · rw [if_pos he]
    simp only [he,and_true,←Finset.card_filter]
    have hprod : (∏ i, (univ.filter (fun j => a j=z s i)).card) = terminalMassProduct a t :=
      Equiv.prod_comp s (fun k => (univ.filter fun l => a l=t k).card)
    have hh := terminal_permutation_slot_card ht a (z s) (t.injective.comp s.injective)
      (fun i => hd (s i)) (fun i => ha (s i)) (hfull s) e
    rw [hprod] at hh
    convert hh using 1
    apply congrArg Finset.card
    apply congrArg (fun h : DecidablePred (fits s) => @Finset.filter _ (fits s) h univ)
    exact Subsingleton.elim _ _
  · rw [if_neg he]
    simp [he]

end

open Finset SimpleGraph in
theorem terminal_count_expansion {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q m : ℕ} (ht : G.IsTree) (a : Fin m → V) (t : Fin q ↪ V)
    (hd : ∀ i, G.degree (t i)=1) (ha : ∀ i, ∃ l, a l=t i)
    (hfull : ∀ p : Equiv.Perm (Fin q), terminalHullMass G a (fun i => t (p i)) q=m)
    (d : Fin q → ℕ) (e : dwellSchedule q m) :
    terminalRawCount G a d e = ∑ s : Equiv.Perm (Fin q),
      if (fun i : Fin q => (coreDrawHull G (fun j => t (s j)) (i.val+1)).card) = d then
        terminalMassProduct a t * dwellKernel e
          (terminalMassSchedule ht a (fun i => t (s i)) (t.injective.comp s.injective) (fun i => hd (s i))
            (fun i => ha (s i))) else 0 := by
  exact core_dwell_checked_terminal_count_expansion ht a t hd ha hfull d e
