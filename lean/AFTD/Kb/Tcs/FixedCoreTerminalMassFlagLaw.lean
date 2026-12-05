import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TerminalCountExpansion
import AFTD.Kb.Tcs.FixedCoreDwellObservationInversion
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.TerminalPermutationSlotCard
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TerminalFitsIffRecordOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# fixed_core_terminal_mass_flag_law

Topic: graphs   Node: 71d39e179fbb

Provenance: formalization of a published result. Source: arXiv:2612.02091v1, Corollary 4.6. The number of vertices of a nonempty tree is one plus its number of edges, and multiplication by the common leaf number converts probability mass to integer leaf count.

Let K be a finite known tree on at least two vertices, t an injective enumeration of exactly its degree-one vertices, and a,b two placements of m labelled leaves with every terminal represented. If their full subtree-length record counts agree, then for each prescribed sequence of pairs the numbers of permutations of the q distinct terminals yielding that sequence agree. The jth pair, for 1 through q, consists of the number of vertices in the hull of the first j terminals and the number of all attached leaves whose attachment vertices lie in that hull. A singleton hull includes just its terminal.
-/

noncomputable def fixed_core_terminal_flag_count {v m q : ℕ}
    (K : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (f : ℕ → ℕ × ℕ) : ℕ := by
  classical
  let hull (p : Equiv.Perm (Fin q)) (j : ℕ) := Finset.univ.filter (fun x : Fin v =>
    ∃ i k : Fin q, i.val < j ∧ k.val < j ∧
      K.dist (t (p i)) x + K.dist x (t (p k)) = K.dist (t (p i)) (t (p k)))
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin q) =>
    ∀ j, 1 ≤ j → j ≤ q → ((hull p j).card,
      (Finset.univ.filter (fun i : Fin m => a i ∈ hull p j)).card) = f j)).card

open Finset SimpleGraph
open scoped Classical

theorem terminal_filter_card_relabel {I : Type*} [Fintype I]
    (P Q : I → Prop) (dP : DecidablePred P) (dQ : DecidablePred Q) (E : Equiv.Perm I)
    (he : ∀ i, Q (E i) ↔ P i) :
    (@Finset.filter _ P dP univ).card = (@Finset.filter _ Q dQ univ).card := by
  letI := dP
  letI := dQ
  apply card_bij (fun i _ => E i)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(he i).mpr (mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact E.injective h
  · intro b hb
    refine ⟨E.symm b,mem_filter.mpr ⟨mem_univ _,(he _).mp ?_⟩,E.apply_symm_apply _⟩
    simpa using (mem_filter.mp hb).2

theorem terminal_flag_count_hull_description {v m q : ℕ} (G : SimpleGraph (Fin v))
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (f : ℕ → ℕ × ℕ) :
    fixed_core_terminal_flag_count G t a f =
      (univ.filter (fun p : Equiv.Perm (Fin q) => ∀ j, 1 ≤ j → j ≤ q →
        ((coreDrawHull G (fun i => t (p i)) j).card,terminalHullMass G a (fun i => t (p i)) j) = f j)).card := by
  classical
  unfold fixed_core_terminal_flag_count
  have H (p : Equiv.Perm (Fin q)) (j : ℕ) :
      (univ.filter (fun x : Fin v => ∃ i k : Fin q, i.val < j ∧ k.val < j ∧
        G.dist (t (p i)) x + G.dist x (t (p k)) = G.dist (t (p i)) (t (p k)))) =
      coreDrawHull G (fun i => t (p i)) j := by
    ext x
    simp only [mem_filter,mem_univ,true_and,coreDrawHull,tree_metric_hull_mem,coreDrawPrefix_mem]
    constructor
    · rintro ⟨i,k,hi,hk,h⟩; exact ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,h⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨k,hk,rfl⟩,h⟩; exact ⟨i,k,hi,hk,h⟩
  simp only [H,terminalHullMass]
  apply terminal_filter_card_relabel _ _ _ _ (Equiv.refl _)
  intro p
  change (∀ j, _ → _ → _) ↔ ∀ j, _ → _ → _
  apply forall_congr' (fun j => ?_)
  apply imp_congr_right (fun _ => ?_)
  apply imp_congr_right (fun _ => ?_)
  congr! <;> first | apply Subsingleton.elim | rfl

theorem terminal_raw_of_record_law {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a b : Fin m → Fin v) (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w)
    (d : Fin q → ℕ) (e : dwellSchedule q m) : terminalRawCount G a d e = terminalRawCount G b d e := by
  classical
  obtain ⟨E,hE⟩ := fixed_core_hull_record_coupling G ht a b hlaw
  let P (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) := terminalScheduledRecord G (fun i => c (p i)) e d
  have he (p : Equiv.Perm (Fin m)) : P b (E p) ↔ P a p := by
    unfold P terminalScheduledRecord
    have eq1 (j : Fin m) := hE p (j.val+1) j.isLt
    have eq0 (j : Fin m) := hE p j.val j.isLt.le
    simp only [eq1,eq0]
  unfold terminalRawCount
  change (univ.filter (P a)).card = (univ.filter (P b)).card
  rw [Finset.card_filter,Finset.card_filter]
  calc _ = ∑ p, if P b (E p) then 1 else (0:ℕ) :=
            sum_congr rfl fun p _ => by rw [he]
       _ = _ := Equiv.sum_comp E (fun p => if P b p then 1 else (0:ℕ))

theorem fixed_core_terminal_mass_flag_law {v m q : ℕ} (hv : 2 ≤ v)
    (K : SimpleGraph (Fin v)) [DecidableRel K.Adj] (ht : K.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x, K.degree x = 1 ↔ ∃ z, t z = x)
    (a b : Fin m → Fin v) (ha : ∀ z, ∃ i, a i = t z)
    (hb : ∀ z, ∃ i, b i = t z)
    (hlaw : ∀ w, fixed_core_record_count K a w = fixed_core_record_count K b w) :
    ∀ f : ℕ → ℕ × ℕ, fixed_core_terminal_flag_count K t a f =
      fixed_core_terminal_flag_count K t b f := by
  classical
  by_cases hq : q=0
  · subst q
    intro f
    simp [fixed_core_terminal_flag_count]
  have hd (i : Fin q) := (henum (t i)).mpr ⟨i,rfl⟩
  let z (p : Equiv.Perm (Fin q)) i := t (p i)
  let D (p : Equiv.Perm (Fin q)) (i : Fin q) := (coreDrawHull K (z p) (i.val+1)).card
  let U (c : Fin m → Fin v) (h : ∀ i, ∃ l, c l=t i) (p : Equiv.Perm (Fin q)) :=
    terminalMassSchedule ht c (z p) (t.injective.comp p.injective) (fun i => hd (p i)) (fun i => h (p i))
  have full (c : Fin m → Fin v) (p : Equiv.Perm (Fin q)) : terminalHullMass K c (z p) q=m := by
    have nz : (coreDrawPrefix (z p) q).Nonempty := by
      let j : Fin q := ⟨0,by omega⟩
      exact ⟨_,(coreDrawPrefix_mem ..).mpr ⟨j,j.isLt,rfl⟩⟩
    have cover (x) (h : K.degree x=1) : x ∈ coreDrawPrefix (z p) q := by
      obtain ⟨i,rfl⟩ := (henum x).mp h
      exact (coreDrawPrefix_mem ..).mpr ⟨p.symm i,(p.symm i).isLt,by simp [z]⟩
    simp [terminalHullMass,coreDrawHull,tree_metric_hull_of_all_terminals ht nz cover]
  have hc : 0 < terminalMassProduct a t := by
    unfold terminalMassProduct
    apply prod_pos
    intro i _
    obtain ⟨l,hl⟩ := ha i
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have counts (d : Fin q → ℕ) (e : dwellSchedule q m) :
      (∑ p, if D p=d then terminalMassProduct a t*dwellKernel e (U a ha p) else 0) =
        ∑ p, if D p=d then terminalMassProduct b t*dwellKernel e (U b hb p) else 0 := by
    exact (terminal_count_expansion ht a t hd ha (full a) d e).symm.trans
      ((terminal_raw_of_record_law K ht a b hlaw d e).trans
      (terminal_count_expansion ht b t hd hb (full b) d e))
  obtain ⟨E,hE⟩ := fixed_core_dwell_observation_inversion D (U a ha) (U b hb) hc counts
  have pair (p : Equiv.Perm (Fin q)) (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ q) :
      ((coreDrawHull K (z (E p)) j).card,terminalHullMass K b (z (E p)) j) =
      ((coreDrawHull K (z p) j).card,terminalHullMass K a (z p) j) := by
    apply Prod.ext
    · let k : Fin q := ⟨j-1,by omega⟩
      have hh := congrFun (hE p).1 k
      change (coreDrawHull K (z (E p)) ((j-1)+1)).card = (coreDrawHull K (z p) ((j-1)+1)).card at hh
      rwa [show j-1+1=j by omega] at hh
    · by_cases hjq : j < q
      · let k : Fin q := ⟨j,hjq⟩
        exact congrArg (fun u : dwellSchedule q m => (u.val k).val) (hE p).2
      · have hjq' : j=q := by omega
        simp [hjq',full]
  intro f
  rw [terminal_flag_count_hull_description,terminal_flag_count_hull_description]
  let test (c : Fin m → Fin v) (p : Equiv.Perm (Fin q)) := ∀ j, 1 ≤ j → j ≤ q →
    ((coreDrawHull K (z p) j).card,terminalHullMass K c (z p) j)=f j
  have he (p : Equiv.Perm (Fin q)) : test b (E p) ↔ test a p := by
    constructor <;> intro h j hj hm
    · rw [←pair p j hj hm]; exact h j hj hm
    · rw [pair p j hj hm]; exact h j hj hm
  exact terminal_filter_card_relabel (test a) (test b) _ _ E he
