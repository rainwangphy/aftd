import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# reefx_with_one_possible_envy

Topic: fair_division   Node: 9352c7fb46c4

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Theorem 5.7 of arXiv:2604.18216 creates critical conflicts for ordinary EFX. Use two partitions of the same complement in different roles to obtain the reverse witnesses of arXiv:2612.44756 Definition 2. This permits any prescribed directed exception by relabeling.

For any three monotone real valuations of any finite number m of goods there exists a complete reverse epistemic EFX allocation. In that same allocation, for every ordered pair of distinct agents i,j except possibly i=1 and j=0, i values her own bundle at least as highly as the bundle of j with any one good deleted.
-/

namespace EpistemicTriple
open Finset
variable {m : ℕ} {a b c : Row m} {P Q C H K : Bag m}

lemma Exact.rotate (h : Exact b c a) : Exact a b c := by
  obtain ⟨P,Q,C,s,p,q,w⟩ := h
  exact ⟨C,P,Q,s.last.swap,w,p.flip,q.flip⟩

lemma realize (s : Split P Q C) :
    ∃ σ : Fin m → Fin 3, bundle_of σ 0 = P ∧ bundle_of σ 1 = Q ∧ bundle_of σ 2 = C := by
  let X : Fin 3 → Bag m := ![P,Q,C]
  have ds : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j ne
    refine disjoint_left.mpr ?_
    intro g h k
    have h' := s g
    fin_cases i <;> fin_cases j <;> simp [X] at h k ne <;> tauto
  have all : ∀ g, ∃ i, g ∈ X i := by
    intro g
    rcases (s g).1 with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨σ,h⟩ := EpistemicBridge.realize X ds all
  exact ⟨σ,h 0,h 1,h 2⟩

lemma switch (ha : is_monotone_valuation a) (hc : is_monotone_valuation c)
    (no : ¬ Exact a b c) (le : a P ≤ a Q)
    (best : ∀ H K, Split H K Q → Seat b K H Q → a H ≤ a P)
    (d : Split H K Q) (h : Seat b H K Q) (k : Seat b K H Q) :
    Seat c Q H K := by
  have hit : Seat a Q H K :=
    Seat.top ha ((best _ _ d k).trans le) ((best _ _ d.swap h).trans le)
  exact (block hc ha (fun e => no e.rotate) d h k (Or.inr hit)).1.top hc

lemma near (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) :
    ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Safe a H K ∧
      Split Q P C ∧ Safe a P Q ∧ Safe b C Q := by
  by_cases e : Exact a b c
  · obtain ⟨H,K,Q,s,h,k,q⟩ := e
    exact ⟨Q,H,K,H,K,s.last.swap,q,k.flip,h.1,s.last.swap,h.2,k.2⟩
  obtain ⟨P,Q,C,s,p,q,w,_,le,⟨H,K,d,h,k⟩,best⟩ := epistemic_blocked_pair a b c ha hb hc e
  have t := switch ha hc e le best d h k
  rcases le_total (a H) (a K) with hle|hle
  · exact ⟨Q,K,H,P,C,d.last.swap.last,t.flip,h.flip,Safe.of_ge ha hle,s.swap,p.1,w.2⟩
  · exact ⟨Q,H,K,P,C,d.last.swap,t,k.flip,Safe.of_ge ha hle,s.swap,p.1,w.2⟩

end EpistemicTriple

open EpistemicTriple

theorem reefx_with_one_possible_envy {m : ℕ} (v : Fin 3 → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ σ : Fin m → Fin 3, is_reefx_allocation v σ ∧
      ∀ i j : Fin 3, i ≠ j → (i ≠ 1 ∨ j ≠ 0) →
        ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i) := by
  obtain ⟨Q,H,K,P,C,d,x,k,h,s,p,w⟩ := near (hv 1) (hv 2) (hv 0)
  obtain ⟨σ,s0,s1,s2⟩ := realize d
  have fair : ∀ i j : Fin 3, i ≠ j → (i ≠ 1 ∨ j ≠ 0) →
      Safe (v i) (bundle_of σ i) (bundle_of σ j) := by
    intro i j ne notpair
    have a := x.1
    have b := x.2
    have e := k.1
    have f := k.2
    fin_cases i <;> fin_cases j <;> simp [s0,s1,s2] at ne notpair ⊢ <;> assumption
  refine ⟨σ,?_,fair⟩
  intro r
  by_cases nr : r = 0
  · subst r
    obtain ⟨τ,t0,t1,t2⟩ := realize s
    refine ⟨τ,t0.trans s0.symm,?_⟩
    intro i ne
    rw [s0]
    fin_cases i <;> simp [t1,t2] at ne ⊢
    · exact p
    · exact w
  exact ⟨σ,rfl,fun i hi => fair i r hi (Or.inr nr)⟩
