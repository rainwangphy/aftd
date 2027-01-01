import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.Bit

/-!
# reefx_only_one_universal_seat

Topic: fair_division   Node: bb733935cd43

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Experiments 97589, 97592 and 97612. Completion alone can eliminate the guarantee of all but one universally reversible slot, even without requiring forward certificates.

There exists a profile of three nonnegative monotone real valuations on five goods with both of the following properties. There exists an ordinary EFX allocation of all five goods, meaning that each agent weakly prefers her own bundle to each one-good deletion of each rival bundle. For every complete allocation satisfying reverse epistemic EFX and every index e among the three agents, there exist indices j and r among those agents with j distinct from e such that there is no complete allocation giving the original bundle of j to r in which every agent other than r weakly prefers her assigned bundle to every one-good deletion of that bundle of j.
-/

namespace ThreeTokens
open Finset EpistemicTriple
open CutFailure (code remove unique bound bit sweep swept)
set_option maxHeartbeats 800000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x33223310222210103322331022221010
    else if i.val = 1 then 0x33332120212021203333212021202120
    else 0x32313230221122003231323022112200 : ℕ) >>> (4*s)) % 16
def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x33223310222210103322301022201000
    else if i.val = 1 then 0x33332120212021203330212021202000
    else 0x32313230221122003231320022102000 : ℕ) >>> (4*s)) % 16
lemma cert : ∀ i : Fin 3, ∀ s : Fin 32,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 5, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 5, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 5) : ℝ := val i (code S)

lemma mono (i : Fin 3) : is_monotone_valuation (row i) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T st
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm st e]
    obtain ⟨a,ht,hs⟩ := not_subset.mp e
    have sub : S ⊆ T.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact hs hb,st hb⟩
    apply (ih _ (erase_ssubset ht) sub).trans
    have u := cert i ⟨code T,bound _⟩
    have d := (u.2.1 a ((bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 5) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 5) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]

def D (i : Fin 3) (x : ℕ) : Bool :=
  (if i.val = 0 then 0x1131117 else if i.val = 1 then 0x1070317 else (0x1150517 : ℕ)).testBit x

def U (x : ℕ) := D 0 x && D 1 x && D 2 x

def audit (x y z : ℕ) :=
  (!(cut 1 x ≤ val 1 y && cut 2 x ≤ val 2 z) || D 0 x) &&
  (!(cut 0 y ≤ val 0 x && cut 2 y ≤ val 2 z) || D 1 y) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || D 2 z) &&
  !(D 0 x && D 1 y && D 2 z && ((U x && U y) || (U y && U z) || (U z && U x)))

lemma ok : sweep audit 5 0 0 0 = true := by decide +kernel

lemma parts (τ : Fin 5 → Fin 3) :
    Split (bundle_of τ 0) (bundle_of τ 1) (bundle_of τ 2) := by
  intro g
  simp only [bundle_of,mem_filter,mem_univ,true_and]
  generalize τ g = i
  fin_cases i <;> decide

def can (i : Fin 3) (S : Bag 5) : Prop :=
  ∃ τ : Fin 5 → Fin 3, bundle_of τ i = S ∧
    ∀ j, j ≠ i → ∀ g ∈ S, row j (S.erase g) ≤ row j (bundle_of τ j)

lemma test {i : Fin 3} {S : Bag 5} (h : can i S) : D i (code S) = true := by
  obtain ⟨τ,rfl,h⟩ := h
  have w := swept (parts τ) audit ok
  simp only [audit,Bool.and_eq_true] at w
  have c (j) (ne : j ≠ i) := (safe j _ _).mp (h j ne)
  have result (a b : Prop) [Decidable a] [Decidable b] (d : Bool)
      (h : (!(decide a && decide b) || d) = true) (p : a) (q : b) : d = true := by
    simpa [p,q] using h
  fin_cases i
  · exact result _ _ _ w.1.1.1 (c 1 (by decide)) (c 2 (by decide))
  · exact result _ _ _ w.1.1.2 (c 0 (by decide)) (c 2 (by decide))
  · exact result _ _ _ w.1.2 (c 0 (by decide)) (c 1 (by decide))

lemma actual : Exact (row 0) (row 1) (row 2) := by
  let A : Bag 5 := {2}
  let B : Bag 5 := {0,4}
  let C : Bag 5 := {1,3}
  have a : code A = 4 := unique (by decide) (by decide +kernel)
  have b : code B = 17 := unique (by decide) (by decide +kernel)
  have c : code C = 10 := unique (by decide) (by decide +kernel)
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  all_goals rw [seat,a,b,c]; decide +kernel

end ThreeTokens
open ThreeTokens EpistemicTriple
open CutFailure (code swept)

theorem reefx_only_one_universal_seat :
    ∃ v : Fin 3 → Finset (Fin 5) → ℝ, (∀ i, is_monotone_valuation (v i)) ∧
      Exact (v 0) (v 1) (v 2) ∧ ∀ σ : Fin 5 → Fin 3, is_reefx_allocation v σ →
      ∀ e : Fin 3, ∃ j, j ≠ e ∧ ∃ r, ¬ ∃ τ : Fin 5 → Fin 3, bundle_of τ r = bundle_of σ j ∧
        ∀ i, i ≠ r → ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of τ i) := by
  refine ⟨row,mono,actual,?_⟩
  intro σ h e
  by_contra no
  have all (j) (hj : j ≠ e) : U (code (bundle_of σ j)) = true := by
    have entire (r) : can r (bundle_of σ j) := by
      by_contra fail
      exact no ⟨j,hj,r,fail⟩
    simp [U,test (entire 0),test (entire 1),test (entire 2)]
  have each (i) := test (show can i (bundle_of σ i) from h i)
  have a := swept (parts σ) audit ok
  simp only [audit,Bool.and_eq_true] at a
  have z := a.2
  fin_cases e
  · simp [each,all 1 (by decide),all 2 (by decide)] at z
  · simp [each,all 0 (by decide),all 2 (by decide)] at z
  · simp [each,all 0 (by decide),all 1 (by decide)] at z
