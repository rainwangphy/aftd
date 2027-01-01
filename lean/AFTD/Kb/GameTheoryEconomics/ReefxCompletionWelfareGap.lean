import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.Tcs.Bit

/-!
# reefx_completion_welfare_gap

Topic: fair_division   Node: a50e0a5b497f

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. A completion obstruction for the disjoint packing route to OP-4721. Use the eight-good cyclic profile from arXiv:2604.18216 Section 3, Theorem 3.4, with a monotone change of levels. The paper rules out ordinary EFX. Here a partial allocation with full maximin shares and common global certificates suffers an unbounded loss in minimum utility even under the weaker requirement of complete REEFX. Experiments 97802, 97803, 97806, 97807, 97808 and 97813.

For every positive real L there exist three monotone nonnegative real valuations on eight indexed goods, each zero at the empty set and each with three-agent maximin share equal to 5 plus L, and three indexed pairwise disjoint bundles A i covering all goods except good seven, with indices starting at zero. Every agent i values A i at least 5 plus L. For all i and j, including equal indices, i values A i at least as much as each one-good deletion of A j. For each i there exists a complete allocation of all eight goods preserving A i such that for each j different from i, agent i weakly prefers A i to every one-good deletion of j's new bundle and j weakly prefers her new bundle to every one-good deletion of A i. This single certificate for both comparisons may depend on i. In every complete reverse epistemic EFX allocation, with arbitrary reassignment of all goods allowed, at least one agent gets value at most 3.
-/

namespace PartialLoss
open Finset EpistemicTriple
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x7777777777776663777777777777666377777777777766636663666366636661666566656665666366656665666566636665666566656663666366636663666177777777777744417777777777774441777777777777444144414441444144415555555555552221555555555555222155555555555522212221222122211110
    else if i.val = 1 then 0x7776777677767773777677767776777377767776777677736666666666663331666666666666555366666666666655536666666666665553666666666666333177747774777477717774777477747771777477747774777144444444444411115552555255525551555255525552555155525552555255512221222122211110
    else 0x7776777677766666777677767776666677767776777666667773777377733331666666666666666666666666666666666666666666666666555355535553333177747774777444447774777477744444777477747774444477717771777111115552555255522221555255525552222155525552555222215551555155511110 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x7777777777776663777777777777666377777777777766636663666366636661666566656665666366656665666566616665666566656661666366616661611077777777777744417777777577754441777777757775444144414441444141105555555555552221555555515551211055555551555121102221211021101000
    else if i.val = 1 then 0x7776777677767773777677767776777377767776777677736666666666663331666666666666555366666666666655516666666666665551666666616661311077747774777477717774777477747551777477747774755144444441444111105552555255525551555255515551511055525551555151102221211021101000
    else 0x7776777677766666777677767776666677767776777666667773777377733331666666666666666666666666666666616666666666666661555355515551311077747774777444447774777477744441777477747774444177717551755111105552555255522221555255515551211055525551555121105551511051101000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 256,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 8, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 8, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 8) : ℝ := val i (code S)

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

lemma safe (i : Fin 3) (S T : Bag 8) :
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

lemma seat (i : Fin 3) (P Q C : Bag 8) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def D (_ : Fin 3) (x : ℕ) : Bool := (0x10000000100010117000101170117177f0117111f111f7fff : ℕ).testBit x

def audit (x y z : ℕ) :=
  (!(cut 1 x ≤ val 1 y && cut 2 x ≤ val 2 z) || D 0 x) &&
  (!(cut 0 y ≤ val 0 x && cut 2 y ≤ val 2 z) || D 1 y) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || D 2 z) &&
  !(D 0 x && D 1 y && D 2 z && (4 ≤ val 0 x && 4 ≤ val 1 y && 4 ≤ val 2 z))

lemma ok : sweep audit 8 0 0 0 = true := by decide +kernel

lemma parts (τ : Fin 8 → Fin 3) :
    Split (bundle_of τ 0) (bundle_of τ 1) (bundle_of τ 2) := by
  intro g
  simp only [bundle_of,mem_filter,mem_univ,true_and]
  generalize τ g = i
  fin_cases i <;> decide

def can (i : Fin 3) (S : Bag 8) : Prop :=
  ∃ τ : Fin 8 → Fin 3, bundle_of τ i = S ∧
    ∀ j, j ≠ i → ∀ g ∈ S, row j (S.erase g) ≤ row j (bundle_of τ j)

lemma test {i : Fin 3} {S : Bag 8} (h : can i S) : D i (code S) = true := by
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


abbrev Alloc := Fin 8 → Fin 3
noncomputable def boost (L u : ℝ) := u + (if 5 ≤ u then L else 0)
noncomputable def v (L : ℝ) (i : Fin 3) (A : Bag 8) := boost L (row i A)
variable {L : ℝ}

lemma incr (hl : 0 < L) : StrictMono (boost L) := by
  intro a b h
  unfold boost
  split_ifs <;> linarith

lemma scaled (hl : 0 < L) (i : Fin 3) (A B : Bag 8) :
    Safe (v L i) A B ↔ cut i (code B) ≤ val i (code A) := by
  rw [← safe]
  simp only [Safe, v, (incr hl).le_iff_le]

def X : Fin 3 → Bag 8 := ![{2,4},{0,5},{1,3,6}]
def indices : Fin 3 → ℕ := ![20,33,74]

lemma codeX (i) : code (X i) = indices i := by
  apply unique
  · exact (by decide +kernel : ∀ j, indices j < 2^8) _
  exact (by decide +kernel : ∀ j, ∀ g : Fin 8, (indices j).testBit g.val = true ↔ g ∈ X j) _

def front : Fin 3 → Alloc :=
  ![![2,2,0,2,0,1,1,1],![1,0,0,0,2,1,2,2],![1,2,0,2,1,0,2,0]]
def slots : Fin 3 → Fin 3 → ℕ :=
  ![![20,224,11],![14,33,208],![164,17,74]]
def witness : Fin 3 → Alloc :=
  ![![1,1,0,2,0,2,1,1],![0,2,1,1,0,2,1,1],![0,2,0,2,1,1,1,1]]
def masks : Fin 3 → Fin 3 → ℕ :=
  ![![20,195,40],![17,204,34],![5,240,10]]

lemma middle (hl : 0 < L) (i : Fin 3) : maximin_share (v L i) 3 = 5 + L := by
  have mid : boost L 5 = 5 + L := by norm_num [boost]
  rw [← mid]
  unfold maximin_share
  apply le_antisymm
  · apply ciSup_le
    intro σ
    obtain ⟨j,_,ne⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({σ 6,σ 7} : Finset (Fin 3))) (t := univ) (by
        have k := card_insert_le (σ 6) ({σ 7} : Finset (Fin 3))
        rw [card_univ,Fintype.card_fin]
        rw [card_singleton] at k
        exact lt_of_le_of_lt k (by decide))
    refine (ciInf_le (Set.finite_range (fun j => v L i (bundle_of σ j))).bddBelow j).trans ?_
    have sub : bundle_of σ j ⊆ ({0,1,2,3,4,5} : Bag 8) := by
      intro g hg
      have h := (mem_filter.mp hg).2
      fin_cases g <;> first | decide | exact (ne (mem_insert.mpr (Or.inl h.symm))).elim |
        exact (ne (mem_insert.mpr (Or.inr (mem_singleton.mpr h.symm)))).elim
    apply (incr hl).monotone
    apply ((mono i).2 _ _ sub).trans
    have eq : code ({0,1,2,3,4,5} : Bag 8) = 63 := unique (by decide) (by decide +kernel)
    unfold row
    rw [eq]
    exact_mod_cast (by decide +kernel : ∀ i : Fin 3, val i 63 ≤ 5) i
  · refine le_trans ?_ (le_ciSup (Set.finite_range
      (fun σ : Alloc => ⨅ j : Fin 3, v L i (bundle_of σ j))).bddAbove (witness i))
    apply le_ciInf
    intro j
    apply (incr hl).monotone
    have eq : code (bundle_of (witness i) j) = masks i j :=
      unique ((by decide +kernel : ∀ i j, masks i j < 2^8) _ _)
        ((by decide +kernel : ∀ i j, ∀ g : Fin 8, (masks i j).testBit g.val = true ↔
          g ∈ bundle_of (witness i) j) _ _)
    unfold row
    rw [eq]
    exact_mod_cast (by decide +kernel : ∀ i j, 5 ≤ val i (masks i j)) i j

lemma low (hl : 0 < L) (σ : Alloc) (back : is_reefx_allocation (v L) σ) :
    ∃ i, v L i (bundle_of σ i) ≤ 3 := by
  have d (i) : D i (code (bundle_of σ i)) = true := by
    obtain ⟨τ,e,h⟩ := back i
    apply test
    exact ⟨τ,e,fun j ne g hg => (incr hl).le_iff_le.mp (h j ne g hg)⟩
  by_contra! big
  have high (i) : 4 ≤ val i (code (bundle_of σ i)) := by
    by_contra! x
    have n : val i (code (bundle_of σ i)) ≤ 3 := by omega
    have k : row i (bundle_of σ i) ≤ 3 := by unfold row; exact_mod_cast n
    exact (big i).not_ge ((incr hl).monotone k |>.trans (by norm_num [boost]))
  have w := swept (parts σ) audit ok
  simp only [audit, Bool.and_eq_true] at w
  have q := w.2
  simp [d,high] at q

end PartialLoss

open PartialLoss EpistemicTriple Finset

theorem reefx_completion_welfare_gap (L : ℝ) (hl : 0 < L) :
    ∃ (w : Fin 3 → Finset (Fin 8) → ℝ) (A : Fin 3 → Finset (Fin 8)),
      (∀ i, is_monotone_valuation (w i) ∧ w i ∅ = 0 ∧ maximin_share (w i) 3 = 5 + L) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ g : Fin 8, (∃ i, g ∈ A i) ↔ g ≠ 7) ∧
      (∀ i, 5 + L ≤ w i (A i)) ∧
      (∀ i j, ∀ g ∈ A j, w i ((A j).erase g) ≤ w i (A i)) ∧
      (∀ i, ∃ τ : Fin 8 → Fin 3, bundle_of τ i = A i ∧
        ∀ j, j ≠ i → (∀ g ∈ bundle_of τ j, w i ((bundle_of τ j).erase g) ≤ w i (A i)) ∧
          ∀ g ∈ A i, w j ((A i).erase g) ≤ w j (bundle_of τ j)) ∧
      ∀ σ : Fin 8 → Fin 3, is_reefx_allocation w σ → ∃ i, w i (bundle_of σ i) ≤ 3 := by
  refine ⟨v L,X,?_,?_,?_,?_,?_,?_,low hl⟩
  · intro i
    refine ⟨⟨?_,fun A B h => (incr hl).monotone ((mono i).2 A B h)⟩,?_,middle hl i⟩
    all_goals
      have e : CutFailure.code (∅ : Bag 8) = 0 := CutFailure.unique (by decide) (by decide +kernel)
      have z : ∀ i, val i 0 = 0 := by decide +kernel
      norm_num [v,boost,row,e,z]
  · intro i j ne
    exact disjoint_left.mpr ((by decide +kernel : ∀ i j, i ≠ j → ∀ g ∈ X i, g ∉ X j) i j ne)
  · decide +kernel
  · intro i
    rw [show (5:ℝ) + L = boost L 5 by norm_num [boost]]
    apply (incr hl).monotone
    unfold row
    rw [codeX]
    exact_mod_cast (by decide +kernel : ∀ i, 5 ≤ val i (indices i)) i
  · intro i j
    apply (scaled hl i (X i) (X j)).mpr
    rw [codeX,codeX]
    exact (by decide +kernel : ∀ i j, cut i (indices j) ≤ val i (indices i)) i j
  · intro i
    refine ⟨front i,(by decide +kernel : ∀ i, bundle_of (front i) i = X i) i,?_⟩
    intro j ne
    have e : CutFailure.code (bundle_of (front i) j) = slots i j :=
      CutFailure.unique ((by decide +kernel : ∀ i j, slots i j < 2^8) _ _)
        ((by decide +kernel : ∀ i j, ∀ g : Fin 8, (slots i j).testBit g.val = true ↔
          g ∈ bundle_of (front i) j) _ _)
    have h : ∀ i j, j ≠ i → cut i (slots i j) ≤ val i (indices i) ∧
        cut j (indices i) ≤ val j (slots i j) := by decide +kernel
    constructor
    · apply (scaled hl i (X i) _).mpr
      rw [codeX,e]
      exact (h i j ne).1
    · apply (scaled hl j _ (X i)).mpr
      rw [codeX,e]
      exact (h i j ne).2
