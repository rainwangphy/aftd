import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# reverse_offer_conflict

Topic: fair_division   Node: a83c13d6683c

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Certificate rule underlying reefx_obstructions and experiments 95893, 95910 and 95917.

Represent each valuation by the highest level of a contained set in a finite list, including the empty set with level zero. A nonnegative common constant may be added to levels at least two. If a target bundle forces each of two distinct observers to reach specified levels after selected deletions, and every pair of qualifying sets outside the target intersects, no superset can have a reverse witness for that target owner.
-/

namespace ReverseOffer
open Finset

abbrev Table (m : ℕ) := Fin 3 → Finset (Finset (Fin m) × ℕ)
variable {m : ℕ} (offers : Table m)

def rank (i : Fin 3) (S : Finset (Fin m)) : ℕ :=
  (offers i).sup fun e => if e.1 ⊆ S then e.2 else 0

noncomputable def liftRank (c : ℝ) (q : ℕ) : ℝ := q + (if 2 ≤ q then c else 0)
noncomputable def val (c : ℝ) (i : Fin 3) (S : Finset (Fin m)) := liftRank c (rank offers i S)

lemma ord {c : ℝ} (hc : 0 ≤ c) : StrictMono (liftRank c) := by
  intro i j h
  have e : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
  unfold liftRank
  split_ifs with a b
  · linarith
  · omega
  · linarith
  · linarith

lemma ranks {i : Fin 3} {S T : Finset (Fin m)} (h : S ⊆ T) : rank offers i S ≤ rank offers i T := by
  unfold rank
  apply Finset.sup_le
  intro e he
  by_cases sub : e.1 ⊆ S
  · simp only [if_pos sub]
    calc
      e.2 = (if e.1 ⊆ T then e.2 else 0) := (if_pos (sub.trans h)).symm
      _ ≤ rank offers i T := le_sup (f := fun q : Finset (Fin m) × ℕ => if q.1 ⊆ T then q.2 else 0) he
  · simp [sub]

lemma attain (zero : ∀ j, (∅,0) ∈ offers j) (i : Fin 3) (S : Finset (Fin m)) :
    ∃ e ∈ offers i, e.1 ⊆ S ∧ rank offers i S ≤ e.2 := by
  let f (e : Finset (Fin m) × ℕ) := if e.1 ⊆ S then e.2 else 0
  have z : ((∅,0) : Finset (Fin m) × ℕ) ∈ offers i := zero i
  obtain ⟨e,he,best⟩ := exists_max_image (offers i) f ⟨_,z⟩
  have b : rank offers i S ≤ f e := Finset.sup_le best
  by_cases sub : e.1 ⊆ S
  · exact ⟨e,he,sub,by simpa [f,sub] using b⟩
  · exact ⟨_,z,empty_subset _,by simpa [f,sub] using b⟩


end ReverseOffer

open ReverseOffer Finset

theorem reverse_offer_conflict {m : ℕ} (offers : ReverseOffer.Table m) (zero : ∀ i, (∅,0) ∈ offers i)
    {c : ℝ} (hc : 0 ≤ c) {σ : Fin m → Fin 3}
    (i j k : Fin 3) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (rev : ∃ Y : Fin m → Fin 3, bundle_of Y i = bundle_of σ i ∧
      ∀ l, l ≠ i → ∀ g ∈ bundle_of σ i, val offers c l ((bundle_of σ i).erase g) ≤ val offers c l (bundle_of Y l))
    (T : Finset (Fin m)) (x y : Fin m) (p q : ℕ)
    (hx : x ∈ T ∧ p ≤ rank offers j (T.erase x))
    (hy : y ∈ T ∧ q ≤ rank offers k (T.erase y))
    (no : ∀ e ∈ offers j, p ≤ e.2 → Disjoint e.1 T →
      ∀ f ∈ offers k, q ≤ f.2 → Disjoint f.1 T → ¬ Disjoint e.1 f.1) :
    ¬ T ⊆ bundle_of σ i := by
  intro sub
  obtain ⟨Y,h,paid⟩ := rev
  have ds (a b : Fin 3) (ne : a ≠ b) : Disjoint (bundle_of Y a) (bundle_of Y b) :=
    disjoint_left.mpr fun _ ha hb => ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have sub' : T ⊆ bundle_of Y i := by rwa [h]
  have get (l) (li : l ≠ i) (g : Fin m) (r : ℕ) (hg : g ∈ T ∧ r ≤ rank offers l (T.erase g)) :
      ∃ e ∈ offers l, r ≤ e.2 ∧ e.1 ⊆ bundle_of Y l := by
    obtain ⟨e,he,inc,z⟩ := attain offers zero l (bundle_of Y l)
    have b : rank offers l ((bundle_of σ i).erase g) ≤ rank offers l (bundle_of Y l) :=
      (ord hc).le_iff_le.mp (paid l li g (sub hg.1))
    exact ⟨e,he,hg.2.trans ((ranks offers (erase_subset_erase g sub)).trans (b.trans z)),inc⟩
  obtain ⟨e,he,pe,se⟩ := get j ji x p hx
  obtain ⟨f,hf,qf,sf⟩ := get k ki y q hy
  exact no e he pe (Disjoint.mono se sub' (ds _ _ ji)) f hf qf
    (Disjoint.mono sf sub' (ds _ _ ki)) (Disjoint.mono se sf (ds _ _ jk))
