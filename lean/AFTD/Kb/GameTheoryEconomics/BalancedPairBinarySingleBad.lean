import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit

/-!
# balanced_pair_binary_single_bad

Topic: fair_division   Node: e7dde1d635fb

Provenance: helper lemma. IN-3145, OP-3985, arXiv:2612.29275 §7 and Appendix B. A step towards balanced_pair_single_bad and the matching-of-spares route recorded in packets.md. For two-level preferences the older balanced_ef_one_one_binary does not constrain the unsafe spares at each of the chosen pairs.

For n positive and an arbitrary binary predicate on ordered pairs per observer, arrange 3n items as n assigned pairs and n spares. A spare is unsafe at a pair when some observer rejects its own pair but accepts all three ordered pairs of the extended triple, in first-second, first-spare and second-spare order. The arrangement can make every pair have at most one unsafe spare, and some pair have none.
-/

open Finset Limit3145
set_option maxHeartbeats 1200000
namespace Duo3145
variable {n : ℕ}
abbrev Test (n : ℕ) := Fin n → X n → X n → Prop

def wins (v : Test n) (p : Equiv.Perm (X n)) (i j : Fin n) :=
  v i (p (first j)) (p (second j))

def triple (v : Test n) (p : Equiv.Perm (X n)) (i j d : Fin n) :=
  wins v p i j ∧ v i (p (first j)) (p (spare d)) ∧ v i (p (second j)) (p (spare d))

noncomputable def hit (v : Test n) (p : Equiv.Perm (X n)) := by
  classical
  exact univ.filter fun i => wins v p i i

noncomputable def backed (v : Test n) (p : Equiv.Perm (X n)) := by
  classical
  exact univ.filter fun i => ∃ d, triple v p i i d

variable {v : Test n} {p : Equiv.Perm (X n)} {i j d : Fin n}
lemma hits : i ∈ hit v p ↔ wins v p i i := by classical simp [hit]
lemma backs : i ∈ backed v p ↔ ∃ d, triple v p i i d := by classical simp [backed]
lemma bh : backed v p ⊆ hit v p := by
  intro l hl
  obtain ⟨_,t⟩ := backs.mp hl
  exact hits.mpr t.1

def danger (v : Test n) (p : Equiv.Perm (X n)) (j d : Fin n) :=
  ∃ i, i ∉ hit v p ∧ triple v p i j d

def optimal (v : Test n) (p : Equiv.Perm (X n)) :=
  (∀ q, (hit v q).card ≤ (hit v p).card) ∧
  ∀ q, (hit v p).card ≤ (hit v q).card → (backed v q).card ≤ (backed v p).card

lemma choose (v : Test n) : ∃ p, optimal v p := by
  classical
  obtain ⟨a,_,ma⟩ := exists_max_image univ (fun q => (hit v q).card)
    ⟨Equiv.refl _,mem_univ _⟩
  obtain ⟨p,hp,mp⟩ := exists_max_image
    (univ.filter fun q => (hit v a).card ≤ (hit v q).card) (fun q => (backed v q).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  exact ⟨p,fun q => (ma q (mem_univ _)).trans (mem_filter.mp hp).2,
    fun q le => mp q (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.trans le⟩)⟩

lemma backed_of_danger (h : optimal v p) (bad : danger v p j d) : j ∈ backed v p := by
  classical
  obtain ⟨i,miss,attack⟩ := bad
  have ne : i ≠ j := by rintro rfl; exact miss (hits.mpr attack.1)
  let q := (Equiv.swap (first i) (first j)).trans ((Equiv.swap (second i) (second j)).trans p)
  have qi : i ∈ backed v q := by
    apply backs.mpr
    refine ⟨d,?_⟩
    simpa [triple,wins,q,Equiv.swap_apply_def,first,second,spare] using attack
  have steady (l : Fin n) (li : l ≠ i) (lj : l ≠ j) :
      (wins v q l l ↔ wins v p l l) ∧ ∀ e, triple v q l l e ↔ triple v p l l e := by
    simp [triple,wins,q,Equiv.swap_apply_def,first,second,spare,li,lj]
  have sub : (hit v p).image (Equiv.swap i j) ⊆ hit v q := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    have ti : t ≠ i := by rintro rfl; contradiction
    by_cases tj : t = j
    · rw [tj,Equiv.swap_apply_right]; exact bh qi
    rw [Equiv.swap_apply_of_ne_of_ne ti tj]
    exact hits.mpr ((steady t ti tj).1.mpr (hits.mp ht))
  have cnt := card_le_card sub
  rw [card_image_of_injective _ (Equiv.swap i j).injective] at cnt
  by_contra no
  have sub' : backed v p ⊆ backed v q := by
    intro l hl
    have li : l ≠ i := by rintro rfl; exact miss (bh hl)
    have lj : l ≠ j := by rintro rfl; contradiction
    obtain ⟨e,he⟩ := backs.mp hl
    exact backs.mpr ⟨e,(steady l li lj).2 e |>.mpr he⟩
  have eq := eq_of_subset_of_card_le sub' (h.2 q cnt)
  exact miss (bh (eq.symm ▸ qi : i ∈ backed v p))

lemma separate (h : optimal v p) (tr : triple v p j j d)
    {e : Fin n} (bad : danger v p j e) : d = e := by
  classical
  by_contra de
  obtain ⟨i,miss,attack⟩ := bad
  have ne : i ≠ j := by rintro rfl; exact miss (hits.mpr attack.1)
  let q := (Equiv.swap (second i) (spare e)).trans
    ((Equiv.swap (first i) (spare d)).trans ((Equiv.swap (second j) (spare d)).trans p))
  have qi : i ∈ hit v q := by
    apply hits.mpr
    simpa [wins,q,Equiv.swap_apply_def,first,second,spare,ne,Ne.symm de] using attack.2.2
  have qj : j ∈ hit v q := by
    apply hits.mpr
    simpa [wins,q,Equiv.swap_apply_def,first,second,spare,ne,ne.symm] using tr.2.1
  have sub : hit v p ⊆ hit v q := by
    intro l hl
    have li : l ≠ i := by rintro rfl; contradiction
    by_cases lj : l = j
    · rwa [lj]
    apply hits.mpr
    simpa [wins,q,Equiv.swap_apply_def,first,second,spare,li,lj] using hits.mp hl
  exact miss ((eq_of_subset_of_card_le sub (h.1 q)).symm ▸ qi)

lemma atMostOne (h : optimal v p) (j d e) (hd : danger v p j d) (he : danger v p j e) :
    d = e := by
  obtain ⟨t,ht⟩ := backs.mp (backed_of_danger h hd)
  exact (separate h ht hd).symm.trans (separate h ht he)
end Duo3145
open Duo3145

theorem balanced_pair_binary_single_bad {n : ℕ} (hn : 0 < n)
    (v : Fin n → (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → Prop) :
    ∃ p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n),
      (∃ j, ∀ d, ¬danger v p j d) ∧ ∀ j d e, danger v p j d → danger v p j e → d = e := by
  classical
  obtain ⟨p,h⟩ := Duo3145.choose v
  refine ⟨p,?_,atMostOne h⟩
  by_cases all : ∀ j, j ∈ hit v p
  · refine ⟨⟨0,hn⟩,fun d bad => ?_⟩
    obtain ⟨i,hi,_⟩ := bad
    exact hi (all i)
  obtain ⟨j,hj⟩ := not_forall.mp all
  exact ⟨j,fun d bad => hj (bh (backed_of_danger h bad))⟩
