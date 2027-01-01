import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# reefx_forced_violation_at_two_agents

Topic: fair_division   Node: 4272685b741e

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Limitation on extending reefx_with_one_possible_envy to any prescribed directed pair above three agents. Experiment 97723. The additional goods and repeated third row adapt the ordinary EFX obstruction in arXiv:2604.18216 Lemma 3.5, using a single high level for every set meeting the extra goods. The forced location of an actual violation uses reverse certificates for those goods.

For every n of at least three agents and every two distinct designated agents p and q, there is a profile of n nonnegative monotone real valuations on n plus five goods such that every complete reverse epistemic EFX allocation has a violation of ordinary EFX incident with p or q. Explicitly, in every such allocation there are agents i and j with i or j equal to p or q, and some good in the bundle assigned to j such that i values that bundle after erasing the good strictly above i's own bundle.
-/

namespace ExtraSeats
open Finset EpistemicTriple
set_option maxHeartbeats 1300000
variable {n m : ℕ}
variable (f : Fin 8 ↪ Fin m)

def extra : Bag m := (univ.image f)ᶜ
def core (X : Bag m) : Bag 8 := univ.filter fun i => f i ∈ X
lemma mem {X : Bag m} {i} : i ∈ core f X ↔ f i ∈ X := by simp [core]
lemma strip (X : Bag m) (i) : core f (X.erase (f i)) = (core f X).erase i := by
  ext g
  simp [core, f.injective.eq_iff]
lemma outside (x) (h : x ∈ extra f) : ∀ g, x ≠ f g := by
  intro g e
  exact mem_compl.mp h (mem_image.mpr ⟨g,mem_univ _,e.symm⟩)
lemma core_up {X Y} (h : X ⊆ Y) : core f X ⊆ core f Y :=
  fun _ a => (mem f).mpr (h ((mem f).mp a))

noncomputable def orig (u : Row 8) (X : Bag 8) := u X + (if X.Nonempty then 1 else 0)
lemma origMono {u : Row 8} (hu : is_monotone_valuation u) : is_monotone_valuation (orig u) := by
  constructor
  · simpa [orig] using hu.1
  intro A B h
  unfold orig
  apply add_le_add (hu.2 _ _ h)
  by_cases a : A.Nonempty
  · simp [a,a.mono h]
  simp only [if_neg a]
  split <;> norm_num
lemma recover {u : Row 8} (hu : is_monotone_valuation u) {A B}
    (w : orig u A ≤ orig u B) : u A ≤ u B := by
  by_cases h : A.Nonempty
  · unfold orig at w
    rw [if_pos h] at w
    split at w <;> linarith
  rw [not_nonempty_iff_eq_empty.mp h]
  exact hu.2 _ _ (empty_subset _)

noncomputable def price (D : Finset (Fin n)) (u : Fin n → Row 8) (i : Fin n) (X : Bag m) :=
  if i ∈ D ∧ (X ∩ extra f).Nonempty then orig (u i) univ + 1 else orig (u i) (core f X)

variable (D : Finset (Fin n)) (u : Fin n → Row 8)
lemma mono (hu : ∀ i, is_monotone_valuation (u i)) (i) :
    is_monotone_valuation (price f D u i) := by
  have h := origMono (hu i)
  constructor
  · simpa [price,core] using h.1
  intro S T st
  have big (a : i ∈ D ∧ (S ∩ extra f).Nonempty) :
      i ∈ D ∧ (T ∩ extra f).Nonempty := ⟨a.1,a.2.mono (inter_subset_inter_right st)⟩
  unfold price
  split
  next a => rw [if_pos (big a)]
  split
  · exact (h.2 _ _ (subset_univ _)).trans (by linarith)
  · exact h.2 _ _ (core_up f st)

variable (σ : Fin m → Fin n)
lemma lone (hu : ∀ i, is_monotone_valuation (u i)) (sz : (extra f).card < D.card)
    (back : is_reefx_allocation (price f D u) σ) {x} (hx : x ∈ extra f)
    {y} (e : σ y = σ x) : y = x := by
  by_contra ne
  have hy : y ∈ bundle_of σ (σ x) := mem_filter.mpr ⟨mem_univ _,e⟩
  have hx' : x ∈ bundle_of σ (σ x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨τ,h,pay⟩ := back (σ x)
  have sub : D ⊆ (extra f).image τ := by
    intro i hi
    by_cases eq : i = σ x
    · rw [← h] at hx'
      exact mem_image.mpr ⟨x,hx,(mem_filter.mp hx').2.trans eq.symm⟩
    have big : ((bundle_of σ (σ x)).erase y ∩ extra f).Nonempty :=
      ⟨x,mem_inter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne,hx'⟩,hx⟩⟩
    have pays := pay i eq y hy
    unfold price at pays
    rw [if_pos ⟨hi,big⟩] at pays
    split at pays
    next yes =>
      obtain ⟨z,hz⟩ := yes.2
      exact mem_image.mpr ⟨z,(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
    have low := (origMono (hu i)).2 (core f (bundle_of τ i)) univ (subset_univ _)
    linarith
  exact sz.not_ge ((card_le_card sub).trans card_image_le)

def remSeats : Finset (Fin n) := ((extra f).image σ)ᶜ
lemma avoids {i} (hi : i ∈ remSeats f σ) :
    ¬(bundle_of σ i ∩ extra f).Nonempty := by
  rintro ⟨z,hz⟩
  exact mem_compl.mp hi (mem_image.mpr ⟨z,(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩)
lemma remains {i} (hi : i ∈ remSeats f σ) :
    price f D u i (bundle_of σ i) = orig (u i) (core f (bundle_of σ i)) :=
  if_neg fun w => avoids f σ hi w.2

lemma restore (hu : ∀ i, is_monotone_valuation (u i))
    {i j} (lo : i ∉ D ∨ i ∈ remSeats f σ)
    (h : Safe (price f D u i) (bundle_of σ i) (bundle_of σ j)) :
    Safe (orig (u i)) (core f (bundle_of σ i)) (core f (bundle_of σ j)) := by
  intro g hg
  rw [← strip]
  have hp := h _ ((mem f).mp hg)
  have e : price f D u i (bundle_of σ i) = orig (u i) (core f (bundle_of σ i)) := by
    rcases lo with a|a
    · exact if_neg fun w => a w.1
    · exact remains f D u σ a
  rw [e] at hp
  apply le_trans _ hp
  unfold price
  split
  · exact ((origMono (hu i)).2 _ _ (subset_univ _)).trans (by linarith)
  · exact le_rfl

lemma incident (hu : ∀ i, is_monotone_valuation (u i))
    (sz : (extra f).card < D.card) (count : n = (extra f).card + 3)
    (back : is_reefx_allocation (price f D u) σ)
    (ok : ∀ i j, i ∉ D ∨ j ∉ D → Safe (price f D u i) (bundle_of σ i) (bundle_of σ j)) :
    ∃ R : Finset (Fin n), R.card = 3 ∧ (∀ i, i ∉ D → i ∈ R) ∧
      (∀ g, σ (f g) ∈ R) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ∉ D ∨ j ∉ D →
        Safe (u i) (core f (bundle_of σ i)) (core f (bundle_of σ j)) := by
  have only := @lone n m f D u σ hu sz back
  have inj : Set.InjOn σ (extra f) := fun x _ y hy e => only hy e
  have nr : (remSeats f σ).card = 3 := by
    rw [remSeats,card_compl,card_image_iff.mpr inj,Fintype.card_fin]
    omega
  have hr (g) : σ (f g) ∈ remSeats f σ := by
    apply mem_compl.mpr
    rintro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact outside f x hx g (only hx e.symm).symm
  refine ⟨remSeats f σ,nr,?_,hr,?_⟩
  · intro i hi
    by_contra absent
    have empty : core f (bundle_of σ i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      have e : σ (f g) = i := (mem_filter.mp ((mem f).mp hg)).2
      exact absent (e ▸ hr g)
    have distinct : Function.Injective (σ ∘ f) := by
      intro g t eq
      by_contra ne
      change σ (f g) = σ (f t) at eq
      have k : t ∈ core f (bundle_of σ (σ (f t))) :=
        (mem f).mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      have l : g ∈ core f (bundle_of σ (σ (f t))) :=
        (mem f).mpr (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have w := restore f D u σ hu (Or.inl hi) (ok i _ (Or.inl hi)) t k
      rw [empty] at w
      have pos := (hu i).2 ∅ ((core f (bundle_of σ (σ (f t)))).erase t) (empty_subset _)
      have non : ((core f (bundle_of σ (σ (f t)))).erase t).Nonempty :=
        ⟨g,mem_erase.mpr ⟨ne,l⟩⟩
      simp [orig,non] at w
      linarith
    have s : univ.image (σ ∘ f) ⊆ remSeats f σ := by
      intro i h
      obtain ⟨g,_,rfl⟩ := mem_image.mp h
      exact hr _
    have h := card_le_card s
    rw [nr,card_image_of_injective _ distinct,card_univ,Fintype.card_fin] at h
    omega
  · intro i hi j _ ij g hg
    exact recover (hu i) (restore f D u σ hu (Or.inr hi) (ok i j ij) g hg)

end ExtraSeats

open EpistemicTriple Finset ExtraSeats

theorem reefx_forced_violation_at_two_agents {n : ℕ} (hn : 3 ≤ n) (p q : Fin n) (pq : p ≠ q) :
    ∃ v : Fin n → Row (n+5), (∀ i, is_monotone_valuation (v i)) ∧
      ∀ σ : Fin (n+5) → Fin n, is_reefx_allocation v σ →
        ∃ i j, (i = p ∨ i = q ∨ j = p ∨ j = q) ∧
          ∃ g ∈ bundle_of σ j, v i (bundle_of σ i) < v i ((bundle_of σ j).erase g) := by
  obtain ⟨a,b,c,ha,hb,hc,no,_⟩ := epistemic_one_divider_obstruction
  let f : Fin 8 ↪ Fin (n+5) := Fin.castLEEmb (by omega)
  let D : Finset (Fin n) := ({p,q} : Finset (Fin n))ᶜ
  let u (i : Fin n) := if i = p then a else if i = q then b else c
  have hu (i) : is_monotone_valuation (u i) := by unfold u; split_ifs <;> assumption
  have count : n = (extra f).card + 3 := by
    rw [extra,card_compl,card_image_of_injective _ f.injective,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  have sz : (extra f).card < D.card := by
    rw [show D = ({p,q} : Finset (Fin n))ᶜ from rfl,card_compl,Fintype.card_fin,
      card_insert_of_notMem (by simpa using pq),card_singleton]
    omega
  refine ⟨price f D u,mono f D u hu,?_⟩
  intro σ back
  by_contra noedge
  push_neg at noedge
  have op : p ∉ D := by simp [D]
  have oq : q ∉ D := by simp [D]
  have ok (i j) (ij : i ∉ D ∨ j ∉ D) :
      Safe (price f D u i) (bundle_of σ i) (bundle_of σ j) := by
    apply noedge i j
    simp [D] at ij
    tauto
  obtain ⟨R,nr,has,range,fair⟩ := incident f D u σ hu sz count back ok
  have hp := has p op
  have hq := has q oq
  have h : ((R.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm pq,hq⟩),card_erase_of_mem hp,nr]
  obtain ⟨r,hr⟩ := card_eq_one.mp h
  have kr : r ∈ (R.erase p).erase q := by rw [hr]; simp
  obtain ⟨rq,k⟩ := mem_erase.mp kr
  obtain ⟨rp,rr⟩ := mem_erase.mp k
  let X i := core f (bundle_of σ i)
  have split3 : Split (X p) (X q) (X r) := by
    intro g
    have e : σ (f g) = p ∨ σ (f g) = q ∨ σ (f g) = r := by
      by_cases e : σ (f g) = p
      · exact Or.inl e
      by_cases d : σ (f g) = q
      · exact Or.inr (Or.inl d)
      have m : σ (f g) ∈ (R.erase p).erase q := mem_erase.mpr ⟨d,mem_erase.mpr ⟨e,range g⟩⟩
      rw [hr,mem_singleton] at m
      exact Or.inr (Or.inr m)
    simp only [X,ExtraSeats.mem,bundle_of,mem_filter,mem_univ,true_and]
    grind
  apply no
  refine ⟨X p,X q,X r,split3,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa [u,X] using fair p hp q hq (Or.inl op)
  · simpa [u,X] using fair p hp r rr (Or.inl op)
  · simpa [u,X,Ne.symm pq] using fair q hq p hp (Or.inl oq)
  · simpa [u,X,Ne.symm pq] using fair q hq r rr (Or.inl oq)
  · simpa [u,X,rp,rq] using fair r rr p hp (Or.inr op)
  · simpa [u,X,rp,rq] using fair r rr q hq (Or.inr oq)
