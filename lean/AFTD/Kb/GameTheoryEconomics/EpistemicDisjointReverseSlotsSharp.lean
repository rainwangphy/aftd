import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_disjoint_reverse_slots_sharp

Topic: fair_division   Node: 01415167e86f

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Sharpness of epistemic_disjoint_reverse_slots. Generalization of a finite obstruction found by search in 97563, 97565 and 97566. This concerns freedom to choose an arbitrary reverse owner, a stronger requirement than the original problem.

For each n at least three there is a profile of n monotone real valuations on 2n minus one goods, all valuing the empty bundle at zero, for which no n indexed pairwise disjoint bundles satisfy both of the following conditions. Each bundle must admit an EEFX certificate at factor one for at least one agent, allowing repetitions. For every one of the bundles and every prescribed owner r there must be a complete allocation giving that bundle to r in which every other agent values her own bundle at least as highly as the bundle given to r after any one deletion.
-/

namespace ScarceOffers
open Finset
set_option maxHeartbeats 1200000
variable {m n : ℕ}

lemma count {α β : Type} (A : Finset α) (B : Finset β) (r : α → β → Prop)
    (h : ∀ a ∈ A, ∃ b ∈ B, r a b)
    (unique : ∀ a ∈ A, ∀ a' ∈ A, ∀ b, r a b → r a' b → a = a') : A.card ≤ B.card := by
  have pick (a : A) : ∃ b : B, r a b := by
    obtain ⟨b,hb,w⟩ := h a a.property
    exact ⟨⟨b,hb⟩,w⟩
  choose f hf using pick
  apply card_le_card_of_injective (f := f)
  intro a b eq
  have h' := hf a
  rw [eq] at h'
  exact Subtype.ext (unique a a.property b b.property (f b) h' (hf b))

abbrev SetM (m : ℕ) := Finset (Fin m)
variable (f : Fin n ↪ Fin m) (d : Fin m)
def core : SetM m := univ.image f
def high : SetM m := ((core f)ᶜ).erase d
def valuable (i : Fin n) (S : SetM m) : Prop :=
  (∃ g ∈ high f d, g ∈ S) ∨ (core f).erase (f i) ⊆ S
open scoped Classical in
noncomputable def v (i : Fin n) (S : SetM m) : ℝ :=
  if valuable f d i S then 2 else if d ∈ S then 1 else 0
lemma cm (i : Fin n) : f i ∈ core f := mem_image.mpr ⟨i,mem_univ _,rfl⟩
lemma size : (core f).card = n := by simp [core,card_image_of_injective _ f.injective]
lemma bigsize (i : Fin n) : ((core f).erase (f i)).card = n-1 := by
  rw [card_erase_of_mem (cm f i),size]
lemma mono (i : Fin n) : is_monotone_valuation (v f d i) := by
  constructor
  · unfold v
    split_ifs <;> norm_num
  intro S T st
  have up : valuable f d i S → valuable f d i T := by
    rintro (⟨g,u,w⟩|h)
    · exact Or.inl ⟨g,u,st w⟩
    · exact Or.inr (h.trans st)
  have z : d ∈ S → d ∈ T := fun a => st a
  unfold v
  split_ifs <;> first | norm_num; done | tauto
lemma val_high {i : Fin n} {g : Fin m} {S : SetM m} (hg : g ∈ high f d) (h : g ∈ S) :
    v f d i S = 2 := if_pos (Or.inl ⟨g,hg,h⟩)
lemma val_mid {i : Fin n} {S : SetM m} (h : d ∈ S) : 1 ≤ v f d i S := by
  unfold v
  split_ifs <;> norm_num

variable (hn : 3 ≤ n) (hm : m = 2*n-1) (hd : d ∉ core f)
include hn hm in
lemma outside : ((core f)ᶜ).card = n-1 := by
  rw [card_compl,size,Fintype.card_fin]
  omega
include hn hm hd in
lemma highsize : (high f d).card = n-2 := by
  rw [high,card_erase_of_mem (mem_compl.mpr hd), outside f hn hm]
  omega

include hn in
lemma moderate (i : Fin n) : v f d i {d} = 1 := by
  have small : ¬ valuable f d i {d} := by
    rintro (⟨g,q,w⟩|s)
    · exact (mem_erase.mp q).1 (mem_singleton.mp w)
    have le := card_le_card s
    rw [card_singleton,bigsize] at le
    omega
  unfold v
  rw [if_neg small,if_pos (mem_singleton_self _)]

include hn hm in
lemma avoid (i : Fin n) (S : SetM m)
    (low : Disjoint S (high f d)) (nd : d ∉ S)
    (ok : is_alpha_eefx_bundle (v f d i) n 1 S) : (core f).erase (f i) ⊆ S := by
  by_contra no
  obtain ⟨X,_,cov,h⟩ := ok
  have price : v f d i S = 0 := by
    have u : ¬ valuable f d i S := by
      rintro (⟨g,w,t⟩|s)
      · exact disjoint_left.mp low t w
      · exact no s
    unfold v
    rw [if_neg u,if_neg nd]
  have whereis (g) (ng : g ∉ S) : ∃ p, g ∈ X p := by
    have hg : g ∈ univ.biUnion X := by rw [cov]; simp [ng]
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
    exact ⟨p,hp⟩
  have outsideS {g} (u : g ∈ (core f)ᶜ) : g ∉ S := by
    by_cases e : g = d
    · exact e.symm ▸ nd
    exact fun a => disjoint_left.mp low a (mem_erase.mpr ⟨e,u⟩)
  have alone (g) (u : g ∈ (core f)ᶜ) (p) (w : g ∈ X p) (a) (t : a ∈ X p) : g = a := by
    by_contra ne
    have y := h p a t
    rw [one_mul,price] at y
    have z := mem_erase.mpr ⟨ne,w⟩
    by_cases e : g = d
    · rw [e] at z
      exact (by norm_num : ¬(1 : ℝ) ≤ 0) ((val_mid f d z).trans y)
    rw [val_high f d (mem_erase.mpr ⟨e,u⟩) z] at y
    norm_num at y
  obtain ⟨l,hl,nl⟩ := not_subset.mp no
  obtain ⟨p,hp⟩ := whereis l nl
  have le := count (core f)ᶜ (univ.erase p) (fun g t => g ∈ X t)
    (by
      intro g u
      obtain ⟨t,w⟩ := whereis g (outsideS u)
      have ne : t ≠ p := by
        rintro rfl
        exact mem_compl.mp u ((alone g u t w l hp).symm ▸ (mem_erase.mp hl).2)
      exact ⟨t,mem_erase.mpr ⟨ne,mem_univ _⟩,w⟩)
    (fun g u a _ t w h => alone g u t w a h)
  rw [outside f hn hm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  omega

include hn hm hd in
lemma not_moderate (i : Fin n) : ¬ is_alpha_eefx_bundle (v f d i) n 1 {d} := by
  rintro ⟨X,_,cov,h⟩
  have whereis (g) (ng : g ≠ d) : ∃ p, g ∈ X p := by
    have hg : g ∈ univ.biUnion X := by rw [cov]; simp [ng]
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
    exact ⟨p,hp⟩
  have alone (g) (u : g ∈ high f d) (p) (w : g ∈ X p) (a) (t : a ∈ X p) : g = a := by
    by_contra ne
    have y := h p a t
    rw [one_mul,moderate f d hn,val_high f d u (mem_erase.mpr ⟨ne,w⟩)] at y
    norm_num at y
  obtain ⟨p,hp⟩ := whereis (f i) (fun e => hd (e ▸ cm f i))
  have miss (a) (ca : a ∈ core f) (t) (ha : a ∈ X t) (g) (hg : g ∈ high f d) : g ∉ X t := by
    intro w
    have e := alone g hg t w a ha
    exact mem_compl.mp (mem_erase.mp hg).2 (e.symm ▸ ca)
  have full : core f ⊆ X p := by
    intro a ca
    obtain ⟨t,ha⟩ := whereis a (fun e => hd (e ▸ ca))
    by_cases e : t = p
    · exact e ▸ ha
    have le := count (high f d) ((univ.erase p).erase t) (fun g z => g ∈ X z)
      (by
        intro g hg
        obtain ⟨z,hz⟩ := whereis g (mem_erase.mp hg).1
        have nt : z ≠ t := fun w => miss a ca t ha g hg (w ▸ hz)
        have np : z ≠ p := fun w => miss _ (cm f i) p hp g hg (w ▸ hz)
        exact ⟨z,mem_erase.mpr ⟨nt,mem_erase.mpr ⟨np,mem_univ _⟩⟩,hz⟩)
      (fun g u b _ l w v => alone g u l w b v)
    rw [highsize f d hn hm hd, card_erase_of_mem (mem_erase.mpr ⟨e,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    omega
  have e := h p (f i) hp
  have big : v f d i ((X p).erase (f i)) = 2 := if_pos (Or.inr (erase_subset_erase (f i) full))
  rw [one_mul,moderate f d hn,big] at e
  norm_num at e

def allOwners (S : SetM m) : Prop :=
  ∀ r : Fin n, ∃ σ : Fin m → Fin n, bundle_of σ r = S ∧
    ∀ j, j ≠ r → ∀ g ∈ S, v f d j (S.erase g) ≤ v f d j (bundle_of σ j)

include hn hm hd in
lemma no_mix (S : SetM m) (u : allOwners f d S) (ds : d ∈ S)
    (l : Fin n) (h : f l ∈ S) : False := by
  obtain ⟨σ,s,pay⟩ := u l
  have slot : σ (f l) = l := (mem_filter.mp (show f l ∈ bundle_of σ l by rwa [s])).2
  have special : σ d = l := (mem_filter.mp (show d ∈ bundle_of σ l by rwa [s])).2
  have need (j : Fin n) (jl : j ≠ l) : ∃ g ∈ high f d, σ g = j := by
    have price : 1 ≤ v f d j (bundle_of σ j) := by
      apply le_trans _ (pay j jl _ h)
      exact val_mid f d (mem_erase.mpr ⟨fun e => hd (e.symm ▸ cm f l),ds⟩)
    by_contra no
    have notbig : ¬valuable f d j (bundle_of σ j) := by
      rintro (⟨g,hg,mem⟩|w)
      · exact no ⟨g,hg,(mem_filter.mp mem).2⟩
      have incl := w (mem_erase.mpr ⟨f.injective.ne jl.symm,cm f l⟩)
      exact jl ((mem_filter.mp incl).2.symm.trans slot)
    have noD : d ∉ bundle_of σ j := fun w => jl ((mem_filter.mp w).2.symm.trans special)
    unfold v at price
    rw [if_neg notbig,if_neg noD] at price
    norm_num at price
  have le := count (univ.erase l) (high f d) (fun j g => σ g = j)
    (fun j hj => need _ (mem_erase.mp hj).1) (fun _ _ _ _ _ a b => a.symm.trans b)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,highsize f d hn hm hd] at le
  omega

include hn hm hd in
lemma large (S : SetM m) (e : ∃ i, is_alpha_eefx_bundle (v f d i) n 1 S)
    (u : allOwners f d S) (lo : Disjoint S (high f d)) :
    n-1 ≤ (S ∩ core f).card := by
  obtain ⟨i,w⟩ := e
  by_cases ds : d ∈ S
  · have eq : S = {d} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ds)
      intro g hg
      apply mem_singleton.mpr
      by_contra ne
      have c : g ∈ core f := by
        by_contra nc
        exact disjoint_left.mp lo hg (mem_erase.mpr ⟨ne,mem_compl.mpr nc⟩)
      obtain ⟨l,_,rfl⟩ := mem_image.mp c
      exact no_mix f d hn hm hd S u ds l hg
    rw [eq] at w
    exact (not_moderate f d hn hm hd i w).elim
  have sub := avoid f d hn hm i S lo ds w
  rw [← bigsize f i]
  exact card_le_card (subset_inter sub (erase_subset _ _))

include hn hm hd in
lemma impossible (X : Fin n → SetM m) (dis : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (ok : ∀ t, ∃ i, is_alpha_eefx_bundle (v f d i) n 1 (X t)) (all : ∀ t, allOwners f d (X t)) :
    False := by
  let A := univ.filter (fun t => ¬ Disjoint (X t) (high f d))
  have le := count A (high f d) (fun t g => g ∈ X t)
    (by
      intro t ht
      obtain ⟨g,u,w⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      exact ⟨g,w,u⟩)
    (by
      intro i _ j _ g hi hj
      by_contra ne
      exact disjoint_left.mp (dis i j ne) hi hj)
  rw [highsize f d hn hm hd] at le
  have many : 1 < (Aᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  have big (l : Fin n) (hl : l ∈ Aᶜ) : n-1 ≤ (X l ∩ core f).card := by
    apply large f d hn hm hd _ (ok l) (all l)
    simpa [A] using hl
  have dj : Disjoint (X i ∩ core f) (X j ∩ core f) :=
    (dis i j ne).mono inter_subset_left inter_subset_left
  have ub : ((X i ∩ core f) ∪ (X j ∩ core f)).card ≤ (core f).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dj,size] at ub
  have li := big i hi
  have lj := big j hj
  omega
end ScarceOffers
open ScarceOffers Finset

theorem epistemic_disjoint_reverse_slots_sharp {n : ℕ} (hn : 3 ≤ n) :
    ∃ v : Fin n → Finset (Fin (2*n-1)) → ℝ,
      (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      ¬ ∃ X : Fin n → Finset (Fin (2*n-1)),
        (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ t, ∃ i, is_alpha_eefx_bundle (v i) n 1 (X t)) ∧
        ∀ t r, ∃ σ : Fin (2*n-1) → Fin n, bundle_of σ r = X t ∧
          ∀ j, j ≠ r → ∀ g ∈ X t, v j ((X t).erase g) ≤ v j (bundle_of σ j) := by
  let f : Fin n ↪ Fin (2*n-1) :=
    ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun t : Fin (2*n-1) => t.val) h)⟩
  let d : Fin (2*n-1) := ⟨n,by omega⟩
  have hd : d ∉ core f := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact i.isLt.ne (congrArg Fin.val hi)
  refine ⟨v f d,fun i => ⟨ScarceOffers.mono f d i,?_⟩,?_⟩
  · have no : ¬ valuable f d i ∅ := by
      rintro (⟨_,_,h⟩|s)
      · simp at h
      have le := card_le_card s
      rw [bigsize,card_empty] at le
      omega
    unfold v
    rw [if_neg no,if_neg (notMem_empty _)]
  · rintro ⟨X,h,e,u⟩
    exact impossible f d hn rfl hd X h e u
