import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# reefx_half_owner_specific

Topic: fair_division   Node: 2421b38f1fc5

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. A limitation on completion of epistemic_disjoint_reverse_slots. The five-good obstruction 97589 and 97592 motivated a different two-group construction tested in 97605. Taking twice k equal to n gives at least half the bundles depending on the reverse owner.

For every n and k with one at most k and twice k at most n, there exist n monotone valuations on n plus k goods taking value zero at the empty set and admitting ordinary EFX, including comparisons to the agent's own bundle. For every complete REEFX allocation there is a set of k indices j such that for each j there is a prescribed agent r who cannot receive the original bundle of j in any complete allocation in which every other agent covers every one-good deletion of that bundle.
-/

namespace TwoGroups
open Finset
set_option maxHeartbeats 900000
variable {n m k : ℕ}

abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev Profile (n m : ℕ) := Fin n → Bag m → ℝ

def valid (v : Profile n m) (r : Fin n) (S : Bag m) : Prop :=
  ∃ τ : Fin m → Fin n, bundle_of τ r = S ∧
    ∀ j, j ≠ r → ∀ g ∈ S, v j (S.erase g) ≤ v j (bundle_of τ j)

def users (b : Fin n → Bool) (i : Fin n) := univ.filter fun j => b j = b i
def tokens (b : Fin n → Bool) (f : Fin n ↪ Fin m) (i : Fin n) := (users b i).image f
def extras (f : Fin n ↪ Fin m) := (univ.image f)ᶜ

variable (b : Fin n → Bool) (f : Fin n ↪ Fin m)
noncomputable def price (i : Fin n) (S : Bag m) : ℝ :=
  if (S ∩ tokens b f i).Nonempty then if (S ∩ extras f).Nonempty then 2 else 1 else 0

lemma token (i : Fin n) : f i ∈ tokens b f i := mem_image.mpr ⟨i,by simp [users],rfl⟩
lemma mono (i : Fin n) : is_monotone_valuation (price b f i) ∧ price b f i ∅ = 0 := by
  have zero : price b f i ∅ = 0 := by simp [price]
  refine ⟨⟨zero.ge,?_⟩,zero⟩
  intro S T st
  have up (U : Bag m) (h : (S ∩ U).Nonempty) : (T ∩ U).Nonempty :=
    h.mono (inter_subset_inter_right st)
  unfold price
  split_ifs <;> first | norm_num; done | solve_by_elim [False.elim]

lemma consumes {A : Finset (Fin n)} {C : Bag m} {τ : Fin m → Fin n}
    {r : Fin n} (h : C.card ≤ A.card) (x : Fin m) (xc : x ∈ C) (xr : τ x = r)
    (d : ∀ j ∈ A, j ≠ r → (bundle_of τ j ∩ C).Nonempty) :
    r ∈ A ∧ ∀ y ∈ C, τ y = r → y = x := by
  have le : insert r A ⊆ C.image τ := by
    intro j hj
    by_cases eq : j = r
    · exact mem_image.mpr ⟨x,xc,xr.trans eq.symm⟩
    obtain ⟨t,w⟩ := d j ((mem_insert.mp hj).resolve_left eq) eq
    exact mem_image.mpr ⟨t,(mem_inter.mp w).2,(mem_filter.mp (mem_inter.mp w).1).2⟩
  have l := card_le_card le
  have u := card_image_le (s := C) (f := τ)
  have mem : r ∈ A := by
    by_contra no
    rw [card_insert_of_notMem no] at l
    omega
  rw [insert_eq_of_mem mem] at l
  have inj : Set.InjOn τ C := injOn_of_card_image_eq (by omega)
  exact ⟨mem,fun y hy e => inj hy xc (e.trans xr.symm)⟩

lemma forced {i r : Fin n} {S : Bag m} (w : valid (price b f) r S)
    (a : f i ∈ S) {g : Fin m} (hg : g ∈ S) (ne : f i ≠ g) :
    b r = b i ∧ ∀ j, b j = b i → f j ∈ S → j = i := by
  obtain ⟨τ,h,pay⟩ := w
  have assigned {x} (hx : x ∈ S) : τ x = r :=
    (mem_filter.mp (show x ∈ bundle_of τ r by rwa [h])).2
  have need : ∀ j ∈ users b i, j ≠ r → (bundle_of τ j ∩ tokens b f i).Nonempty := by
    intro j hj jr
    have p := pay j jr g hg
    have eq : tokens b f j = tokens b f i := by
      simp [tokens,users,(mem_filter.mp hj).2]
    have ok : (S.erase g ∩ tokens b f i).Nonempty :=
      ⟨f i,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,a⟩,token b f i⟩⟩
    by_contra no
    unfold price at p
    rw [eq,if_neg no,if_pos ok] at p
    split at p <;> norm_num at p
  obtain ⟨m,inj⟩ := consumes (show (tokens b f i).card ≤ (users b i).card from card_image_le)
    _ (token b f i) (assigned a) need
  refine ⟨(mem_filter.mp m).2,?_⟩
  intro j q t
  exact f.injective (inj _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩) (assigned t))

lemma scarce (size : ∀ i, (extras f).card ≤ (users b i).card)
    {i r : Fin n} {S : Bag m} (w : valid (price b f) r S) (a : f i ∈ S)
    {x y : Fin m} (ex : x ∈ extras f) (ey : y ∈ extras f)
    (sx : x ∈ S) (sy : y ∈ S) : x = y := by
  by_contra ne
  have fy : f i ≠ y := fun e => mem_compl.mp ey (mem_image.mpr ⟨i,mem_univ _,e⟩)
  obtain ⟨τ,h,pay⟩ := w
  have assigned {g} (hg : g ∈ S) : τ g = r :=
    (mem_filter.mp (show g ∈ bundle_of τ r by rwa [h])).2
  have need : ∀ j ∈ users b i, j ≠ r → (bundle_of τ j ∩ extras f).Nonempty := by
    intro j hj jr
    have p := pay j jr y sy
    have eq : tokens b f j = tokens b f i := by
      simp [tokens,users,(mem_filter.mp hj).2]
    have ok : (S.erase y ∩ tokens b f i).Nonempty :=
      ⟨f i,mem_inter.mpr ⟨mem_erase.mpr ⟨fy,a⟩,token b f i⟩⟩
    have has : (S.erase y ∩ extras f).Nonempty :=
      ⟨x,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,sx⟩,ex⟩⟩
    by_contra no
    unfold price at p
    rw [eq,if_pos ok,if_pos has,if_neg no] at p
    split at p <;> norm_num at p
  exact ne ((consumes (size i) x ex (assigned sx) need).2 y ey (assigned sy)).symm

lemma obstruction (size : ∀ i, (extras f).card ≤ (users b i).card)
    (both : ∀ i, ∃ r, b r ≠ b i)
    {σ : Fin m → Fin n} (h : is_reefx_allocation (price b f) σ) :
    ∃ B : Finset (Fin n), B.card = (extras f).card ∧
      ∀ j ∈ B, ∃ r, ¬ valid (price b f) r (bundle_of σ j) := by
  have own (i) : f i ∈ bundle_of σ (σ (f i)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have inj : Function.Injective (σ ∘ f) := by
    intro i j e
    change σ (f i) = σ (f j) at e
    by_contra ij
    have u := own j
    rw [← e] at u
    have left := forced b f (h _) (own i) u (f.injective.ne ij)
    have right := forced b f (h _) u (own i) (f.injective.ne (Ne.symm ij))
    exact ij (left.2 j (right.1.symm.trans left.1) u).symm
  have existsToken (j) : ∃ i, f i ∈ bundle_of σ j := by
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨(extras f).image σ,card_image_iff.mpr ?_,?_⟩
  · intro x ex y ey e
    obtain ⟨i,w⟩ := existsToken (σ y)
    exact scarce b f size (h _) w ex ey (mem_filter.mpr ⟨mem_univ _,e⟩) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  · intro j hj
    obtain ⟨x,ex,hx⟩ := mem_image.mp hj
    obtain ⟨i,w⟩ := existsToken j
    obtain ⟨r,diff⟩ := both i
    refine ⟨r,fun v => diff (forced b f v w (mem_filter.mpr ⟨mem_univ _,hx⟩) ?_).1⟩
    intro e
    exact mem_compl.mp ex (mem_image.mpr ⟨i,mem_univ _,e⟩)

lemma ordinary (σ : Fin m → Fin n) (core : ∀ i, σ (f i) = i)
    (has : ∀ i, b i = true → ∃ g ∈ extras f, σ g = i)
    (only : ∀ g ∈ extras f, b (σ g) = true) :
    ∀ i j, ∀ g ∈ bundle_of σ j, price b f i ((bundle_of σ j).erase g) ≤ price b f i (bundle_of σ i) := by
  have enough (i) : (bundle_of σ i ∩ tokens b f i).Nonempty :=
    ⟨f i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,core i⟩,token b f i⟩⟩
  intro i j g _
  unfold price
  rw [if_pos (enough i)]
  by_cases r : b i = true
  · obtain ⟨x,hx,s⟩ := has i r
    rw [if_pos (show (bundle_of σ i ∩ extras f).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,s⟩,hx⟩⟩)]
    split_ifs <;> norm_num
  have exclusion (a : ((bundle_of σ j).erase g ∩ tokens b f i).Nonempty) :
      ¬ ((bundle_of σ j).erase g ∩ extras f).Nonempty := by
    obtain ⟨t,ht⟩ := a
    obtain ⟨l,hl,e⟩ := mem_image.mp (mem_inter.mp ht).2
    have eq : l = j := (core l).symm.trans ((congrArg σ e).trans
      (mem_filter.mp (mem_erase.mp (mem_inter.mp ht).1).2).2)
    rintro ⟨z,hz⟩
    apply r
    rw [← (mem_filter.mp hl).2,eq,← (mem_filter.mp (mem_erase.mp (mem_inter.mp hz).1).2).2]
    exact only _ (mem_inter.mp hz).2
  split_ifs <;> first | norm_num; done | exact (exclusion (by assumption) (by assumption)).elim

end TwoGroups
open TwoGroups Finset

theorem reefx_half_owner_specific {n k : ℕ} (hk : 1 ≤ k) (h : 2*k ≤ n) :
    ∃ v : Fin n → Finset (Fin (n+k)) → ℝ, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      (∃ σ : Fin (n+k) → Fin n, ∀ i j, ∀ g ∈ bundle_of σ j,
        v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i)) ∧
      ∀ σ : Fin (n+k) → Fin n, is_reefx_allocation v σ →
        ∃ B : Finset (Fin n), B.card = k ∧ ∀ j ∈ B, ∃ r,
          ¬ ∃ τ : Fin (n+k) → Fin n, bundle_of τ r = bundle_of σ j ∧
            ∀ i, i ≠ r → ∀ g ∈ bundle_of σ j,
              v i ((bundle_of σ j).erase g) ≤ v i (bundle_of τ i) := by
  let t : Fin n := ⟨k,by omega⟩
  let o : Fin n := ⟨0,by omega⟩
  let b (i : Fin n) := decide (i < t)
  let f : Fin n ↪ Fin (n+k) := ⟨fun i => ⟨i.val,by omega⟩,
    fun i j e => Fin.ext (congrArg (fun x : Fin (n+k) => x.val) e)⟩
  have extra (g) : g ∈ extras f ↔ n ≤ g.val := by
    rw [extras,mem_compl]
    constructor
    · intro no
      by_contra! small
      exact no (mem_image.mpr ⟨⟨g.val,small⟩,mem_univ _,Fin.ext rfl⟩)
    · rintro ht e
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact i.isLt.not_ge ht
  have cnt : (extras f).card = k := by
    rw [extras,card_compl,card_image_of_injective _ f.injective,card_univ,
      Fintype.card_fin,Fintype.card_fin]
    omega
  have size (i) : (extras f).card ≤ (users b i).card := by
    rw [cnt]
    by_cases a : i < t
    · have eq : users b i = Iio t := by ext; simp [users,b,a]
      rw [eq,Fin.card_Iio]
    · have eq : users b i = Ici t := by ext; simp [users,b,a]
      rw [eq,Fin.card_Ici]
      change k ≤ n-k
      omega
  have both (i) : ∃ j, b j ≠ b i := by
    by_cases a : i < t
    · exact ⟨t,by simp [b,a]⟩
    · have lt : o < t := hk
      exact ⟨o,by simp [b,a,lt]⟩
  refine ⟨price b f,TwoGroups.mono b f,?_,?_⟩
  · let σ (g : Fin (n+k)) : Fin n := if h : g.val < n then ⟨g.val,h⟩ else ⟨g.val-n,by omega⟩
    refine ⟨σ,ordinary b f σ ?_ ?_ ?_⟩
    · intro i
      unfold σ
      rw [dif_pos (show (f i).val < n from i.isLt)]
      rfl
    · intro i hi
      have small : i.val < k := of_decide_eq_true hi
      let g : Fin (n+k) := ⟨n+i.val,by omega⟩
      refine ⟨g,(extra _).mpr (by simp [g]),?_⟩
      apply Fin.ext
      simp [σ,g]
    · intro g hg
      have big := (extra g).mp hg
      apply decide_eq_true
      change (σ g).val < k
      rw [show σ g = ⟨g.val-n,by omega⟩ from dif_neg (not_lt.mpr big)]
      dsimp
      omega
  · intro σ good
    obtain ⟨B,e,w⟩ := obstruction b f size both good
    exact ⟨B,e.trans cnt,w⟩
