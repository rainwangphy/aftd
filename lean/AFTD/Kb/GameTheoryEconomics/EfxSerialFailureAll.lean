import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSerialChoiceObstruction
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_serial_failure_all

Topic: fair_division   Node: 2f5519f19edf

Provenance: helper lemma. OP-7, IN-4019. General completion question following efx_envy_free_pareto_round, step 72. Compare arXiv:2612.45371, Theorem 11 on three agents with two reference bundles, and arXiv:2503.01368 on extension with fixed goods. The initial matrix from efx_serial_choice_obstruction also appeared in experiment 102737.

For every n at least three some strictly positive additive profile on n+1 goods has no EFX assignment in which earlier agents in the natural order do not envy later ones.
-/

set_option maxHeartbeats 1400000
namespace EfxSerial
open Finset

variable {n m : ℕ}

def pad (v : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.cons (1 + ∑ g, v g) v

lemma pad_pos {v : Fin m → ℝ} (p : ∀ g, 0 < v g) (g : Fin (m+1)) : 0 < pad v g := by
  cases g using Fin.cases with
  | zero =>
    rw [pad,Fin.cons_zero]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun g _ => (p g).le)
  | succ x => simpa only [pad,Fin.cons_succ] using p x

lemma pad_val (v : Fin m → ℝ) (S : Finset (Fin m)) :
    additive_valuation (pad v) (S.image Fin.succ) = additive_valuation v S := by
  unfold additive_valuation
  rw [sum_image (Fin.succ_injective _).injOn]
  simp only [pad,Fin.cons_succ]

lemma pad_dominates {v : Fin m → ℝ} (p : ∀ g, 0 < v g) {A B : Finset (Fin (m+1))}
    (na : 0 ∉ A) (hb : 0 ∈ B) :
    additive_valuation (pad v) A < additive_valuation (pad v) B := by
  have sub : A ⊆ (univ : Finset (Fin m)).image Fin.succ := by
    intro g hg
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show g ≠ 0 by rintro rfl; exact na hg)
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  calc
    _ ≤ additive_valuation (pad v) (univ.image Fin.succ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => (pad_pos p z).le)
    _ = additive_valuation v univ := pad_val _ _
    _ < pad v 0 := by simp [pad,additive_valuation]
    _ ≤ additive_valuation (pad v) B := single_le_sum (fun z _ => (pad_pos p z).le) hb

lemma strip (hn : 0 < n) (u : Fin (n+1) → Fin m → ℝ) (p : ∀ i g, 0 < u i g)
    (σ : Fin (m+1) → Fin (n+1)) (ef : is_efx_goods (fun i => pad (u i)) σ)
    (ord : ∀ i j, i < j → additive_valuation (pad (u i)) (bundle_of σ j) ≤
      additive_valuation (pad (u i)) (bundle_of σ i)) :
    ∃ τ : Fin m → Fin n, is_efx_goods (fun i => u i.succ) τ ∧
      ∀ i j, i < j → additive_valuation (u i.succ) (bundle_of τ j) ≤
        additive_valuation (u i.succ) (bundle_of τ i) := by
  have owner : σ 0 = 0 := by
    by_contra ne
    have h := ord 0 (σ 0) (lt_of_le_of_ne (Fin.zero_le _) (fun e => ne e.symm))
    exact (pad_dominates (p 0) (A := bundle_of σ 0) (B := bundle_of σ (σ 0))
      (fun z => ne (mem_filter.mp z).2) (mem_filter.mpr ⟨mem_univ _,rfl⟩)).not_ge h
  have first : 0 ∈ bundle_of σ 0 := mem_filter.mpr ⟨mem_univ _,owner⟩
  have other (g : Fin m) : σ g.succ ≠ 0 := by
    intro e
    let i := (⟨0,hn⟩ : Fin n).succ
    have nz : i ≠ 0 := Fin.succ_ne_zero _
    have h := ef i 0 nz g.succ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have ha : 0 ∉ bundle_of σ i := fun z => nz ((mem_filter.mp z).2.symm.trans owner)
    have hb : 0 ∈ (bundle_of σ 0).erase g.succ :=
      mem_erase.mpr ⟨(Fin.succ_ne_zero _).symm,first⟩
    exact (pad_dominates (p i) ha hb).not_ge h
  let τ := fun g : Fin m => (σ g.succ).pred (other g)
  have ht (g) : (τ g).succ = σ g.succ := Fin.succ_pred _ _
  have eq (j : Fin n) : bundle_of σ j.succ = (bundle_of τ j).image Fin.succ := by
    ext x
    constructor
    · intro hx
      have hj := (mem_filter.mp hx).2
      have nz : x ≠ 0 := by
        rintro rfl
        exact Fin.succ_ne_zero j (hj.symm.trans owner)
      obtain ⟨g,rfl⟩ := Fin.exists_succ_eq_of_ne_zero nz
      have val : τ g = j := Fin.succ_injective _ ((ht g).trans hj)
      exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,val⟩,rfl⟩
    intro hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(ht g).symm.trans (congrArg Fin.succ (mem_filter.mp hg).2)⟩
  refine ⟨τ,?_,?_⟩
  · intro i j ne g hg
    have mem : g.succ ∈ bundle_of σ j.succ := by
      rw [eq]
      exact mem_image_of_mem _ hg
    have h := ef i.succ j.succ ((Fin.succ_injective _).ne ne) g.succ mem
    rw [eq j,eq i,← image_erase (Fin.succ_injective _),pad_val,pad_val] at h
    exact h
  intro i j ij
  have h := ord i.succ j.succ (Fin.succ_lt_succ_iff.mpr ij)
  rw [eq j,eq i,pad_val,pad_val] at h
  exact h

open EfxChoiceOrder in
lemma initial : ∃ u : Fin 3 → Fin 4 → ℝ, (∀ i g, 0 < u i g) ∧
    ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i j, i < j →
      additive_valuation (u i) (bundle_of σ j) ≤ additive_valuation (u i) (bundle_of σ i) := by
  obtain ⟨_,_,_,h,bad⟩ := efx_serial_choice_obstruction
  refine ⟨fun i g => (d i g : ℝ),fun i g => Nat.cast_pos.mpr (h.1 i g),?_⟩
  rintro ⟨σ,ef,ord⟩
  apply bad
  refine ⟨σ,ef,?_⟩
  intro i j ij
  apply (Nat.cast_le (α := ℝ)).mp
  unfold EfxChoiceOrder.S EfxChoiceOrder.V
  rw [Nat.cast_sum,Nat.cast_sum]
  exact ord i j ij

end EfxSerial
open Finset

theorem efx_serial_failure_all (n : ℕ) (hn : 3 ≤ n) :
    ∃ u : Fin n → Fin (n+1) → ℝ, (∀ i g, 0 < u i g) ∧
    ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i j, i < j →
      additive_valuation (u i) (bundle_of σ j) ≤ additive_valuation (u i) (bundle_of σ i) := by
  induction n,hn using Nat.le_induction with
  | base => exact EfxSerial.initial
  | succ n hn ih =>
    obtain ⟨v,p,bad⟩ := ih
    let u : Fin (n+1) → Fin (n+1) → ℝ := Fin.cons (fun _ => 1) v
    have pos (i g) : 0 < u i g := by
      cases i using Fin.cases with
      | zero => simp [u]
      | succ i => simpa only [u,Fin.cons_succ] using p i g
    refine ⟨fun i => EfxSerial.pad (u i),fun i => EfxSerial.pad_pos (pos i),?_⟩
    rintro ⟨σ,ef,ord⟩
    apply bad
    simpa only [u,Fin.cons_succ] using EfxSerial.strip (by omega) u pos σ ef ord
