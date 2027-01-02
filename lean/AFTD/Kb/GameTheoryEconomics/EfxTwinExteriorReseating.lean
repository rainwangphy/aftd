import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_twin_exterior_reseating

Topic: fair_division   Node: 0e63610d01cb

Provenance: helper lemma. OP-7, IN-3999. Obstruction to keeping the two exterior payments on their original goods in efx_twin_minimum_return. The three markets use the first table of 102547 before perturbation. No common valuation or minimum hypothesis is claimed here.

For the three specified seven-good markets k=0,1,2, the three positive rows on goods 0 through 4 are the same across markets and all singleton values are at most the respective floors. The displayed starts are partial allocations of pairs, with agent k on the returned goods 5 and 6. Each holder values her pair at least at her peak and each other pair strictly below her floor. Each market has a complete EFX allocation at the peak prices. In market k no complete EFX assignment can simultaneously pay k her lower fee on all goods and both remaining agents their floors counting only their goods numbered 0 through 4.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace EfxReseat
open Finset
abbrev I := Fin 3
abbrev J := Fin 7
abbrev Map := J → I
def R : Finset J := {0,1,2,3,4}
def floor : I → ℕ := ![6400,5376,5888]
def fee : I → ℕ := ![6398,5374,5886]
def peak : I → ℕ := ![6401,5377,5888]
def v : I → I → J → ℕ :=
  ![![![1544,3088,4128,3648,1664,6400,1],![1032,2064,2080,2112,3712,1,5374],
      ![3592,2576,2592,2624,1152,1,5886]],
    ![![1544,3088,4128,3648,1664,1,6398],![1032,2064,2080,2112,3712,5376,1],
      ![3592,2576,2592,2624,1152,2,5885]],
    ![![1544,3088,4128,3648,1664,1665,4732],![1032,2064,2080,2112,3712,1,5372],
      ![3592,2576,2592,2624,1152,5887,1]]]

def start : I → I → Finset J :=
  ![![{5,6},{3,4},{0,2}],![{2,3},{5,6},{0,1}],![{2,3},{1,4},{5,6}]]
def finish : I → Map :=
  ![![2,2,1,0,0,0,1],![2,2,1,1,0,1,0],![2,1,1,0,1,2,0]]
def payval (k i : I) (S : Finset J) : ℕ := ∑ g ∈ S, v k i g
noncomputable def u (k i : I) (g : J) : ℝ := v k i g
def required (k i : I) := if i=k then fee i else floor i
def domain (k i : I) := if i=k then (univ : Finset J) else R
lemma castVal (k i : I) (S : Finset J) :
    additive_valuation (u k i) S = (payval k i S : ℝ) := by
  simp [additive_valuation,payval,u]

variable {σ : Map} {i k : I}
def Safe (k : I) (σ : Map) (i : I) :=
  ∀ j, i ≠ j → ∀ x ∈ bundle_of σ j, payval k i ((bundle_of σ j).erase x) ≤ payval k i (bundle_of σ i)
def Paid (k : I) (σ : Map) (i : I) :=
  required k i ≤ payval k i (bundle_of σ i ∩ domain k i)

lemma upper (k : I) (T : Finset J) (avoid : ∀ g ∈ T, σ g ≠ i) :
    payval k i (bundle_of σ i) ≤ payval k i (univ \ T) := by
  apply sum_le_sum_of_subset
  exact fun g h => mem_sdiff.mpr ⟨mem_univ _,fun t => avoid g t (mem_filter.mp h).2⟩

lemma cost (h : Paid k σ i) (T : Finset J)
    (low : payval k i (domain k i \ T) < required k i) : ¬ (∀ g ∈ T, σ g ≠ i) := by
  intro e
  apply low.not_ge
  apply le_trans h
  apply sum_le_sum_of_subset
  intro g t
  obtain ⟨s,b⟩ := mem_inter.mp t
  exact mem_sdiff.mpr ⟨b,fun w => e g w (mem_filter.mp s).2⟩

lemma object (h : Safe k σ i) (j : Fin 3) (ne : i ≠ j) (x : Fin 7) (T Z : Finset (Fin 7))
    (no : x ∉ Z) (win : payval k i (univ \ T) < payval k i Z) :
    (∀ g ∈ T, σ g ≠ i) → σ x = j → (∀ g ∈ Z, σ g = j) → False := by
  intro t e z
  have zx : Z ⊆ (bundle_of σ j).erase x := by
    intro g hg
    exact mem_erase.mpr ⟨fun v => no (v ▸ hg), mem_filter.mpr ⟨mem_univ _,z g hg⟩⟩
  have b : payval k i Z ≤ payval k i ((bundle_of σ j).erase x) := sum_le_sum_of_subset zx
  exact win.not_ge ((b.trans (h j ne x (mem_filter.mpr ⟨mem_univ _,e⟩))).trans (upper k T t))

lemma impossible0 (σ : Map) (sat : ∀ i, Safe 0 σ i)
    (pay : ∀ i, Paid 0 σ i) : False := by
  have h0 := cost (pay 1) {1,4} (by decide)
  have h1 := cost (pay 1) {2,4} (by decide)
  have h2 := cost (pay 1) {3,4} (by decide)
  have h3 := cost (pay 0) {2,3,5} (by decide)
  have h4 := cost (pay 1) {1,2,3} (by decide)
  have h5 := cost (pay 2) {0,1,4} (by decide)
  have h6 := cost (pay 2) {0,2,4} (by decide)
  have h7 := cost (pay 2) {0,3,4} (by decide)
  have h8 := cost (pay 2) {1,2,3} (by decide)
  have h9 := cost (pay 0) {0,1,2,5} (by decide)
  have h10 := cost (pay 0) {0,1,3,5} (by decide)
  have h11 := object (sat 1) 2 (by decide) 1 {0,1,2,6} {0,6} (by decide) (by decide)
  have h12 := object (sat 1) 2 (by decide) 1 {0,1,3,6} {0,6} (by decide) (by decide)
  have h13 := object (sat 1) 2 (by decide) 2 {0,1,2,6} {0,6} (by decide) (by decide)
  have h14 := object (sat 1) 2 (by decide) 2 {0,2,3,6} {0,6} (by decide) (by decide)
  have h15 := object (sat 1) 2 (by decide) 3 {0,1,3,6} {0,6} (by decide) (by decide)
  have h16 := object (sat 1) 2 (by decide) 3 {0,2,3,6} {0,6} (by decide) (by decide)
  have h17 := object (sat 1) 0 (by decide) 5 {1,2,5,6} {1,6} (by decide) (by decide)
  have h18 := object (sat 1) 0 (by decide) 5 {1,3,5,6} {1,6} (by decide) (by decide)
  have h19 := object (sat 1) 0 (by decide) 5 {1,2,5,6} {2,6} (by decide) (by decide)
  have h20 := object (sat 1) 0 (by decide) 5 {2,3,5,6} {2,6} (by decide) (by decide)
  have h21 := object (sat 1) 0 (by decide) 5 {1,3,5,6} {3,6} (by decide) (by decide)
  have h22 := object (sat 1) 0 (by decide) 5 {2,3,5,6} {3,6} (by decide) (by decide)
  have h23 := object (sat 2) 1 (by decide) 4 {1,2,4,6} {1,6} (by decide) (by decide)
  have h24 := object (sat 2) 1 (by decide) 4 {1,3,4,6} {1,6} (by decide) (by decide)
  have h25 := object (sat 2) 1 (by decide) 4 {1,2,4,6} {2,6} (by decide) (by decide)
  have h26 := object (sat 2) 1 (by decide) 4 {2,3,4,6} {2,6} (by decide) (by decide)
  have h27 := object (sat 2) 1 (by decide) 4 {1,3,4,6} {3,6} (by decide) (by decide)
  have h28 := object (sat 2) 1 (by decide) 4 {2,3,4,6} {3,6} (by decide) (by decide)
  have h29 := object (sat 0) 2 (by decide) 0 {0,1,2,3,4} {1,2} (by decide) (by decide)
  have h30 := object (sat 0) 1 (by decide) 4 {0,1,2,3,4} {1,2} (by decide) (by decide)
  have h31 := object (sat 0) 2 (by decide) 0 {0,1,2,3,4} {1,3} (by decide) (by decide)
  have h32 := object (sat 0) 1 (by decide) 4 {0,1,2,3,4} {1,3} (by decide) (by decide)
  have h33 := object (sat 0) 2 (by decide) 0 {0,1,2,3,4} {2,3} (by decide) (by decide)
  have h34 := object (sat 0) 1 (by decide) 4 {0,1,2,3,4} {2,3} (by decide) (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
  have all : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have s0 := all (σ 0)
  have s1 := all (σ 1)
  have s2 := all (σ 2)
  have s3 := all (σ 3)
  have s4 := all (σ 4)
  have s5 := all (σ 5)
  have s6 := all (σ 6)
  grind (splits := 50) only

lemma impossible1 (σ : Map) (sat : ∀ i, Safe 1 σ i)
    (pay : ∀ i, Paid 1 σ i) : False := by
  have h0 := cost (pay 0) {2,3} (by decide)
  have h1 := cost (pay 0) {0,1,2} (by decide)
  have h2 := cost (pay 0) {0,1,3} (by decide)
  have h3 := cost (pay 0) {1,2,4} (by decide)
  have h4 := cost (pay 0) {1,3,4} (by decide)
  have h5 := cost (pay 2) {0,1,2} (by decide)
  have h6 := cost (pay 2) {0,1,3} (by decide)
  have h7 := cost (pay 2) {0,2,3} (by decide)
  have h8 := cost (pay 2) {0,2,4} (by decide)
  have h9 := cost (pay 2) {0,3,4} (by decide)
  have h10 := cost (pay 2) {1,2,3} (by decide)
  have h11 := cost (pay 1) {1,2,3,5} (by decide)
  have h12 := object (sat 0) 2 (by decide) 0 {0,1,6} {1,6} (by decide) (by decide)
  have h13 := object (sat 0) 2 (by decide) 0 {0,2,6} {2,6} (by decide) (by decide)
  have h14 := object (sat 0) 2 (by decide) 0 {0,3,6} {3,6} (by decide) (by decide)
  have h15 := object (sat 2) 0 (by decide) 2 {1,2,6} {1,6} (by decide) (by decide)
  have h16 := object (sat 2) 0 (by decide) 3 {1,3,6} {1,6} (by decide) (by decide)
  have h17 := object (sat 2) 0 (by decide) 3 {2,3,6} {2,6} (by decide) (by decide)
  have h18 := object (sat 0) 1 (by decide) 5 {0,2,4,5,6} {4,6} (by decide) (by decide)
  have h19 := object (sat 0) 1 (by decide) 5 {0,3,4,5,6} {4,6} (by decide) (by decide)
  have h20 := object (sat 1) 2 (by decide) 0 {0,1,2,3,4} {1,4} (by decide) (by decide)
  have h21 := object (sat 1) 0 (by decide) 2 {0,1,2,3,4} {1,4} (by decide) (by decide)
  have h22 := object (sat 1) 0 (by decide) 3 {0,1,2,3,4} {1,4} (by decide) (by decide)
  have h23 := object (sat 1) 2 (by decide) 0 {0,1,2,3,4} {2,4} (by decide) (by decide)
  have h24 := object (sat 1) 0 (by decide) 3 {0,1,2,3,4} {2,4} (by decide) (by decide)
  have h25 := object (sat 1) 2 (by decide) 0 {0,1,2,3,4} {3,4} (by decide) (by decide)
  have h26 := object (sat 2) 1 (by decide) 5 {2,3,4,5,6} {4,6} (by decide) (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have all : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have s0 := all (σ 0)
  have s1 := all (σ 1)
  have s2 := all (σ 2)
  have s3 := all (σ 3)
  have s4 := all (σ 4)
  have s5 := all (σ 5)
  have s6 := all (σ 6)
  grind (splits := 50) only

lemma impossible2 (σ : Map) (sat : ∀ i, Safe 2 σ i)
    (pay : ∀ i, Paid 2 σ i) : False := by
  have h0 := cost (pay 0) {2,3} (by decide)
  have h1 := cost (pay 1) {1,4} (by decide)
  have h2 := cost (pay 1) {3,4} (by decide)
  have h3 := cost (pay 0) {0,1,3} (by decide)
  have h4 := cost (pay 0) {1,2,4} (by decide)
  have h5 := cost (pay 0) {1,3,4} (by decide)
  have h6 := cost (pay 1) {1,2,3} (by decide)
  have h7 := cost (pay 2) {1,2,3,5} (by decide)
  have h8 := object (sat 1) 0 (by decide) 2 {1,2,6} {1,6} (by decide) (by decide)
  have h9 := object (sat 1) 0 (by decide) 3 {1,3,6} {1,6} (by decide) (by decide)
  have h10 := object (sat 1) 0 (by decide) 3 {2,3,6} {2,6} (by decide) (by decide)
  have h11 := object (sat 0) 1 (by decide) 4 {2,4,5,6} {2,6} (by decide) (by decide)
  have h12 := object (sat 0) 1 (by decide) 4 {0,1,4,5,6} {1,6} (by decide) (by decide)
  have h13 := object (sat 0) 1 (by decide) 4 {0,3,4,5,6} {3,6} (by decide) (by decide)
  have h14 := object (sat 1) 2 (by decide) 5 {0,1,2,5,6} {0,6} (by decide) (by decide)
  have h15 := object (sat 1) 2 (by decide) 5 {0,1,3,5,6} {0,6} (by decide) (by decide)
  have h16 := object (sat 1) 2 (by decide) 5 {0,2,3,5,6} {0,6} (by decide) (by decide)
  have h17 := object (sat 2) 0 (by decide) 2 {0,1,2,3,4} {0,1} (by decide) (by decide)
  have h18 := object (sat 2) 0 (by decide) 3 {0,1,2,3,4} {0,1} (by decide) (by decide)
  have h19 := object (sat 2) 1 (by decide) 4 {0,1,2,3,4} {0,1} (by decide) (by decide)
  have h20 := object (sat 2) 0 (by decide) 3 {0,1,2,3,4} {0,2} (by decide) (by decide)
  have h21 := object (sat 2) 0 (by decide) 4 {0,1,2,3,4} {0,2} (by decide) (by decide)
  have h22 := object (sat 2) 1 (by decide) 4 {0,1,2,3,4} {0,2} (by decide) (by decide)
  have h23 := object (sat 2) 1 (by decide) 4 {0,1,2,3,4} {0,3} (by decide) (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have all : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have s0 := all (σ 0)
  have s1 := all (σ 1)
  have s2 := all (σ 2)
  have s3 := all (σ 3)
  have s4 := all (σ 4)
  have s5 := all (σ 5)
  have s6 := all (σ 6)
  grind (splits := 50) only


def NoBoth (k : I) :=
  ¬ ∃ σ, is_efx_goods (u k) σ ∧ ∀ i, (required k i : ℝ) ≤
    additive_valuation (u k i) (bundle_of σ i ∩ domain k i)

lemma move (k : I) : NoBoth k := by
  rintro ⟨σ,e,p⟩
  have sat (i) : Safe k σ i := by
    intro j ij x hx
    have t := e i j ij x hx
    rwa [castVal,castVal,Nat.cast_le] at t
  have pay (i) : Paid k σ i := by
    have t := p i
    rw [castVal,Nat.cast_le] at t
    exact t
  fin_cases k
  · exact impossible0 σ sat pay
  · exact impossible1 σ sat pay
  · exact impossible2 σ sat pay

lemma startValues (k i : I) :
    peak i ≤ payval k i (start k i) ∧ ∀ j, i ≠ j → payval k i (start k j) < floor i := by
  revert k i
  decide

lemma endValues (k i : I) :
    peak i ≤ payval k i (bundle_of (finish k) i) ∧ Safe k (finish k) i := by
  revert k i
  unfold Safe
  decide

end EfxReseat
open EfxReseat Finset

theorem efx_twin_exterior_reseating :
    (∀ k l i, ∀ g ∈ R, u k i g = u l i g) ∧
    (∀ k i g, 0 < u k i g ∧ u k i g ≤ (EfxReseat.floor i : ℝ)) ∧
    ∀ k, is_partial_allocation (start k) ∧ start k k = {5,6} ∧
      (∀ i, (start k i).card = 2 ∧
        (peak i : ℝ) ≤ additive_valuation (u k i) (start k i) ∧
        ∀ j, i ≠ j → additive_valuation (u k i) (start k j) < (EfxReseat.floor i : ℝ)) ∧
      (∃ σ, is_efx_goods (u k) σ ∧ ∀ i,
        (peak i : ℝ) ≤ additive_valuation (u k i) (bundle_of σ i)) ∧ NoBoth k := by
  refine ⟨?_,?_,?_⟩
  · have e : ∀ k l i, ∀ g ∈ R, v k i g = v l i g := by decide
    intro k l i g hg
    exact congrArg Nat.cast (e k l i g hg)
  · have e : ∀ k i g, 0 < v k i g ∧ v k i g ≤ EfxReseat.floor i := by decide
    intro k i g
    unfold u
    exact_mod_cast e k i g
  intro k
  have z : ∀ k, is_partial_allocation (start k) ∧ start k k = {5,6} ∧
      ∀ i, (start k i).card = 2 := by unfold is_partial_allocation; decide
  refine ⟨(z k).1,(z k).2.1,?_,⟨finish k,?_,?_⟩,move k⟩
  · intro i
    simp only [castVal,Nat.cast_le,Nat.cast_lt]
    exact ⟨(z k).2.2 i,startValues k i⟩
  · intro i j ne g hg
    rw [castVal,castVal,Nat.cast_le]
    exact (endValues k i).2 j ne g hg
  intro i
  rw [castVal,Nat.cast_le]
  exact (endValues k i).1
