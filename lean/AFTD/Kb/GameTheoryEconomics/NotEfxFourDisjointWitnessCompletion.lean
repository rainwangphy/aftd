import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# not_efx_four_disjoint_witness_completion

Topic: fair_division   Node: ce175605fba2

Provenance: helper lemma. OP-7, IN-3602, first conditions stage. Candidate four-agent extension of arXiv:2612.45371 Theorem 9(i), requiring two disjoint witness pairs. The one-witness and chain extensions fail by efx_three_witness_completion_failure and efx_chain_witness_completion_failure. Neither theorem rules out this version.

There are four agents with nonnegative additive valuations and nonnegative floors, and a partial EFX allocation meeting the floors with two disjoint directed witness pairs, for which no complete EFX allocation meets the floors. Agent 0 witnesses toward 1, and 2 toward 3. For each witness her own bundle is at least as good as the indicated target bundle, which meets her floor and covers every one-good deletion from the two remaining bundles. Deletions include zero-valued goods.
-/

namespace EfxDisjointEight
open Finset
abbrev B := Finset (Fin 8)
def w : Fin 4 → Fin 8 → ℕ :=
  ![![439,76,405,479,448,921,738,105], ![380,34,395,221,277,810,758,16],
    ![226,8,188,66,436,520,530,85], ![236,12,282,526,86,630,644,105]]
def f : Fin 4 → ℕ := ![920,809,520,630]
def X : Fin 4 → B := ![{3,4},{0,1,2},{6},{5}]
def u (i : Fin 4) (g : Fin 8) : ℝ := w i g
def cost (i : Fin 4) (S : B) : ℕ := ∑ g ∈ S, w i g
lemma cast_val (i : Fin 4) (S : B) : additive_valuation (u i) S = (cost i S : ℝ) := by
  simp [cost, additive_valuation,u]
def meets (Y : Fin 4 → B) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ Y j, cost i ((Y j).erase g) ≤ cost i (Y i)
instance (Y : Fin 4 → B) : Decidable (meets Y) := by unfold meets;infer_instance
end EfxDisjointEight

namespace EfxDisjointEight
open Finset
abbrev G := Fin 8
-- Split the remaining goods into one seat and the stock for later rows.
-- Truncated subtraction tracks the unmet part of the floor.
def split (i : Fin 4) (k : B → List G → Bool) : List G → B → List G → ℕ → Bool
  | [], S, L, n => decide (0 < n) || k S L
  | g::gs, S, L, n =>
    split i k gs (insert g S) L (n - w i g) && split i k gs S (g::L) n
def seat (i : Fin 4) (k : B → List G → Bool) (gs : List G) : Bool :=
  split i k gs ∅ [] (f i)
def lastSeat (A B' C D : B) (L : List G) : Bool :=
  !L.isEmpty || decide (¬ meets ![A,B',C,D])
def reject := seat 0 fun A => seat 1 fun B' => seat 2 fun C => seat 3 (lastSeat A B' C)
def stock : List G := [5,6,0,2,3,4,1,7]
end EfxDisjointEight

namespace EfxDisjointEight
open Finset
lemma step (i : Fin 4) (k : B → List G → Bool) (T : B)
    (gs : List G) (S : B) (L : List G) (n : ℕ)
    (rich : n ≤ cost i (gs.toFinset ∩ T)) (h : split i k gs S L n = true) :
    ∃ R : List G, R.toFinset = L.toFinset ∪ (gs.toFinset \ T) ∧
      k (S ∪ (gs.toFinset ∩ T)) R = true := by
  induction gs generalizing S L n with
  | nil =>
    have ne : n = 0 := by simpa [cost] using rich
    exact ⟨L,by simp,by simpa [split,ne] using h⟩
  | cons g gs ih =>
    rw [split, Bool.and_eq_true] at h
    rw [List.toFinset_cons] at rich ⊢
    by_cases mem : g ∈ T
    · have a : insert g gs.toFinset ∩ T = insert g (gs.toFinset ∩ T) := by
        ext x
        by_cases e : x = g <;> simp [e,mem]
      have b : insert g gs.toFinset \ T = gs.toFinset \ T := by
        ext x
        by_cases e : x = g <;> simp [e,mem]
      have bd : n - w i g ≤ cost i (gs.toFinset ∩ T) := by
        rw [a] at rich
        unfold cost at rich ⊢
        by_cases inside : g ∈ gs.toFinset ∩ T
        · rw [insert_eq_of_mem inside] at rich
          exact (Nat.sub_le n _).trans rich
        rw [sum_insert (by exact inside),add_comm] at rich
        exact Nat.sub_le_iff_le_add.mpr rich
      obtain ⟨R,eq,good⟩ := ih _ _ _ bd h.1
      rw [a,b]
      exact ⟨R,eq,by simpa [union_insert,insert_union] using good⟩
    · have a : insert g gs.toFinset ∩ T = gs.toFinset ∩ T := by
        ext x
        by_cases e : x = g <;> simp [e,mem]
      have b : insert g gs.toFinset \ T = insert g (gs.toFinset \ T) := by
        ext x
        by_cases e : x = g <;> simp [e,mem]
      rw [a] at rich
      obtain ⟨R,eq,good⟩ := ih _ _ _ rich h.2
      rw [a,b]
      exact ⟨R,by simpa [union_insert,insert_union] using eq,good⟩

lemma chooseSeat (i : Fin 4) (k : B → List G → Bool) (T : B) (gs : List G)
    (sub : T ⊆ gs.toFinset) (rich : f i ≤ cost i T) (h : seat i k gs = true) :
    ∃ R : List G, R.toFinset = gs.toFinset \ T ∧ k T R = true := by
  have a : gs.toFinset ∩ T = T := inter_eq_right.mpr sub
  have z := step i k T gs ∅ [] (f i) (by rwa [a]) h
  simpa [a] using z
end EfxDisjointEight

namespace EfxDisjointEight
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma rejected : reject stock = true := by decide +kernel
end EfxDisjointEight

namespace EfxDisjointEight
open Finset
lemma positive (i : Fin 4) (g : Fin 8) : 0 < u i g :=
  Nat.cast_pos.mpr ((by decide : ∀ i g, 0 < w i g) i g)
lemma initial : is_partial_allocation X := by unfold is_partial_allocation;decide
lemma rich (i : Fin 4) : (f i : ℝ) ≤ additive_valuation (u i) (X i) := by
  rw [cast_val]
  exact Nat.cast_le.mpr ((by decide : ∀ i, f i ≤ cost i (X i)) i)
lemma below (i j : Fin 4) (g : Fin 8) (hg : g ∈ X j) :
    additive_valuation (u i) ((X j).erase g) < (f i : ℝ) := by
  rw [cast_val]
  exact Nat.cast_lt.mpr ((by decide : ∀ i j, ∀ g ∈ X j, cost i ((X j).erase g) < f i) i j g hg)
lemma witness (i j : Fin 4) (h : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) :
    (f i : ℝ) = additive_valuation (u i) (X j) ∧
    additive_valuation (u i) (X j) < additive_valuation (u i) (X i) := by
  have z : ∀ i j, (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) →
      f i = cost i (X j) ∧ cost i (X j) < cost i (X i) := by decide
  rw [cast_val,cast_val]
  exact ⟨congrArg Nat.cast (z i j h).1,Nat.cast_lt.mpr (z i j h).2⟩
end EfxDisjointEight

namespace EfxDisjointEight
open Finset
lemma impossible (σ : G → Fin 4) (ok : is_efx_goods u σ)
    (floor : ∀ i, (f i : ℝ) ≤ additive_valuation (u i) (bundle_of σ i)) : False := by
  let Y := bundle_of σ
  have rich (i) : f i ≤ cost i (Y i) := by
    have h := floor i
    rw [cast_val] at h
    exact_mod_cast h
  have pass : meets Y := by
    intro i j ne g hg
    have h := ok i j ne g hg
    rw [cast_val,cast_val] at h
    exact_mod_cast h
  have mem (g) (i) : g ∈ Y i ↔ σ g = i := by simp [Y,bundle_of]
  have all : stock.toFinset = univ := by decide
  have cert := rejected
  unfold reject at cert
  obtain ⟨L,eL,zL⟩ := chooseSeat 0 _ (Y 0) stock (by rw [all];exact subset_univ _) (rich _) cert
  have s1 : Y 1 ⊆ L.toFinset := by
    intro g hg
    rw [eL,all]
    simp [mem,(mem g 1).mp hg]
  obtain ⟨M,eM,zM⟩ := chooseSeat 1 _ (Y 1) L s1 (rich _) zL
  have s2 : Y 2 ⊆ M.toFinset := by
    intro g hg
    rw [eM,eL,all]
    simp [mem,(mem g 2).mp hg]
  obtain ⟨N,eN,zN⟩ := chooseSeat 2 _ (Y 2) M s2 (rich _) zM
  have s3 : Y 3 ⊆ N.toFinset := by
    intro g hg
    rw [eN,eM,eL,all]
    simp [mem,(mem g 3).mp hg]
  obtain ⟨R,eR,zR⟩ := chooseSeat 3 _ (Y 3) N s3 (rich _) zN
  have em : R.toFinset = ∅ := by
    rw [eR,eN,eM,eL,all]
    ext g
    simp only [mem_sdiff,mem,mem_univ,notMem_empty,iff_false]
    generalize σ g = r
    fin_cases r <;> decide
  have nil : R = [] := by simpa using em
  have eq : ![Y 0,Y 1,Y 2,Y 3] = Y := by funext i;fin_cases i <;> rfl
  simp [lastSeat,nil,eq,pass] at zR
end EfxDisjointEight

open EfxDisjointEight

theorem not_efx_four_disjoint_witness_completion :
    ¬ (∀ (m : ℕ) (u : Fin 4 → Fin m → ℝ) (f : Fin 4 → ℝ)
    (X : Fin 4 → Finset (Fin m)),
    (∀ i g, 0 ≤ u i g) → (∀ i, 0 ≤ f i) → is_partial_allocation X →
    (∀ i, f i ≤ additive_valuation (u i) (X i)) →
    (∀ i j, i ≠ j → ∀ g ∈ X j,
      additive_valuation (u i) ((X j).erase g) ≤ additive_valuation (u i) (X i)) →
    (∀ i j : Fin 4, (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) →
      f i ≤ additive_valuation (u i) (X j) ∧
      additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ g ∈ X k,
        additive_valuation (u i) ((X k).erase g) ≤ additive_valuation (u i) (X j)) →
    ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ additive_valuation (u i) (bundle_of σ i)) := by
  intro claim
  obtain ⟨σ,ef,lo⟩ := claim 8 u (fun i => (f i : ℝ)) X
    (fun i g => (EfxDisjointEight.positive i g).le) (fun i => Nat.cast_nonneg _)
    EfxDisjointEight.initial rich (fun i j _ g hg => (below i j g hg).le.trans (rich i))
    (fun i j h => ⟨(witness i j h).1.le,(witness i j h).2.le,
      fun k _ _ g hg => (below i k g hg).le.trans (witness i j h).1.le⟩)
  exact EfxDisjointEight.impossible σ ef lo
