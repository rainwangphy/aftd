import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPartialReserveInsertion
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal

/-!
# efx_priority_double_insertion

Topic: fair_division   Node: 6ad4917d6216

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

At a priority optimum, a disjoint table cannot have two safe seats strictly improving the priority agent while every other agent except a single omitted agent either keeps the original seat or takes a safe strict improvement. The two seats are indexed by the priority agent and the omitted agent.
-/

-- Work at the utilities of X. An offer won by i survives all deletion tests and strictly improves i.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ}
abbrev Row (n : ℕ) := Fin n
abbrev Bag (m : ℕ) := Finset (Fin m)
variable (u : Fin n → Fin m → ℝ) (X : Table n m)
abbrev val (i : Fin n) := additive_valuation (u i)
abbrev own (i : Fin n) := val u i (X i)
def safe (T : Bag m) : Prop := ∀ i, ∀ g ∈ T, val u i (T.erase g) ≤ own u X i
def win (i : Fin n) (T : Bag m) : Prop := own u X i < val u i T
def gets (i : Fin n) (T : Bag m) : Prop := safe u X T ∧ win u X i T
def pass (Y : Table n m) := is_partial_allocation Y ∧
  ∀ i j, ∀ g ∈ Y j, val u i ((Y j).erase g) ≤ val u i (Y i)
def pareto : Prop := ∀ Y : Table n m, pass u Y →
    (∀ i, own u X i ≤ own u Y i) → ∀ i, ¬ win u X i (Y i)
def high (v : Fin n) : Prop := ∀ Y : Table n m, pass u Y → ¬ win u X v (Y v)
def calm (v : Fin n) : Prop :=
  (∃ j, win u X j (X v)) → ∀ Y : Table n m, pass u Y → Y v = X v → ∃ i, win u Y i (X v)
def sends (i : Fin n) (g : Fin m) (j : Fin n) : Prop :=
  ∃ T ⊆ insert g (X i), gets u X j T

lemma shrink {D : Bag m} {i : Fin n} (w : win u X i D) :
    ∃ T ⊆ D, ∃ j, gets u X j T := by
  classical
  let A := D.powerset.filter fun T => ∃ j, win u X j T
  obtain ⟨T,ht,lo⟩ := A.exists_min_image card ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),i,w⟩⟩
  obtain ⟨sub, j, hj⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp sub,j,?_,hj⟩
  intro b x hx
  by_contra! gt
  have le := lo (T.erase x) (mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp sub)),b,gt⟩)
  rw [card_erase_of_mem hx] at le
  have := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  omega
end EfxPriorityPool
-- Optimize one priority row, fix its bundle, minimize the number of agents envying it, then optimize the sum.
-- A strict gain for that row may be certified by one vacancy, or two in a table missing two rows.
set_option maxHeartbeats 1500000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)

structure Best : Prop where
  hu : ∀ i g, 0 < u i g
  hx : pass u X
  top : high u X v
  tie : calm u X v
  improve : ∀ Y : Table n m, pass u Y → (∀ i, Y i = X i ∨ win u X i (Y i)) →
    ∀ i, ¬ win u X i (Y i)

lemma chooseBest (hu : ∀ i g, 0 < u i g) : ∃ Z, Best u Z v := by
  classical
  let all := univ.filter (pass u)
  have ne : all.Nonempty := by
    refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => by simp,?_⟩⟩
    intro i j g hg
    exact (notMem_empty _ hg).elim
  obtain ⟨A,ha,va⟩ := all.exists_max_image (fun Z => own u Z v) ne
  let B := all.filter (fun Z => Z v = A v)
  have ab : A ∈ B := mem_filter.mpr ⟨ha,rfl⟩
  let C := B.filter fun Z => ∀ i, ¬win u Z i (A v)
  let D := if C.Nonempty then C else B
  have nb : D.Nonempty := by unfold D;split <;> first | assumption | exact ⟨A,ab⟩
  have sub : D ⊆ B := by unfold D;split;exact filter_subset _ _;exact Subset.refl _
  obtain ⟨Z,hz,opt⟩ := D.exists_max_image (fun Z => ∑ i, own u Z i) nb
  obtain ⟨za,eq⟩ := mem_filter.mp (sub hz)
  refine ⟨Z,hu,(mem_filter.mp za).2,?_,?_,?_⟩
  · intro Y hy ht
    unfold win own at ht
    rw [eq] at ht
    exact (not_lt_of_ge (va Y (mem_filter.mpr ⟨mem_univ _,hy⟩))) ht
  · rintro ⟨i,hi⟩ Y hy ey
    by_contra! h
    have yc : Y ∈ C := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,ey.trans eq⟩,by rw [← eq];exact h⟩
    have zc : Z ∈ C := by simpa [D,show C.Nonempty from ⟨Y,yc⟩] using hz
    rw [eq] at hi
    exact (mem_filter.mp zc).2 i hi
  intro Y hy better i hi
  have fy : Y ∈ all := mem_filter.mpr ⟨mem_univ _,hy⟩
  have ye : Y v = A v := by
    rcases better v with h|w
    · exact h.trans eq
    unfold win own at w
    rw [eq] at w
    exact ((not_lt_of_ge (va _ fy)) w).elim
  have ge (j) : own u Z j ≤ own u Y j := by
    rcases better j with h|w
    · unfold own;rw [h]
    exact w.le
  have hyb : Y ∈ B := mem_filter.mpr ⟨fy,ye⟩
  have yd : Y ∈ D := by
    unfold D at hz ⊢
    split_ifs at hz ⊢ with h
    · refine mem_filter.mpr ⟨hyb,fun j hj => ?_⟩
      exact (mem_filter.mp hz).2 j ((ge j).trans_lt hj)
    exact hyb
  exact (not_lt_of_ge (opt _ yd)) (sum_lt_sum (fun j _ => ge j) ⟨i,mem_univ _,hi⟩)

lemma safe_old (hx : pass u X) (a) : safe u X (X a) := fun i => hx.2 i a

lemma nope (B : Best u X v) (Y : Table n m) (hd : is_partial_allocation Y)
    (rest : ∀ i, Y i = X i ∨ gets u X i (Y i)) (r) (inc : win u X r (Y r)) : False := by
  have hy : pass u Y := by
    refine ⟨hd,fun i j g hg => ?_⟩
    have ge : own u X i ≤ own u Y i := by
      rcases rest i with h|h
      · unfold own;rw [h]
      exact h.2.le
    have ok : safe u X (Y j) := by
      rcases rest j with h|h
      · rw [h];exact safe_old u X B.hx _
      exact h.1
    exact (ok i g hg).trans ge
  exact B.improve Y hy (fun i => (rest i).imp_right And.right) r inc

lemma vacancy (B : Best u X v) (Y : Table n m) (hd : is_partial_allocation Y)
    (fits : ∀ i, i ≠ v → ∀ j, ∀ g ∈ Y j, val u i ((Y j).erase g) ≤ val u i (Y i))
    (up : win u X v (Y v)) : False := by
  obtain ⟨Z,p,dz,_,_,ok,_,either⟩ := efx_partial_reserve_insertion u (fun i g => (B.hu i g).le)
    Y hd {v} v (mem_singleton_self _) (fun _ => 0)
    (fun i h => fits i (fun eq => h (mem_singleton.mpr eq)))
    (fun z hz => ⟨Equiv.refl _,(mem_singleton.mp hz).symm,fun _ _ => rfl,
      fun i hi h => (h (mem_singleton.mp hi)).elim⟩)
  have ge := (either v (Or.inr rfl)).resolve_left fun t => t.1 rfl
  exact B.top (fun i => Z (p i)) ⟨fun i j ne => dz _ _ (p.injective.ne ne),
    fun i j => ok i (p j)⟩ (up.trans_le (ge v (mem_singleton_self _)))

end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_double_insertion {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
    (B : Best u X v) (Y : Table n m) (hd : is_partial_allocation Y)
    (r) (ne : r ≠ v) (sv : gets u X v (Y v)) (sr : gets u X v (Y r))
    (rest : ∀ i, i ≠ r → i ≠ v → Y i = X i ∨ gets u X i (Y i)) : False := by
  have ok (j) : safe u X (Y j) := by
    by_cases h : j = r
    · subst j;exact sr.1
    by_cases h' : j = v
    · subst j;exact sv.1
    rcases rest j h h' with eq|g
    · rw [eq];exact safe_old u X B.hx _
    exact g.1
  have ge (i) (ir : i ≠ r) (iv : i ≠ v) : own u X i ≤ own u Y i := by
    rcases rest i ir iv with h|g
    · unfold own;rw [h]
    exact g.2.le
  let F := ({r,v} : Finset (Fin n))
  let f (i : Fin n) := own u X i
  have good (z) (hz : z ∈ F) : efx_slot_accepts u f Y univ v (Y z) := by
    have lt : win u X v (Y z) := by
      rcases mem_insert.mp hz with rfl|h
      · exact sr.2
      rw [mem_singleton.mp h];exact sv.2
    exact ⟨lt.le,fun j _ g hg => (ok j v g hg).trans lt.le⟩
  have any (z) (hz : z ∈ F) : ∃ p : Equiv.Perm (Fin n), p r = z ∧ (∀ j, j ∉ F → p j = j) ∧
      ∀ i ∈ F, i ≠ r → efx_slot_accepts u f Y univ i (Y (p i)) := by
    refine ⟨Equiv.swap r z,Equiv.swap_apply_left _ _,fun j hj => Equiv.swap_apply_of_ne_of_ne
      (fun h => hj (h.symm ▸ mem_insert_self r {v})) (fun h => hj (h.symm ▸ hz)),?_⟩
    intro i hi ir
    rw [mem_singleton.mp ((mem_insert.mp hi).resolve_left ir)]
    apply good
    rcases mem_insert.mp hz with h|h
    · rw [h];simp [F]
    rw [mem_singleton.mp h];simp [F]
  obtain ⟨Z,p,dz,_,fix,ef,prot,_⟩ := efx_partial_reserve_insertion u (fun i g => (B.hu i g).le)
    Y hd F r (mem_insert_self _ _) f (fun i hi j g hg => (ok j i g hg).trans
      (ge i (fun h => hi (mem_insert.mpr (Or.inl h))) (fun h => hi (mem_insert.mpr
      (Or.inr (mem_singleton.mpr h)))))) any
  have inF := (prot v (mem_insert.mpr (Or.inr (mem_singleton_self _))) ne.symm).1
  apply B.top (fun i => Z (p i)) ⟨fun i j ij => dz _ _ (p.injective.ne ij),fun i j => ef i (p j)⟩
  rw [fix _ inF]
  rcases mem_insert.mp inF with h|h
  · rw [h];exact sr.2
  rw [mem_singleton.mp h];exact sv.2
