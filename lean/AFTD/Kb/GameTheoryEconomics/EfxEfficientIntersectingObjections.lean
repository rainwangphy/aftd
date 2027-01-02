import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeSpareShape
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_efficient_intersecting_objections

Topic: fair_division   Node: c6ae9e21b37d

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Generalize EfxShape.trade from efx_three_spare_shape using a possibly different spare at each seat.

For an arbitrary real additive profile, a disjoint partial allocation X Pareto efficient among all allocations with its multiset of sizes, any pool of unused goods U, and any nonempty subset R of agents with no two vertex-disjoint ordinary envy edges inside R, some agent j in R can accept any one good of U without any other agent of R objecting to a one-good deletion from the enlarged bundle. No starting EFX condition is needed.
-/

set_option maxHeartbeats 1400000
namespace EfxCollision
open Finset EfxRound EfxTwin
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m}
    {U : Bag m} {R : Finset (Fin n)} {a g : Fin n → Fin m} {p : Equiv.Perm (Fin n)}

def Intersect (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (R : Finset (Fin n)) :=
  ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, ∀ l ∈ R,
    EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (X j) → EfxTwin.V (u k) (X k) < EfxTwin.V (u k) (X l) →
    i ≠ k → j ≠ l → i ≠ l → k ≠ j → False

def ticket (g a : Fin n → Fin m) (p : Equiv.Perm (Fin n)) (i : Fin n) :=
  if a i = g i then g (p i) else a i

def give (X : Fin n → Bag m) (g a : Fin n → Fin m) (p : Equiv.Perm (Fin n)) (i : Fin n) :=
  if a (p i) = g (p i) then X (p i)
  else insert (ticket g a p i) ((X (p i)).erase (a (p i)))

lemma avoid (dis : is_partial_allocation X) (free : ∀ i j, g i ∉ X j)
    (mark : ∀ i, a i ∈ insert (g i) (X i)) (p : Equiv.Perm (Fin n)) (i j) :
    ticket g a p i ∉ (X j).erase (a j) := by
  intro hm
  obtain ⟨ne,z⟩ := mem_erase.mp hm
  by_cases e : a i = g i
  · rw [ticket,if_pos e] at z
    exact free _ _ z
  rw [ticket,if_neg e] at z ne
  exact disjoint_left.mp (dis i j (fun eq => ne (congrArg a eq)))
    ((mem_insert.mp (mark i)).resolve_left e) z

lemma unique (dis : is_partial_allocation X) (free : ∀ i j, g i ∉ X j)
    (mark : ∀ i, a i ∈ insert (g i) (X i)) (star : Intersect u X R)
    (step : ∀ i, p i ≠ i → i ∈ R ∧ p i ∈ R ∧
      EfxTwin.V (u i) (X i) < EfxTwin.V (u i) ((insert (g (p i)) (X (p i))).erase (a (p i))))
    (i j) (ne : i ≠ j) (hi : a (p i) ≠ g (p i)) (hj : a (p j) ≠ g (p j))
    (eq : ticket g a p i = ticket g a p j) : False := by
  unfold ticket at eq
  split_ifs at eq with ei ej ej
  · have head (b) (h : a b = g b) (nxt : a (p b) ≠ g (p b)) :
        p.symm b ∈ R ∧ b ∈ R ∧ EfxTwin.V (u (p.symm b)) (X (p.symm b)) < EfxTwin.V (u (p.symm b)) (X b) := by
      have mov : p (p.symm b) ≠ p.symm b := by
        rw [Equiv.apply_symm_apply]
        intro e
        have fixed := congrArg p e
        rw [Equiv.apply_symm_apply] at fixed
        exact nxt (by rw [fixed,h])
      have t := step _ mov
      rw [Equiv.apply_symm_apply,h,erase_insert (free _ _)] at t
      exact t
    obtain ⟨bi,ir,iv⟩ := head i ei hi
    obtain ⟨bj,jr,jv⟩ := head j ej hj
    refine star _ bi _ ir _ bj _ jr iv jv (p.symm.injective.ne ne) ne ?_ ?_
    · intro e
      have x := congrArg p e
      rw [Equiv.apply_symm_apply] at x
      exact hj (by rw [← x,ei])
    intro e
    have x := congrArg p e
    rw [Equiv.apply_symm_apply] at x
    exact hi (by rw [← x,ej])
  · exact free (p i) j (eq.symm ▸ (mem_insert.mp (mark j)).resolve_left ej)
  · exact free (p j) i (eq ▸ (mem_insert.mp (mark i)).resolve_left ei)
  exact disjoint_left.mp (dis i j ne) ((mem_insert.mp (mark i)).resolve_left ei)
    (eq.symm ▸ (mem_insert.mp (mark j)).resolve_left ej : a i ∈ X j)

lemma impossible (dis : is_partial_allocation X) (opt : FullEff u X univ)
    (free : ∀ i j, g i ∉ X j) (mark : ∀ i, a i ∈ insert (g i) (X i))
    (star : Intersect u X R)
    (step : ∀ i, p i ≠ i → i ∈ R ∧ p i ∈ R ∧
      EfxTwin.V (u i) (X i) < EfxTwin.V (u i) ((insert (g (p i)) (X (p i))).erase (a (p i))))
    (z) (mov : p z ≠ z) : False := by
  have skip := avoid dis free mark p
  have old (i) (e : a (p i) = g (p i)) : X (p i) = (X (p i)).erase (a (p i)) := by
    rw [e,erase_eq_of_notMem (free _ _)]
  have ok : is_partial_allocation (give X g a p) := by
    intro i j ne
    have sep := (dis _ _ (p.injective.ne ne)).mono
      (erase_subset (a (p i)) _) (erase_subset (a (p j)) _)
    unfold give
    split_ifs with ei ej ej
    · exact dis _ _ (p.injective.ne ne)
    · rw [old i ei]
      exact disjoint_insert_right.mpr ⟨skip j _,sep⟩
    · rw [old j ej]
      exact disjoint_insert_left.mpr ⟨skip i _,sep⟩
    exact disjoint_insert_left.mpr ⟨fun t => (mem_insert.mp t).elim
      (unique dis free mark star step i j ne ei ej) (skip _ _),
        disjoint_insert_right.mpr ⟨skip _ _,sep⟩⟩
  have sz (i) : (give X g a p i).card = (X (p i)).card := by
    unfold give
    split
    · rfl
    next ne =>
      rw [card_insert_of_notMem (skip i (p i))]
      exact card_erase_add_one ((mem_insert.mp (mark _)).resolve_left ne)
  have gain (i) (neq : p i ≠ i) : EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (give X g a p i) := by
    apply (step i neq).2.2.trans_le
    unfold give
    split
    next e => rw [e,erase_insert (free _ _)]
    next ne =>
      have le : u i (g (p i)) ≤ u i (ticket g a p i) := by
        unfold ticket
        split
        · exact le_rfl
        next no =>
          exact opt.cheap dis (fun _ => subset_univ _) (mem_univ _) (free _) i _
            ((mem_insert.mp (mark i)).resolve_left no)
      rw [erase_insert_of_ne (Ne.symm ne)]
      unfold EfxTwin.V additive_valuation
      rw [sum_insert (show g (p i) ∉ (X (p i)).erase (a (p i)) from
        fun t => free _ _ (mem_erase.mp t).2),sum_insert (skip i (p i))]
      exact add_le_add_left le _
  refine (gain z mov).not_ge (opt _ p ok (fun _ => subset_univ _) sz ?_ z)
  intro i
  by_cases e : p i = i
  · unfold give ticket
    rw [e]
    split
    · exact le_rfl
    next ne => rw [insert_erase ((mem_insert.mp (mark _)).resolve_left ne)]
  exact (gain i e).le
end EfxCollision
open Finset EfxRound EfxTwin EfxCollision

theorem efx_efficient_intersecting_objections {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Fin n → Bag m) (U : Bag m) (R : Finset (Fin n))
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (opt : FullEff u X univ) (non : R.Nonempty) (star : Intersect u X R) :
    ∃ j ∈ R, ∀ i ∈ R, i ≠ j → ∀ g ∈ U, Pass (u i) (X i) (insert g (X j)) := by
  classical
  by_contra! bad
  unfold Pass at bad
  push Not at bad
  let : Nonempty ↥R := non.to_subtype
  have fail (j : ↥R) : ∃ i : ↥R, i ≠ j ∧ ∃ g ∈ U, ∃ x ∈ insert g (X j),
      EfxTwin.V (u i) (X i) < EfxTwin.V (u i) ((insert g (X j)).erase x) := by
    obtain ⟨i,ir,ne,g,gu,x,xg,lt⟩ := bad j j.property
    exact ⟨⟨i,ir⟩,fun h => ne (congrArg Subtype.val h),g,gu,x,xg,lt⟩
  choose f ne b bu x mark lt using fail
  let w (i j : ↥R) : ℝ := if i = j then 0 else if f j = i then 1 else -1
  obtain ⟨p,weak,z,strict⟩ := finite_envy_cycle_improvement w
    (fun j => ⟨f j,by simp [w,ne j]⟩)
  let q : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p
  have qp (i : ↥R) : q i = (p i).val := Equiv.Perm.ofSubtype_apply_of_mem p i.property
  obtain ⟨s,sr⟩ := non
  let g (i) := if h : i ∈ R then b ⟨i,h⟩ else b ⟨s,sr⟩
  let a (i) := if h : i ∈ R then x ⟨i,h⟩ else g i
  have gg (i : ↥R) : g i = b i := by simp [g,i.property]
  have aa (i : ↥R) : a i = x i := by simp [a,i.property]
  have fr (i j) : g i ∉ X j := by
    apply disjoint_left.mp (free j)
    unfold g
    split <;> exact bu _
  have ma (i) : a i ∈ insert (g i) (X i) := by
    by_cases h : i ∈ R
    · simpa [a,g,h] using mark ⟨i,h⟩
    simp [a,h]
  refine EfxCollision.impossible (p:=q) dis opt fr ma star ?_ z ?_
  · intro i ni
    have ir : i ∈ R := by
      by_contra no
      exact ni (Equiv.Perm.ofSubtype_apply_of_not_mem p no)
    let t : ↥R := ⟨i,ir⟩
    have mov : p t ≠ t := fun e => ni ((qp t).trans (congrArg Subtype.val e))
    have edge : f (p t) = t := by
      by_contra no
      have aux := weak t
      norm_num [w,mov.symm,no] at aux
    have win := lt (p t)
    rw [edge] at win
    change i ∈ R ∧ q t ∈ R ∧ EfxTwin.V (u i) (X i) <
      EfxTwin.V (u i) ((insert (g (q t)) (X (q t))).erase (a (q t)))
    rw [qp,gg,aa]
    exact ⟨ir,(p t).property,win⟩
  intro eq
  rw [qp] at eq
  exact strict.ne (congrArg (w z) (Subtype.ext eq).symm)
