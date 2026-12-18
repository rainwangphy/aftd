import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairOneThirdSelection

/-!
# ef1_repair_one_third_cut

Topic: fair_division   Node: 059bb2b181b9

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Write a two-agent allocation as the first bundle X and its complement. Assume both EF1 inequalities for nonnegative additive values v and f. Replace v by a nonnegative w which changes at most one good and preserves strict comparisons of all bundles. There is a first bundle V satisfying both EF1 inequalities for w and f with three times the size of its symmetric difference from X at most m+16.
-/

namespace RepairUpdate
open Finset
variable {m : ℕ} {X : Finset (Fin m)} {v w : Fin m → ℝ} {g : Fin m}

private theorem same (hg : ∀ y, y ≠ g → w y = v y)
    {S : Finset (Fin m)} (hs : g ∉ S) : ∑ x ∈ S, w x = ∑ x ∈ S, v x :=
  sum_congr rfl fun x hx => hg x (by rintro rfl; contradiction)

private theorem le (hg : ∀ y, y ≠ g → w y = v y) (l : w g ≤ v g)
    (S : Finset (Fin m)) : ∑ x ∈ S, w x ≤ ∑ x ∈ S, v x := by
  apply sum_le_sum
  intro x hx
  by_cases e : x = g
  · exact e.symm ▸ l
  · exact (hg x e).le

private theorem boundary (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ y, y ≠ g → w y = v y)
    (ord : ∀ S T : Finset (Fin m), (∑ x ∈ S, v x) < (∑ x ∈ T, v x) →
      (∑ x ∈ S, w x) < ∑ x ∈ T, w x)
    (good : (∑ x ∈ Xᶜ, v x) ≤ (∑ x ∈ X, v x) ∨
      ∃ y ∈ Xᶜ, (∑ x ∈ (Xᶜ).erase y, v x) ≤ ∑ x ∈ X, v x)
    (bad : ¬ ((∑ x ∈ Xᶜ, w x) ≤ (∑ x ∈ X, w x) ∨
      ∃ y ∈ Xᶜ, (∑ x ∈ (Xᶜ).erase y, w x) ≤ ∑ x ∈ X, w x)) :
    ∃ y ∈ Xᶜ, (∑ x, v x) = 2 * (∑ x ∈ X, v x) + v y ∧
      ((g ∉ X ∧ v g < v y ∧ v g < w g) ∨ (g ∈ X ∧ 0 < v g ∧ w g < v g)) := by
  push Not at bad
  have yn : (Xᶜ).Nonempty := by
    by_contra! hn
    have := bad.1
    rw [hn,sum_empty] at this
    exact (sum_nonneg (s := X) (fun x _ => hw x)).not_gt this
  obtain ⟨y,hy,ey⟩ : ∃ y ∈ Xᶜ, (∑ x ∈ (Xᶜ).erase y, v x) ≤ ∑ x ∈ X, v x := by
    rcases good with h|h
    · obtain ⟨y,hy⟩ := yn
      exact ⟨y,hy,by linarith only [h,sum_erase_add _ v hy,hv y]⟩
    · exact h
  have ge := le_of_not_gt fun h => (bad.2 y hy).not_gt (ord _ _ h)
  refine ⟨y,hy,by linarith only [ey,ge,sum_erase_add _ v hy,sum_add_sum_compl X v],?_⟩
  by_cases gx : g ∈ X
  · have eq := same hg (S := (Xᶜ).erase y) (fun z => mem_compl.mp (mem_of_mem_erase z) gx)
    have l : w g < v g := by
      by_contra! t
      have a := le (fun x hx => (hg x hx).symm) t X
      linarith only [a,ey,eq,bad.2 y hy]
    exact Or.inr ⟨gx,lt_of_le_of_lt (hw _) l,l⟩
  · have eq := same hg gx
    have l : v g < w g := by
      by_contra! t
      have a := le hg t ((Xᶜ).erase y)
      linarith only [a,ey,eq,bad.2 y hy]
    have gc := mem_compl.mpr gx
    have ez := same hg (notMem_erase g Xᶜ)
    exact Or.inl ⟨gx,by linarith only [ey,eq,ez,bad.2 g gc,sum_erase_add _ v hy,sum_erase_add _ v gc],l⟩

end RepairUpdate

theorem ef1_repair_one_third_cut {m : ℕ} {X : Finset (Fin m)} {g : Fin m}
    {v w f : Fin m → ℝ} (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ y, y ≠ g → w y = v y)
    (ord : ∀ S T : Finset (Fin m), (∑ x ∈ S, v x) < (∑ x ∈ T, v x) →
      (∑ x ∈ S, w x) < ∑ x ∈ T, w x)
    (good : (∑ x ∈ Xᶜ, v x) ≤ (∑ x ∈ X, v x) ∨
      ∃ y ∈ Xᶜ, (∑ x ∈ (Xᶜ).erase y, v x) ≤ ∑ x ∈ X, v x)
    (other : (∑ x ∈ X, f x) ≤ (∑ x ∈ Xᶜ, f x) ∨
      ∃ y ∈ X, (∑ x ∈ X.erase y, f x) ≤ ∑ x ∈ Xᶜ, f x) :
    ∃ V : Finset (Fin m), 3 * (symmDiff X V).card ≤ m + 16 ∧
      ((∑ x ∈ Vᶜ, w x) ≤ (∑ x ∈ V, w x) ∨
        ∃ y ∈ Vᶜ, (∑ x ∈ (Vᶜ).erase y, w x) ≤ ∑ x ∈ V, w x) ∧
      ((∑ x ∈ V, f x) ≤ (∑ x ∈ Vᶜ, f x) ∨
        ∃ y ∈ V, (∑ x ∈ V.erase y, f x) ≤ ∑ x ∈ Vᶜ, f x) := by
  classical
  let G (V : Finset (Fin m)) := (∑ x ∈ Vᶜ, w x) ≤ (∑ x ∈ V, w x) ∨
    ∃ y ∈ Vᶜ, (∑ x ∈ (Vᶜ).erase y, w x) ≤ ∑ x ∈ V, w x
  by_cases b : G X
  · exact ⟨X,by simp,b,other⟩
  obtain ⟨y,hy,tot,alt⟩ := RepairUpdate.boundary hv hw hg ord good b
  have tie (V : Finset (Fin m)) (a) (na : a ∉ V) (chg : g ∈ V ↔ g ∉ X)
      (t : (∑ x, v x) ≤ 2 * (∑ x ∈ V, v x) + v a) : G V := by
    have va := Finset.mem_compl.mpr na
    have l : (∑ x ∈ (Vᶜ).erase a, v x) ≤ ∑ x ∈ V, v x := by
      linarith only [t,Finset.sum_add_sum_compl V v,Finset.sum_erase_add _ v va]
    refine Or.inr ⟨a,va,?_⟩
    rcases alt with ⟨gx,_,gt⟩|⟨gx,_,gt⟩
    · have gv := chg.mpr gx
      rw [RepairUpdate.same hg (S := (Vᶜ).erase a)
        (fun z => Finset.mem_compl.mp (Finset.mem_of_mem_erase z) gv)]
      exact l.trans (RepairUpdate.le (fun z hz => (hg z hz).symm) gt.le V)
    · rw [RepairUpdate.same hg (S:=V) (fun z => chg.mp z gx)]
      exact (RepairUpdate.le hg gt.le _).trans l
  by_cases nx : X.Nonempty
  · obtain ⟨h,hh,hx⟩ : ∃ h ∈ X, 2 * (∑ x ∈ X, f x) ≤ (∑ x, f x) + f h := by
      rcases other with r | ⟨a,ha,r⟩
      · obtain ⟨a,ha⟩ := nx
        exact ⟨a,ha,by linarith only [r,hf a,Finset.sum_add_sum_compl X f]⟩
      · exact ⟨a,ha,by linarith only [r,Finset.sum_erase_add _ f ha,Finset.sum_add_sum_compl X f]⟩
    have high (V : Finset (Fin m)) (l : (∑ x, v x) < 2 * (∑ x ∈ V, v x)) : G V :=
      Or.inl (ord Vᶜ V (by linarith only [l,Finset.sum_add_sum_compl V v])).le
    have strict (V : Finset (Fin m)) (a) (na : a ∉ V)
        (t : (∑ x, v x) < 2 * (∑ x ∈ V, v x) + v a) : G V := by
      have va := Finset.mem_compl.mpr na
      exact Or.inr ⟨a,va,(ord _ _ (by
        linarith only [t,Finset.sum_add_sum_compl V v,Finset.sum_erase_add _ v va])).le⟩
    obtain ⟨V,gv,bd,a,ha,eq⟩ := ef1_repair_one_third_selection hv hh ⟨y,rfl⟩ hx tot
      (alt.imp (fun u => ⟨u.1,u.2.1⟩) (fun u => ⟨u.1,u.2.1⟩)) G high strict tie
    exact ⟨V,bd,gv,Or.inr ⟨a,ha,by linarith only [eq,Finset.sum_add_sum_compl V f,Finset.sum_erase_add _ f ha]⟩⟩
  · have ex := Finset.not_nonempty_iff_eq_empty.mp nx
    have gx : g ∉ X := by simp [ex]
    have gy : y ≠ g := by
      have := (alt.resolve_right (fun t => gx t.1)).2.1
      exact fun t => (ne_of_gt this) (congrArg v t)
    have empty : symmDiff X {g} = ({g} : Finset (Fin m)) := by
      ext x
      simp [Finset.mem_symmDiff,ex]
    refine ⟨{g},by rw [empty,Finset.card_singleton]; omega,tie _ y (by simp [gy]) (by simp [gx]) ?_,
      Or.inr ⟨g,by simp,?_⟩⟩
    · rw [ex,Finset.sum_empty] at tot
      rw [Finset.sum_singleton]
      linarith [hv g]
    · simp only [Finset.erase_singleton,Finset.sum_empty]
      exact Finset.sum_nonneg fun x _ => hf x
