import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfGainOrder
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction

/-!
# mixed_manna_first_common_bundles

Topic: fair_division   Node: bf3534ebeae1

Provenance: helper lemma. IN-3657, OP-13. First-test condition for mixed_manna_gain_selection after sign reduction. Compare arXiv:1807.10684 Theorem 2, arXiv:2607.17811 Theorem 4.3, and the unrestricted obstruction in mixed_manna_unrestricted_gain_obstruction. Experiments 96286, 96296, 96316, 96317, 96319.

For three additive agents with weakly common item signs and no simultaneous nonnegative allocation, let a nonempty family of unfair efficient assignments block every first gain test. There are cyclic low barriers in the family, with floors L given by the minima outside the target roles. Write H for the values the three complainants give to their respective target bundles. In each row L is strictly below H and H is nonpositive. Any subset T of items held in the disputed pair at all three barriers is either worth at least H in every row or worth at most L in every row. Whether T meets all H levels is unchanged on passing to any subset retaining every item whose positive values reach H minus L in all rows or whose negative values are at most L minus H in all rows.
-/

namespace MannaFirst
open MannaBoundary MannaSplit MannaGain MixedManna Finset
variable {m : ℕ} {v : Fin 3 → Fin m → ℝ} {S : Finset (Assignment m)}
  {i j k : Fin 3} {A B C : Assignment m} {L H : Fin 3 → ℝ}

def barrier (v : Fin 3 → Fin m → ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3)
    (A : Assignment m) : Prop :=
  fails v A i j ∧ L i ≤ Utility v A i ∧
    ∀ D, Utility v A i < Utility v D i → Utility v A k ≤ Utility v D k → Utility v D j ≤ L j

def freeSet (i j k : Fin 3) (A B C : Assignment m) (T : Finset (Fin m)) : Prop :=
  ∀ t ∈ T, A t ≠ k ∧ B t ≠ i ∧ C t ≠ j

def reaches (v : Fin 3 → Fin m → ℝ) (H : Fin 3 → ℝ) (T : Finset (Fin m)) : Prop :=
  ∀ r, H r ≤ ∑ t ∈ T, v r t

def decisive (v : Fin 3 → Fin m → ℝ) (L H : Fin 3 → ℝ) (t : Fin m) : Prop :=
  (∀ r, H r - L r ≤ v r t) ∨ (∀ r, v r t ≤ L r - H r)

lemma from_low (h : low v S L i j k) : ∃ A ∈ S, barrier v L i j k A := by
  obtain ⟨A,a,_,f,_,p,q⟩ := h
  exact ⟨A,a,f,p i,q⟩

lemma project (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : barrier v L i j k A) (T : Finset (Fin m)) (w : ∀ t ∈ T, A t ≠ k)
    (p : L j < ∑ t ∈ T, v j t) : value v A i j ≤ ∑ t ∈ T, v i t := by
  let D : Assignment m := fun t => if t ∈ T then j else if A t = k then k else i
  have jd : allocation_bundle D j = T := by
    ext t; by_cases z : t ∈ T <;> by_cases x : A t = k <;>
      simp [allocation_bundle,D,z,x,jk.symm,ij]
  have kd : allocation_bundle D k = allocation_bundle A k := by
    ext t
    by_cases z : t ∈ T
    · simp [allocation_bundle,D,z,w t z,jk]
    by_cases x : A t = k <;> simp [allocation_bundle,D,z,x,ki.symm]
  have eq : value v D i i + (∑ t ∈ T, v i t) = value v A i i + value v A i j := by
    rw [← jd]
    change value v D i i + value v D i j = _
    simp only [value,allocation_bundle,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases z : t ∈ T
    · have h := w t z
      rcases show A t = i ∨ A t = j by omega with u|u <;> simp [D,z,u,ij,ij.symm]
    rcases show A t = i ∨ A t = j ∨ A t = k by omega with u|u|u <;>
      simp [D,z,u,ij,jk,ki,ij.symm,jk.symm,ki.symm]
  by_contra! e
  have q := a.2.2 D (by change value v A i i < value v D i i; linarith only [e,eq])
    (by simp only [Utility,value,kd,le_refl])
  apply p.not_ge
  simpa only [Utility,value,jd] using q

lemma sides (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : barrier v L i j k A) (b : barrier v L j k i B) (c : barrier v L k i j C)
    (hi : H i = value v A i j) (hj : H j = value v B j k) (hk : H k = value v C k i)
    (T : Finset (Fin m)) (w : freeSet i j k A B C T) :
    reaches v H T ∨ (∀ r, (∑ t ∈ T, v r t) ≤ L r) := by
  have ai : L i < ∑ t ∈ T, v i t → H k ≤ ∑ t ∈ T, v k t :=
    hk.le.trans ∘ project ki ij jk c T (fun t u => (w t u).2.2)
  have aj : L j < ∑ t ∈ T, v j t → H i ≤ ∑ t ∈ T, v i t :=
    hi.le.trans ∘ project ij jk ki a T (fun t u => (w t u).1)
  have ak : L k < ∑ t ∈ T, v k t → H j ≤ ∑ t ∈ T, v j t :=
    hj.le.trans ∘ project jk ki ij b T (fun t u => (w t u).2.1)
  have li : L i < H i := hi.symm ▸ a.2.1.trans_lt a.1.1
  have lj : L j < H j := hj.symm ▸ b.2.1.trans_lt b.1.1
  have lk : L k < H k := hk.symm ▸ c.2.1.trans_lt c.1.1
  by_cases t : L i < ∑ t ∈ T, v i t
  · have x := ai t
    have y := ak (lk.trans_le x)
    have z := aj (lj.trans_le y)
    left
    intro r
    rcases show r = i ∨ r = j ∨ r = k by omega with rfl|rfl|rfl <;> assumption
  have y : (∑ t ∈ T, v j t) ≤ L j := le_of_not_gt fun u => t (li.trans_le (aj u))
  have z : (∑ t ∈ T, v k t) ≤ L k := le_of_not_gt fun u => y.not_gt (lj.trans_le (ak u))
  have x := le_of_not_gt t
  right
  intro r
  rcases show r = i ∨ r = j ∨ r = k by omega with rfl|rfl|rfl <;> assumption

lemma simplify (side : ∀ T, freeSet i j k A B C T →
    reaches v H T ∨ (∀ r, (∑ t ∈ T, v r t) ≤ L r))
    (T : Finset (Fin m)) (w : freeSet i j k A B C T) :
    ∀ U ⊆ T, (∀ x ∈ T, decisive v L H x → x ∈ U) → (reaches v H T ↔ reaches v H U) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro U ut hu
    by_cases eq : T ⊆ U
    · rw [Subset.antisymm eq ut]
    obtain ⟨x,xt,xu⟩ := not_subset.mp eq
    have sub : T.erase x ⊆ T := erase_subset x T
    have tw : freeSet i j k A B C (T.erase x) := fun y a => w y (sub a)
    have u : U ⊆ T.erase x := by
      intro y a
      exact mem_erase.mpr ⟨by rintro rfl; exact xu a,ut a⟩
    have rest := ih _ (erase_ssubset xt) tw U u (fun y p => hu y (sub p))
    refine Iff.trans ?_ rest
    constructor
    · intro h
      rcases side _ tw with g|g
      · exact g
      exact (xu (hu x xt (Or.inl fun r => by
        linarith only [g r,h r,sum_erase_add _ (v r) xt]))).elim
    intro h
    rcases side _ w with g|g
    · exact g
    exact (xu (hu x xt (Or.inr fun r => by
      linarith only [g r,h r,sum_erase_add _ (v r) xt]))).elim
end MannaFirst
open MannaFirst MannaGain MannaSplit MixedManna Finset

theorem mixed_manna_first_common_bundles {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (nn : ¬ ∃ D, ∀ r, 0 ≤ Utility v D r)
    (S : Finset (Assignment m)) (ne : S.Nonempty) (s : ∀ A ∈ S, bad v A)
    (closed : ¬ opening v S) :
    ∃ (L H : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      bounds v S L ∧ (∀ r, L r < H r ∧ H r ≤ 0) ∧
      ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S,
        barrier v L i j k A ∧ barrier v L j k i B ∧ barrier v L k i j C ∧
        H i = value v A i j ∧ H j = value v B j k ∧ H k = value v C k i ∧
        ∀ T, freeSet i j k A B C T →
          (reaches v H T ∨ (∀ r, (∑ t ∈ T, v r t) ≤ L r)) ∧
          ∀ U ⊆ T, (∀ x ∈ T, decisive v L H x → x ∈ U) →
            (reaches v H T ↔ reaches v H U) := by
  obtain ⟨L,i,j,k,ij,jk,ki,l,x,y,z,n,_⟩ :=
    mixed_manna_first_threshold_obstruction v hs nn S ne s closed
  obtain ⟨A,ha,a⟩ := from_low x
  obtain ⟨B,hb,b⟩ := from_low y
  obtain ⟨C,hc,c⟩ := from_low z
  let H := fun r => if r = i then value v A i j else
                    if r = j then value v B j k else value v C k i
  have hi : H i = value v A i j := if_pos rfl
  have hj : H j = value v B j k := by simp [H,ij.symm]
  have hk : H k = value v C k i := by simp [H,ki,jk.symm]
  refine ⟨L,H,i,j,k,ij,jk,ki,l,?_,A,ha,B,hb,C,hc,a,b,c,hi,hj,hk,?_⟩
  · intro r
    rcases show r = i ∨ r = j ∨ r = k by omega with rfl|rfl|rfl
    · rw [hi]
      exact ⟨a.2.1.trans_lt a.1.1,le_of_not_gt fun u => (n _).not_ge (merge ij jk ki u a.2.2)⟩
    · rw [hj]
      exact ⟨b.2.1.trans_lt b.1.1,le_of_not_gt fun u => (n _).not_ge (merge jk ki ij u b.2.2)⟩
    rw [hk]
    exact ⟨c.2.1.trans_lt c.1.1,le_of_not_gt fun u => (n _).not_ge (merge ki ij jk u c.2.2)⟩
  have g := sides ij jk ki a b c hi hj hk
  exact fun T w => ⟨g T w, MannaFirst.simplify g T w⟩
