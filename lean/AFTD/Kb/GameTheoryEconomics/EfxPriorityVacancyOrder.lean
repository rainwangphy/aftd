import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_priority_vacancy_order

Topic: fair_division   Node: 6369879b6c44

Provenance: original. Related work: OP-7, IN-3824. Order restriction for arbitrary numbers of distinct positive additive rows, in response to the priority gap in experiment 99192. Compare arXiv:2612.45371 Definition 5 on joint vacancies and our efx_failed_completion_free_pair. The second phase refines its transfer proof to track the previously occupied set inside the new vacant slot. This is a condition on one specified priority row and the other rows only across the best vacancy threshold.

Fix any finite numbers n and m and strictly positive additive real item values for the n agents on the m goods. Choose agent e. A vacancy V for e is a bundle at slot e in a complete assignment of the goods in which every agent other than e passes EFX against all rival slots. Assume that for every bundle T that e values strictly above all of her vacancies, every other agent i strictly prefers T to V with any one item x removed, for every vacancy V for e and every x in V. Then a complete EFX assignment exists in which e receives at least her value of every vacancy for e.
-/

set_option maxHeartbeats 1200000
namespace EfxThreshold
open Finset EfxFlow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (e : Fin n)
abbrev Table (n m : ℕ) := Fin n → Finset (Fin m)
def ready (T : Finset (Fin m)) (X : Table n m) (i : Fin n) : Prop :=
  val u i T ≤ val u i (X i) ∧ ∀ j, j ≠ e → ∀ g ∈ X j,
    val u i ((X j).erase g) ≤ val u i (X i)
def waiting (T : Finset (Fin m)) (X : Table n m) : Prop :=
  ∃ b, b ≠ e ∧ X b = T ∧ ∀ i, i ≠ e → i ≠ b → ready u e T X i

lemma shift (hu : ∀ i g, 0 < u i g) (T : Finset (Fin m))
    (X : Table n m) (hd : is_partial_allocation X)
    (hw : waiting u e T X) (bad : ¬∀ i, i ≠ e → ready u e T X i) :
    ∃ Y, is_partial_allocation Y ∧ Y e = X e ∧ waiting u e T Y ∧
      (∑ i, (Y i).card) < ∑ i, (X i).card := by
  classical
  obtain ⟨b,be,bt,paid⟩ := hw
  have fail : ¬ready u e T X b := by
    intro h
    apply bad
    intro i hi
    by_cases ib : i = b
    · exact ib.symm ▸ h
    exact paid i hi ib
  have fail' : ¬∀ j, j ≠ e → ∀ g ∈ X j, val u b ((X j).erase g) ≤ val u b (X b) :=
    fun h => fail ⟨le_of_eq (congrArg (val u b) bt.symm),h⟩
  push Not at fail'
  obtain ⟨k,ke,g,hg,wants⟩ := fail'
  let F := (univ : Finset (Finset (Fin m))).filter
    (fun D => ∃ j, j ≠ e ∧ ∃ x ∈ X j, D = (X j).erase x)
  obtain ⟨D,hD,opt⟩ := F.exists_max_image (val u b)
    ⟨(X k).erase g,mem_filter.mpr ⟨mem_univ _,k,ke,g,hg,rfl⟩⟩
  have gain := wants.trans_le (opt _ (mem_filter.mpr ⟨mem_univ _,k,ke,g,hg,rfl⟩))
  obtain ⟨j,je,x,hx,eq⟩ := (mem_filter.mp hD).2
  subst D
  have jb : j ≠ b := by
    rintro rfl
    exact not_lt_of_ge (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun z _ _ => (hu j z).le)) gain
  let p := Equiv.swap b j
  let Y (i : Fin n) := if i = b then (X j).erase x else X (p i)
  have sub (i) : Y i ⊆ X (p i) := by
    by_cases h : i = b
    · subst i
      simp only [Y,if_true,p,Equiv.swap_apply_left]
      exact erase_subset _ _
    simp [Y,h]
  have same (i) (ib : i ≠ b) (ij : i ≠ j) : Y i = X i := by
    simp [Y,ib,p,Equiv.swap_apply_of_ne_of_ne ib ij]
  have pe : p e = e := Equiv.swap_apply_of_ne_of_ne (Ne.symm be) (Ne.symm je)
  have yb : Y b = (X j).erase x := by simp [Y]
  refine ⟨Y,fun i k ne => (hd _ _ (p.injective.ne ne)).mono (sub i) (sub k),
    same _ (Ne.symm be) (Ne.symm je),⟨j,je,by simp [Y,jb,p,bt],?_⟩,?_⟩
  · intro i ie ij
    by_cases ib : i = b
    · subst i
      refine ⟨?_,?_⟩
      · rw [← bt,yb]
        exact gain.le
      intro l le t ht
      rw [yb]
      exact le_trans (show val u b ((Y l).erase t) ≤ val u b ((X (p l)).erase t) from
        sum_le_sum_of_subset_of_nonneg (erase_subset_erase t (sub l)) (fun z _ _ => (hu b z).le))
        (opt _ (mem_filter.mpr ⟨mem_univ _,p l,fun h => le (p.injective (h.trans pe.symm)),t,sub l ht,rfl⟩))
    have ok := paid i ie ib
    refine ⟨by rw [same i ib ij];exact ok.1,?_⟩
    intro l le t ht
    rw [same i ib ij]
    exact le_trans (show val u i ((Y l).erase t) ≤ val u i ((X (p l)).erase t) from
      sum_le_sum_of_subset_of_nonneg (erase_subset_erase t (sub l)) (fun z _ _ => (hu i z).le))
      (ok.2 (p l) (fun h => le (p.injective (h.trans pe.symm))) t (sub l ht))
  · calc
      _ < ∑ i, (X (p i)).card := by
        refine sum_lt_sum (fun i _ => card_le_card (sub i)) ⟨b,mem_univ _,?_⟩
        rw [yb,show p b = j from Equiv.swap_apply_left _ _]
        exact card_erase_lt_of_mem hx
      _ = _ := Equiv.sum_comp p (fun i => (X i).card)

lemma prepare (hu : ∀ i g, 0 < u i g) (T : Finset (Fin m))
    (X : Table n m) (hd : is_partial_allocation X) (hw : waiting u e T X) :
    ∃ σ, X e ⊆ bundle_of σ e ∧ good u e (fun _ => T) σ := by
  classical
  let F := univ.filter (fun Y : Table n m =>
    is_partial_allocation Y ∧ Y e = X e ∧ waiting u e T Y)
  obtain ⟨Y,hy,opt⟩ := F.exists_min_image (fun Y => ∑ i, (Y i).card)
    ⟨X,mem_filter.mpr ⟨mem_univ _,hd,rfl,hw⟩⟩
  obtain ⟨dis,eq,w⟩ := (mem_filter.mp hy).2
  have ok : ∀ i, i ≠ e → ready u e T Y i := by
    by_contra bad
    obtain ⟨Z,dz,ze,wz,lt⟩ := shift u e hu T Y dis w bad
    exact not_lt_of_ge (opt Z (mem_filter.mpr ⟨mem_univ _,dz,ze.trans eq,wz⟩)) lt
  obtain ⟨σ,sub,old⟩ := begin_seating e Y dis
  refine ⟨σ,eq ▸ sub,?_⟩
  intro i hi
  rw [old i hi]
  refine ⟨(ok i hi).1,fun j hj => ?_⟩
  rw [old j hj]
  exact (ok i hi).2 j hj

def reserve (A T : Finset (Fin m)) (V : Finset (Fin m)) : Prop :=
  A ⊂ V ∨ ∃ i, i ≠ e ∧ ∃ x ∈ V, val u i T ≤ val u i (V.erase x)

lemma repair (hu : ∀ i g, 0 < u i g) (A T : Finset (Fin m))
    (σ : Fin m → Fin n) (hs : good u e (fun _ => T) σ)
    (no : ¬ ∀ i, i ≠ e → efx_seated u σ i) :
    ∃ ρ, good u e (fun _ => T) ρ ∧ reserve u e A T (bundle_of ρ e) ∧
      (∀ i, i ≠ e → val u i (bundle_of σ i) ≤ val u i (bundle_of ρ i)) ∧
      ∃ a, a ≠ e ∧ val u a (bundle_of σ a) < val u a (bundle_of ρ a) := by
  classical
  unfold efx_seated at no
  push Not at no
  obtain ⟨i,hi,j,_,g,hg,h⟩ := no
  have je : j = e := by
    by_contra hn
    exact not_lt_of_ge ((hs i hi).2 _ hn g hg) h
  subst j
  let wants (W : Finset (Fin m)) := ∃ a, a ≠ e ∧ val u a (bundle_of σ a) < val u a W
  let D := (bundle_of σ e).erase g
  let F := D.powerset.filter wants
  obtain ⟨W,ht,opt⟩ := F.exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),i,hi,h⟩⟩
  obtain ⟨sub,a,ha,win⟩ := mem_filter.mp ht
  have proper : W ⊂ bundle_of σ e := ⟨(mem_powerset.mp sub).trans (erase_subset _ _),
    fun rev => notMem_erase g _ (mem_powerset.mp sub (rev hg))⟩
  have safe (b) (hb : b ≠ e) (x) (hx : x ∈ W) :
      val u b (W.erase x) ≤ val u b (bundle_of σ b) := by
    by_contra! larger
    exact not_lt_of_ge (opt (W.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),b,hb,larger⟩))
      (card_erase_lt_of_mem hx)
  obtain ⟨ρ,new,strict,same⟩ := give e σ ha proper
  have gain (b) (hb : b ≠ e) : val u b (bundle_of σ b) ≤ val u b (bundle_of ρ b) := by
    by_cases h : b = a
    · subst b;rw [new];exact win.le
    rw [same b hb h]
  have cover (b) (hb : b ≠ e) (j) (hj : j ≠ e) (x) (hx : x ∈ bundle_of ρ j) :
      val u b ((bundle_of ρ j).erase x) ≤ val u b (bundle_of σ b) := by
    by_cases h : j = a
    · subst j;rw [new] at hx ⊢;exact safe b hb x hx
    rw [same _ hj h] at hx ⊢
    exact (hs b hb).2 _ hj x hx
  obtain ⟨k,hk,hn⟩ := exists_of_ssubset strict
  have sub' : bundle_of σ a ⊆ (bundle_of ρ e).erase k := by
    intro y hy
    exact mem_erase.mpr ⟨fun h => hn (h ▸ hy),strict.1 hy⟩
  have le : val u a (bundle_of σ a) ≤ val u a ((bundle_of ρ e).erase k) :=
    sum_le_sum_of_subset_of_nonneg sub' (fun z _ _ => (hu a z).le)
  rw [← new] at win
  exact ⟨ρ,fun b hb => ⟨(hs b hb).1.trans (gain b hb),
      fun j hj x hx => (cover b hb j hj x hx).trans (gain b hb)⟩,
    Or.inr ⟨a,ha,k,hk,(hs a ha).1.trans le⟩,gain,a,ha,win⟩

lemma finish (hu : ∀ i g, 0 < u i g) (A T : Finset (Fin m))
    (σ₀ : Fin m → Fin n) (hs : good u e (fun _ => T) σ₀)
    (start : reserve u e A T (bundle_of σ₀ e)) :
    ∃ σ, (∀ i, i ≠ e → efx_seated u σ i) ∧ reserve u e A T (bundle_of σ e) ∧
      ∀ i, i ≠ e → val u i T ≤ val u i (bundle_of σ i) := by
  classical
  let F := univ.filter (fun σ : Fin m → Fin n =>
    good u e (fun _ => T) σ ∧ reserve u e A T (bundle_of σ e))
  obtain ⟨σ,hσ,opt⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, val u i (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,hs,start⟩⟩
  obtain ⟨ok,hr⟩ := (mem_filter.mp hσ).2
  refine ⟨σ,?_,hr,fun i hi => (ok i hi).1⟩
  by_contra h
  obtain ⟨ρ,hρ,hh,ge,a,ha,lt⟩ := repair u e hu A T σ ok h
  apply (not_lt_of_ge (opt ρ (mem_filter.mpr ⟨mem_univ _,hρ,hh⟩)))
  exact sum_lt_sum (fun i hi => ge i (mem_erase.mp hi).1)
    ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,lt⟩

lemma nonempty (hu : ∀ i g, 0 < u i g) : ∃ V, efx_vacancy u e V := by
  let σ₀ : Fin m → Fin n := fun _ => e
  have good₀ : good u e (fun _ => ∅) σ₀ := by
    intro i hi
    refine ⟨?_,?_⟩
    · exact sum_le_sum_of_subset_of_nonneg (empty_subset _) (fun z _ _ => (hu i z).le)
    intro j hj g hg
    exact (hj (mem_filter.mp hg).2.symm).elim
  by_cases h : ∀ i, i ≠ e → efx_seated u σ₀ i
  · exact ⟨_,σ₀,rfl,h⟩
  obtain ⟨ρ,hs,hr,_⟩ := repair u e hu ∅ ∅ σ₀ good₀ h
  obtain ⟨σ,hσ,_⟩ := finish u e hu ∅ ∅ ρ hs hr
  exact ⟨_,σ,rfl,hσ⟩

lemma raise (hu : ∀ i g, 0 < u i g) {A B : Finset (Fin m)}
    (hj : efx_joint_vacancy u e A B) (x : Fin m) (hx : x ∈ B) :
    ∃ σ, (∀ i, i ≠ e → efx_seated u σ i) ∧ reserve u e A (B.erase x) (bundle_of σ e) ∧
      ∀ i, i ≠ e → val u i (B.erase x) ≤ val u i (bundle_of σ i) := by
  obtain ⟨σ,b,be,rfl,rfl,hσ⟩ := hj
  let X (i : Fin n) := if i = e then insert x (bundle_of σ e) else (bundle_of σ i).erase x
  have he : X e = insert x (bundle_of σ e) := by simp [X]
  have mem {i} (hi : i ≠ e) {g} (hg : g ∈ X i) : g ≠ x ∧ σ g = i := by
    rw [show X i = (bundle_of σ i).erase x from if_neg hi] at hg
    exact ⟨(mem_erase.mp hg).1,(mem_filter.mp (mem_erase.mp hg).2).2⟩
  have own {i} {g} (hg : g ∈ X i) : (if g = x then e else σ g) = i := by
    by_cases hi : i = e
    · subst i
      rw [he] at hg
      rcases mem_insert.mp hg with h|h
      · rw [if_pos h]
      simp [(mem_filter.mp h).2]
    exact (if_neg (mem hi hg).1).trans (mem hi hg).2
  have hd : is_partial_allocation X := fun i j h => disjoint_left.mpr
    (fun _ hi hj => h ((own hi).symm.trans (own hj)))
  have hw : waiting u e ((bundle_of σ b).erase x) X := by
    refine ⟨b,be,if_neg be,?_⟩
    intro i hi ib
    have ni : x ∉ bundle_of σ i := fun h => ib
      (((mem_filter.mp h).2 : σ x = i).symm.trans (mem_filter.mp hx).2)
    have eq : X i = bundle_of σ i := by simp [X,hi,ni]
    refine ⟨by rw [eq];exact hσ i hi ib b ib x hx,?_⟩
    intro j hj g hg
    by_cases ij : i = j
    · subst j
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun z _ _ => (hu i z).le)
    have sub : X j ⊆ bundle_of σ j := fun z hz => mem_filter.mpr ⟨mem_univ _,(mem hj hz).2⟩
    rw [eq]
    exact le_trans (show val u i ((X j).erase g) ≤ val u i ((bundle_of σ j).erase g) from
      sum_le_sum_of_subset_of_nonneg (erase_subset_erase g sub) (fun z _ _ => (hu i z).le))
      (hσ i hi ib j ij g (sub hg))
  obtain ⟨ρ,hρ,ok⟩ := prepare u e hu _ X hd hw
  rw [he] at hρ
  exact finish u e hu _ _ ρ ok (Or.inl ⟨(subset_insert x _).trans hρ,fun rev =>
    be (((mem_filter.mp hx).2 : σ x = b).symm.trans
      (mem_filter.mp (rev (hρ (mem_insert_self _ _)))).2)⟩)
end EfxThreshold

open Finset EfxThreshold EfxFlow in

theorem efx_priority_vacancy_order {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (e : Fin n)
    (agree : ∀ T, (∀ V, efx_vacancy u e V →
        additive_valuation (u e) V < additive_valuation (u e) T) →
      ∀ V, efx_vacancy u e V → ∀ i, i ≠ e → ∀ x ∈ V,
        additive_valuation (u i) (V.erase x) < additive_valuation (u i) T) :
    ∃ σ, is_efx_goods u σ ∧ ∀ V, efx_vacancy u e V →
      additive_valuation (u e) V ≤ additive_valuation (u e) (bundle_of σ e) := by
  classical
  let F := univ.filter (efx_vacancy u e)
  obtain ⟨V,hV⟩ := EfxThreshold.nonempty u e hu
  obtain ⟨A,ha,opt⟩ := F.exists_max_image (val u e)
    ⟨V,mem_filter.mpr ⟨mem_univ _,hV⟩⟩
  obtain ⟨σ,rfl,ok⟩ := (mem_filter.mp ha).2
  have bound (W) (hw : efx_vacancy u e W) :=
    opt W (mem_filter.mpr ⟨mem_univ _,hw⟩)
  refine ⟨σ,?_,bound⟩
  intro i
  by_cases h : i = e
  · subst i
    intro j ej x hx
    by_contra! fail
    have joint : efx_joint_vacancy u e (bundle_of σ e) (bundle_of σ j) :=
      ⟨σ,j,Ne.symm ej,rfl,rfl,fun k ke _ => ok k ke⟩
    obtain ⟨ρ,hρ,alt,_⟩ := EfxThreshold.raise u e hu joint x hx
    have vac : efx_vacancy u e (bundle_of ρ e) := ⟨ρ,rfl,hρ⟩
    rcases alt with sub|⟨k,hk,g,hg,le⟩
    · obtain ⟨g,hg,hn⟩ := exists_of_ssubset sub
      exact not_lt_of_ge (bound _ vac)
        (sum_lt_sum_of_subset sub.1 hg hn (hu e g) (fun z _ _ => (hu e z).le))
    exact not_lt_of_ge le (agree _ (fun W hw => (bound W hw).trans_lt fail) _ vac k hk g hg)
  exact ok i h
