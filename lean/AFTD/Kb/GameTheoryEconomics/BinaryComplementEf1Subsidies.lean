import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TwoAgentMonotoneEfcEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.MonotoneShortSlotsEfcSubsidies

/-!
# binary_complement_ef1_subsidies

Topic: fair_division   Node: ab9f959ed77d

Provenance: original. Related work: OP-4563, IN-3510, related to arXiv:2610.14994. A sufficient condition allowing arbitrary higher values on bundles that beat the complement robustly for a binary observer. Compare arXiv:2610.14994, binary_marginals_one_arbitrary_ef1_unit_subsidies and EfcPair.exact_one. Experiment 93507.

For any n at least two and any number m of goods, let v and w be two normalized monotone real valuation profiles with w taking only values zero and one. Suppose that for every set S, if each agent i can remove at most one good from S to make its w-value no higher than the w-value of the complement of S, then v and w agree on S for every agent. Then a complete allocation for v exists that is simultaneously EF1 and envy-freeable by nonnegative subsidies.
-/

set_option maxHeartbeats 1500000
namespace BinaryShield
open Finset
open scoped Classical
variable {n m : ℕ}
abbrev SetG (m : ℕ) := Finset (Fin m)
abbrev Table (n m : ℕ) := Fin n → SetG m → ℝ
variable (w : Table n m)

def Binary := ∀ i S, w i S = 0 ∨ w i S = 1

def Cover (I : Finset (Fin n)) (U : SetG m) (B : Fin n → SetG m) :=
  (∀ i ∈ I, B i ⊆ U) ∧ (∀ x ∈ U, ∃! i, i ∈ I ∧ x ∈ B i)

def Valid (I : Finset (Fin n)) (B : Fin n → SetG m) :=
  ∀ i ∈ I, ∀ j ∈ I, ∃ R : SetG m, R.card ≤ 1 ∧
    w i (B j \ R) ≤ w i (B i) ∧ w i (B j \ R) ≤ w i (B j)ᶜ

lemma two (hw : ∀ i, is_monotone_valuation (w i)) (U : SetG m) (a b : Fin n) (ab : a ≠ b) :
    ∃ B, Cover {a,b} U B ∧ Valid w {a,b} B := by
  let f (i : Fin n) (S : SetG m) := w i (U ∩ S)
  have fm (i) : is_monotone_valuation (f i) := by
    refine ⟨by simpa [f] using (hw i).1,?_⟩
    exact fun _ _ x => (hw i).2 _ _ (inter_subset_inter (Subset.refl _) x)
  obtain ⟨P,x,y⟩ := EfcPair.exact_one (fm a) (fm b)
  let B := fun i : Fin n => if i = a then U ∩ P else U ∩ Pᶜ
  have l : B a = U ∩ P := if_pos rfl
  have r : B b = U ∩ Pᶜ := if_neg ab.symm
  have casesI (i) (h : i ∈ ({a,b} : Finset (Fin n))) : i = a ∨ i = b := by simpa using h
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro i _
    dsimp [B]
    split <;> exact inter_subset_left
  · intro t ht
    by_cases z : t ∈ P
    · refine ⟨a,⟨by simp,by rw [l]; exact mem_inter.mpr ⟨ht,z⟩⟩,?_⟩
      intro i h
      rcases casesI i h.1 with e|e
      · exact e
      have v := h.2
      rw [e,r] at v
      exact (mem_compl.mp (mem_inter.mp v).2 z).elim
    · refine ⟨b,⟨by simp,by rw [r]; exact mem_inter.mpr ⟨ht,mem_compl.mpr z⟩⟩,?_⟩
      intro i h
      rcases casesI i h.1 with e|e
      · have v := h.2
        rw [e,l] at v
        exact (z (mem_inter.mp v).2).elim
      exact e
  intro i hi j hj
  have d : EfcPair.balanced (f i) P := by
    rcases casesI i hi with rfl|rfl
    · exact x
    · exact y
  have u : B b ⊆ (B a)ᶜ := by
    rw [l,r]
    exact fun t h => mem_compl.mpr fun p => mem_compl.mp (mem_inter.mp h).2 (mem_inter.mp p).2
  have v : B a ⊆ (B b)ᶜ := by
    rw [l,r]
    exact fun t h => mem_compl.mpr fun p => mem_compl.mp (mem_inter.mp p).2 (mem_inter.mp h).2
  rcases casesI j hj with h|h <;> subst j
  · obtain ⟨D,small,le⟩ := d.2
    have e : w i (B a \ D) ≤ w i (B b) := by
      rw [l,r]
      simpa [f,Finset.inter_sdiff_assoc] using le
    refine ⟨D,small,?_,e.trans ((hw i).2 _ _ u)⟩
    rcases casesI i hi with g|g
    · rw [g]
      exact (hw _).2 _ _ sdiff_subset
    · subst i
      exact e
  · obtain ⟨D,small,le⟩ := d.1
    have e : w i (B b \ D) ≤ w i (B a) := by
      rw [l,r]
      simpa [f,Finset.inter_sdiff_assoc] using le
    refine ⟨D,small,?_,e.trans ((hw i).2 _ _ v)⟩
    rcases casesI i hi with g|g
    · subst i
      exact e
    · rw [g]
      exact (hw _).2 _ _ sdiff_subset

lemma build (hw : ∀ i, is_monotone_valuation (w i)) (h0 : ∀ i, w i ∅ = 0)
    (bin : Binary w) (I : Finset (Fin n)) (U : SetG m) (card : 2 ≤ I.card) :
    ∃ B, Cover I U B ∧ Valid w I B := by
  induction I using Finset.strongInductionOn generalizing U with
  | _ I ih =>
    by_cases e : I.card = 2
    · obtain ⟨a,b,d,rfl⟩ := card_eq_two.mp e
      exact two w hw U a b d
    let F := U.powerset.filter fun X => ∃ i ∈ I, w i X = 1
    by_cases h : F.Nonempty
    case neg =>
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < I.card)
      let B (i : Fin n) := if i = a then U else ∅
      have sub (i) : B i ⊆ U := by unfold B; split <;> simp
      refine ⟨B,⟨fun i _ => sub i,?_⟩,?_⟩
      · intro x hx
        refine ⟨a,⟨ha,by simp [B,hx]⟩,?_⟩
        intro i hi
        by_contra d
        simpa [B,d] using hi.2
      intro i hi j _
      have no : w i (B j) = 0 :=
        (bin i _).resolve_right fun b => h ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (sub j),i,hi,b⟩⟩
      refine ⟨∅,by simp,?_⟩
      rw [sdiff_empty,no]
      exact ⟨(hw i).1.trans ((hw i).2 _ _ (empty_subset _)),
        (hw i).1.trans ((hw i).2 _ _ (empty_subset _))⟩
    obtain ⟨X,hx,small⟩ := exists_min_image F Finset.card h
    obtain ⟨s,a,ha,win⟩ := mem_filter.mp hx
    have x := mem_powerset.mp s
    obtain ⟨g,hg⟩ : X.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro f
      rw [f,h0] at win
      norm_num at win
    have none (i) (hi : i ∈ I) : w i (X \ {g}) = 0 := by
      rw [sdiff_singleton_eq_erase]
      refine (bin i _).resolve_right fun b => (card_erase_lt_of_mem hg).not_ge ?_
      exact small _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans x),i,hi,b⟩)
    have r : 2 ≤ (I.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨D,⟨d,l⟩,good⟩ := ih _ (erase_ssubset ha) (U \ X) r
    let B (i) := if i = a then X else D i
    have ba : B a = X := if_pos rfl
    have bj (j) (e : j ≠ a) : B j = D j := if_neg e
    refine ⟨B,⟨?_,?_⟩,?_⟩
    · intro i hi
      by_cases u : i = a
      · simpa [u,ba] using x
      rw [bj i u]
      exact (d i (mem_erase.mpr ⟨u,hi⟩)).trans sdiff_subset
    · intro y hy
      by_cases t : y ∈ X
      · refine ⟨a,⟨ha,by rwa [ba]⟩,?_⟩
        rintro j ⟨hj,z⟩
        by_contra ne
        rw [bj j ne] at z
        exact (mem_sdiff.mp (d j (mem_erase.mpr ⟨ne,hj⟩) z)).2 t
      obtain ⟨j,⟨hj,wj⟩,single⟩ := l y (mem_sdiff.mpr ⟨hy,t⟩)
      refine ⟨j,⟨(mem_erase.mp hj).2,by rwa [bj _ (mem_erase.mp hj).1]⟩,?_⟩
      rintro i ⟨hi,v⟩
      by_cases ne : i = a
      · rw [ne,ba] at v
        exact (t v).elim
      rw [bj i ne] at v
      exact single i ⟨mem_erase.mpr ⟨ne,hi⟩,v⟩
    intro i hi j hj
    by_cases je : j = a
    · refine ⟨{g},by simp,?_⟩
      rw [je,ba,none i hi]
      exact ⟨(hw i).1.trans ((hw i).2 _ _ (empty_subset _)),
        (hw i).1.trans ((hw i).2 _ _ (empty_subset _))⟩
    rw [bj j je]
    have jr := mem_erase.mpr ⟨je,hj⟩
    by_cases ie : i = a
    · subst i
      have cross : X ⊆ (D j)ᶜ := fun y t => mem_compl.mpr fun b =>
        (mem_sdiff.mp (d j jr b)).2 t
      have le : w a (D j) ≤ w a X := by rw [win]; rcases bin a (D j) with b|b <;> linarith
      exact ⟨∅,by simp,by simpa [ba] using le,by simpa using le.trans ((hw a).2 _ _ cross)⟩
    rw [bj i ie]
    exact good i (mem_erase.mpr ⟨ie,hi⟩) j jr

lemma best (bin : Binary w) (B : Fin n → SetG m) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, w i (B i) ≤ w i (B (π i))) ∧
      ∃ p : Fin n → ℝ, ∀ i j, w i (B (π j)) + p (π j) ≤ w i (B (π i)) + p (π i) := by
  let W (π : Equiv.Perm (Fin n)) := ∑ i, w i (B (π i))
  let T := univ.filter fun π => ∀ σ, W σ ≤ W π
  let f (π : Equiv.Perm (Fin n)) := univ.filter fun i => π i = i
  obtain ⟨ρ,_,r⟩ := exists_max_image univ W univ_nonempty
  obtain ⟨π,hπ,hf⟩ := exists_max_image T (fun σ => (f σ).card)
    ⟨ρ,mem_filter.mpr ⟨mem_univ _,fun σ => r σ (mem_univ _)⟩⟩
  have opt := (mem_filter.mp hπ).2
  refine ⟨π,?_,?_⟩
  · intro i
    by_contra! h
    let j := π.symm i
    have e : π j = i := π.apply_symm_apply _
    have ne : i ≠ j := by
      intro a
      have q : π i = i := (congrArg π a).trans e
      rw [q] at h
      exact lt_irrefl _ h
    let σ := (Equiv.swap i j).trans π
    have si : σ i = i := by simp [σ,e]
    have sj : σ j = π i := by simp [σ]
    have same (a) (ai : a ≠ i) (aj : a ≠ j) : σ a = π a := by
      simp [σ,Equiv.swap_apply_of_ne_of_ne ai aj]
    have le : W π ≤ W σ := by
      unfold W
      have a : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
      rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i),
        ← sum_erase_add _ _ a,← sum_erase_add _ _ a]
      have eq : (∑ x ∈ (univ.erase i).erase j, w x (B (σ x))) =
          ∑ x ∈ (univ.erase i).erase j, w x (B (π x)) := by
        apply sum_congr rfl
        intro x hx
        rw [same x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
      rw [eq,si,sj,e]
      have u : w i (B (π i)) = 0 := by
        rcases bin i (B (π i)) with u|u <;> rcases bin i (B i) with l|l <;> linarith
      have b : w i (B i) = 1 := by rcases bin i (B i) with l|l <;> linarith
      rcases bin j (B i) with l|l <;> rcases bin j (B (π i)) with a|a <;> linarith
    have sub : f π ⊂ f σ := by
      refine ⟨?_,fun q => ?_⟩
      · intro x hx
        have b := (mem_filter.mp hx).2
        have xi : x ≠ i := by intro l; subst x; rw [b] at h; exact lt_irrefl _ h
        have xj : x ≠ j := by intro l; subst x; exact ne (e.symm.trans b)
        exact mem_filter.mpr ⟨mem_univ _,(same x xi xj).trans b⟩
      have p := (mem_filter.mp (q (mem_filter.mpr ⟨mem_univ i,si⟩))).2
      rw [p] at h
      exact lt_irrefl _ h
    exact (card_lt_card sub).not_ge
      (hf σ (mem_filter.mpr ⟨mem_univ _,fun τ => (opt τ).trans le⟩))
  obtain ⟨p,u⟩ := Guard.solidPrices (fun j i => w i (B j)) π opt
  exact ⟨p,fun i j => u i (π j)⟩

lemma safe (hw : ∀ i, is_monotone_valuation (w i)) {S T : SetG m} (t : T ⊆ S)
    (h : ∀ i, ∃ R : SetG m, R.card ≤ 1 ∧ w i (S \ R) ≤ w i Sᶜ) :
    ∀ i, ∃ R : SetG m, R.card ≤ 1 ∧ w i (T \ R) ≤ w i Tᶜ := by
  intro i
  obtain ⟨R,r,b⟩ := h i
  exact ⟨R,r,((hw i).2 _ _ (sdiff_subset_sdiff t (Subset.refl R))).trans
    (b.trans ((hw i).2 _ _ (compl_subset_compl.mpr t)))⟩

end BinaryShield

open Finset in
/-- For any n at least two and any number m of goods, let v and w be two normalized monotone real valuation profiles with w taking only values zero and one. Suppose that for every set S, if each agent i can remove at most one good from S to make its w-value no higher than the w-value of the complement of S, then v and w agree on S for every agent. Then a complete allocation for v exists that is simultaneously EF1 and envy-freeable by nonnegative subsidies. -/
theorem binary_complement_ef1_subsidies {n m : ℕ} (hn : 2 ≤ n)
    (v w : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hw : ∀ i, w i ∅ = 0 ∧ is_monotone_valuation (w i))
    (bin : ∀ i S, w i S = 0 ∨ w i S = 1)
    (same : ∀ S : Finset (Fin m),
      (∀ i, ∃ R : Finset (Fin m), R.card ≤ 1 ∧ w i (S \ R) ≤ w i Sᶜ) →
      ∀ j, v j S = w j S) :
    ∃ A : Fin m → Fin n, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A := by
  classical
  have h : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨B,⟨_,cover⟩,good⟩ := BinaryShield.build w (fun i => (hw i).2)
    (fun i => (hw i).1) bin univ univ h
  have get (x) : ∃ i, x ∈ B i := by
    obtain ⟨i,⟨_,t⟩,_⟩ := cover x (mem_univ _)
    exact ⟨i,t⟩
  choose P own using get
  obtain ⟨π,up,p,paid⟩ := BinaryShield.best w bin B
  let A (x) := π.symm (P x)
  have eq (i) : allocation_bundle A i = B (π i) := by
    ext x
    rw [allocation_bundle,mem_filter]
    constructor
    · intro t
      have e : P x = π i := π.symm_apply_eq.mp t.2
      rw [← e]
      exact own x
    intro hx
    have f := (cover x (mem_univ _)).unique (show P x ∈ univ ∧ x ∈ B (P x) from
      ⟨mem_univ _,own x⟩) ⟨mem_univ _,hx⟩
    exact ⟨mem_univ _,π.symm_apply_eq.mpr f⟩
  have clean (j i) : v i (B j) = w i (B j) := by
    apply same
    intro a
    obtain ⟨D,d,_,e⟩ := good a (mem_univ _) j (mem_univ _)
    exact ⟨D,d,e⟩
  refine ⟨A,?_,?_⟩
  · intro i j
    obtain ⟨D,r,t,_⟩ := good i (mem_univ _) (π j) (mem_univ _)
    rw [eq,eq,clean]
    have a : v i (B (π j) \ D) = w i (B (π j) \ D) := by
      apply same
      apply BinaryShield.safe w (fun b => (hw b).2) (show B (π j) \ D ⊆ B (π j) from sdiff_subset)
      intro b
      obtain ⟨L,l,_,e⟩ := good b (mem_univ _) (π j) (mem_univ _)
      exact ⟨L,l,e⟩
    refine ⟨B (π j) ∩ D,inter_subset_left,(card_le_card inter_subset_right).trans r,?_⟩
    have e : B (π j) \ (B (π j) ∩ D) = B (π j) \ D := by ext x; simp
    rw [e,a]
    exact t.trans (up i)
  obtain ⟨k,_,minp⟩ := exists_min_image univ p ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨fun i => p (π i) - p k,fun i => sub_nonneg.mpr (minp _ (mem_univ _)),?_⟩
  intro i j
  rw [eq,eq,clean,clean]
  linarith only [paid i j]
