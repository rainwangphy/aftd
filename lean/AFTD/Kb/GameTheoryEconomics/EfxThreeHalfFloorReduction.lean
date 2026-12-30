import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_three_half_floor_reduction

Topic: fair_division   Node: 5695445d0455

Provenance: original. Related work: OP-7, IN-3602. Original reduction to arXiv:2612.45371 Theorem 9(i). The preprint criterion itself is external. This proof establishes a disjunction independently of that result.

For three agents with nonnegative additive valuations and nonnegative floors, suppose a disjoint partial envy-free allocation X gives each agent at least twice her floor. Either a complete EFX assignment meets the floors, or a disjoint partial EFX allocation Y meets the floors and admits the following witness. There are distinct agents i and j such that i values Y(j) at least at her floor and at most at her value for Y(i). Moreover, i values Y(j) at least as much as any single-good deletion from the remaining agent's bundle. EFX tests include deleting a zero-valued good.
-/

set_option maxHeartbeats 1200000
namespace EfxThird
open Finset
variable {m : ℕ}
abbrev A := Fin 3
abbrev G (m : ℕ) := Fin m
abbrev Tab (m : ℕ) := A → Finset (G m)
variable (u : A → G m → ℝ) (f : A → ℝ) (X : Tab m)
abbrev v (i : A) := additive_valuation (u i)
def free (g : G m) : Prop := ∀ i, g ∉ X i
def high : Prop := is_partial_allocation X ∧ (∀ i, 2 * f i ≤ v u i (X i)) ∧
    ∀ i j, i ≠ j → v u i (X j) ≤ v u i (X i)
def low : Prop := ∀ i j, i ≠ j → v u i (X j) < f i
def ok : Prop := is_partial_allocation X ∧ (∀ i, f i ≤ v u i (X i)) ∧
    ∀ i j, i ≠ j → ∀ g ∈ X j, v u i ((X j).erase g) ≤ v u i (X i)
def goal : Prop := ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ v u i (bundle_of σ i)
lemma mono (hu : ∀ i g, 0 ≤ u i g) (i) {S T : Finset (G m)} (sub : S ⊆ T) :
    v u i S ≤ v u i T := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hu i j)
lemma finish (h : ok u f X) (all : ∀ g, ∃ i, g ∈ X i) : goal u f := by
  choose σ hs using all
  have eq (i) : bundle_of σ i = X i := by
    ext g
    constructor
    · intro hg
      have hh := (mem_filter.mp hg).2
      exact hh ▸ hs g
    intro hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact disjoint_left.mp (h.1 _ _ hn) (hs g) hg
  refine ⟨σ,?_,fun i => by rw [eq]; exact h.2.1 i⟩
  intro i j ne g hg
  rw [eq] at hg
  rw [eq,eq]
  exact h.2.2 i j ne g hg

def has : Prop :=
  ∃ Y : Tab m, ok u f Y ∧ ∃ i j, i ≠ j ∧ f i ≤ v u i (Y j) ∧
    v u i (Y j) ≤ v u i (Y i) ∧
    ∀ k, k ≠ i → k ≠ j → ∀ g ∈ Y k, v u i ((Y k).erase g) ≤ v u i (Y j)

lemma three (i j : A) (ij : i ≠ j) : ∃ k : A, i ≠ k ∧ j ≠ k :=
  (by decide : ∀ i j : A, i ≠ j → ∃ k : A, i ≠ k ∧ j ≠ k) i j ij
lemma all3 {i j k : A} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (r : A) :
    r = i ∨ r = j ∨ r = k :=
  (by decide : ∀ i j k : A, i ≠ j → i ≠ k → j ≠ k → ∀ r, r = i ∨ r = j ∨ r = k) i j k ij ik jk r
lemma row (hf : ∀ i, 0 ≤ f i) (hx : high u f X) (i) : f i ≤ v u i (X i) := by
  linarith [hf i,hx.2.1 i]
lemma small (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i) (none : ¬ has u f)
    (hx : high u f X) : low u f X := by
  intro i j ij
  by_contra! bad
  have good : ok u f X :=
    ⟨hx.1,row u f X hf hx,fun a b ne g _ =>
      (mono u hu a (erase_subset _ _)).trans (hx.2.2 a b ne)⟩
  let S := univ.erase i
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun r => v u i (X r))
    ⟨j,mem_erase.mpr ⟨ij.symm,mem_univ _⟩⟩
  have ne := (mem_erase.mp hk).1.symm
  apply none
  exact ⟨X,good,i,k,ne,bad.trans (hmax j (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)),
    hx.2.2 i k ne,fun r ri _ g _ => (mono u hu i (erase_subset _ _)).trans
      (hmax r (mem_erase.mpr ⟨ri,mem_univ _⟩))⟩

-- Two new seats for i and j, leaving k on her old bundle.
lemma make (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X)
    {i j k : A} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (S T : Finset (G m)) (ds : Disjoint S T)
    (di : Disjoint S (X k)) (dj : Disjoint T (X k))
    (fi : f i ≤ v u i T) (wi : v u i T ≤ v u i S) (fj : f j ≤ v u j T)
    (sj : ∀ g ∈ S, v u j (S.erase g) ≤ v u j T)
    (sk : ∀ g ∈ S, v u k (S.erase g) ≤ v u k (X k))
    (tk : ∀ g ∈ T, v u k (T.erase g) ≤ v u k (X k)) :
    has u f := by
  let Y : Tab m := fun r => if r = i then S else if r = j then T else X k
  have yi : Y i = S := by simp [Y]
  have yj : Y j = T := by simp [Y,ij.symm]
  have yk : Y k = X k := by simp [Y,ik.symm,jk.symm]
  have dis : is_partial_allocation Y := by
    intro a b ne
    rcases all3 ij ik jk a with rfl|rfl|rfl <;> rcases all3 ij ik jk b with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | simp only [yi,yj,yk]; first | assumption | exact ds.symm | exact di.symm | exact dj.symm
  have floors (a) : f a ≤ v u a (Y a) := by
    rcases all3 ij ik jk a with rfl|rfl|rfl
    · rw [yi]; exact fi.trans wi
    · rw [yj]; exact fj
    · rw [yk]; exact row u f X hf hx _
  refine ⟨Y,⟨dis,floors,?_⟩,i,j,ij,by rw [yj];exact fi,by rw [yi,yj];exact wi,?_⟩
  · intro a b ne g hg
    rcases all3 ij ik jk b with rfl|rfl|rfl
    · rw [yi] at hg ⊢
      rcases (all3 ij ik jk a).resolve_left ne with rfl|rfl
      · rw [yj]; exact sj g hg
      · rw [yk]; exact sk g hg
    · rw [yj] at hg ⊢
      rcases all3 ij ik jk a with rfl|rfl|rfl
      · rw [yi]; exact (mono u hu _ (erase_subset _ _)).trans wi
      · exact (ne rfl).elim
      · rw [yk]; exact tk g hg
    · rw [yk]
      exact (mono u hu _ (erase_subset _ _)).trans ((hl a _ ne).le.trans (floors a))
  · intro r ri rj g _
    have h := ((all3 ij ik jk r).resolve_left ri).resolve_left rj
    rw [h,yk,yj]
    exact (mono u hu _ (erase_subset _ _)).trans ((hl i _ ik).le.trans fi)
lemma single (i) (g : G m) : v u i {g} = u i g := by simp [v,additive_valuation]
lemma safe (i) (g : G m) {t : Finset (G m)} (ht : 0 ≤ v u i t) :
    ∀ x ∈ ({g} : Finset (G m)), v u i (({g} : Finset _).erase x) ≤ v u i t := by
  intro x h
  rw [mem_singleton] at h
  subst x
  simpa [additive_valuation,v] using ht

lemma large (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X) (none : ¬has u f)
    {i j : A} (ij : i ≠ j) {g : G m} (hg : free X g)
    (gi : f i < u i g) (gj : f j < u j g) : v u i (X i) < u i g := by
  by_contra! bad
  obtain ⟨k,ik,jk⟩ := three _ _ ij
  have lowk := (hf k).trans (row u f X hf hx k)
  apply none
  refine make u f X hu hf hx hl ij ik jk (X i) {g} (by simp [hg i])
    (hx.1 _ _ ik) (by simp [hg k]) (by rw [single];exact gi.le)
      (by rw [single];exact bad) (by rw [single];exact gj.le) ?_ ?_ (safe u _ _ lowk)
  · intro x _
    rw [single]
    exact (mono u hu j (erase_subset _ _)).trans ((hl j i ij.symm).le.trans gj.le)
  intro x _
  exact (mono u hu k (erase_subset _ _)).trans (hx.2.2 _ _ ik.symm)

lemma twice (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X)
    {i j : A} (ij : i ≠ j) {g h : G m} (hg : free X g) (hh : free X h) (gh : g ≠ h)
    (ge : u i h ≤ u i g) (hi : f i < u i h) (hj : f j < u j h) : has u f := by
  obtain ⟨k,ik,jk⟩ := three _ _ ij
  have lowk := (hf k).trans (row u f X hf hx k)
  refine make u f X hu hf hx hl ij ik jk {g} {h} (by simp [gh])
    (by simp [hg k]) (by simp [hh k]) (by rw [single];exact hi.le)
    (by rw [single,single];exact ge) (by rw [single];exact hj.le)
    (safe u j g (by rw [single];exact hu _ _)) (safe u _ _ lowk) (safe u _ _ lowk)

lemma lone (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X) (none : ¬has u f)
    {g h : G m} (hg : free X g) (hh : free X h)
    (pg : ∃ i j, i ≠ j ∧ f i < u i g ∧ f j < u j g)
    (ph : ∃ i j, i ≠ j ∧ f i < u i h ∧ f j < u j h) : g = h := by
  by_contra ne
  obtain ⟨i,j,ij,gi,gj⟩ := pg
  obtain ⟨r,s,rs,hr,hs⟩ := ph
  have conflict (a b c : A) (ab : a ≠ b) (ac : a ≠ c)
      (ga : f a < u a g) (gb : f b < u b g) (ha : f a < u a h) (hc : f c < u c h) :
      False := by
    apply none
    rcases le_total (u a h) (u a g) with le|le
    · exact twice u f X hu hf hx hl ac hg hh ne le ha hc
    exact twice u f X hu hf hx hl ab hh hg (Ne.symm ne) le ga gb
  have meet : ∀ a b c d : A, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide
  rcases meet i j r s ij rs with e|e|e|e
  · subst r;exact conflict i j s ij rs gi gj hr hs
  · subst s;exact conflict i j r ij rs.symm gi gj hs hr
  · subst r;exact conflict j i s ij.symm rs gj gi hr hs
  · subst s;exact conflict j i r ij.symm rs.symm gj gi hs hr
lemma deny (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X) (none : ¬has u f)
    {i j : A} (ij : i ≠ j) {g : G m} (hg : free X g)
    {T} (sub : T ⊆ X i ∪ X j) (fi : f i ≤ v u i T) (fj : f j ≤ v u j T) :
    u i g < v u i T := by
  by_contra! lowT
  obtain ⟨k,ik,jk⟩ := three _ _ ij
  have d : Disjoint (X i ∪ X j) (X k) := disjoint_union_left.mpr ⟨hx.1 _ _ ik,hx.1 _ _ jk⟩
  have h : g ∉ T := fun h => (show g ∉ X i ∪ X j from by simp [hg i,hg j]) (sub h)
  apply none
  refine make u f X hu hf hx hl ij ik jk {g} T (by simp [h])
    (by simp [hg k]) (d.mono_left sub) fi (by rw [single]; exact lowT) fj
    (safe u _ _ ((hf j).trans fj)) (safe u _ _ ((hf k).trans (row u f X hf hx k))) ?_
  intro b _
  refine le_trans (mono u hu k ((erase_subset _ _).trans sub)) ?_
  rw [show v u k (X i ∪ X j) = v u k (X i) + v u k (X j) from sum_union (hx.1 i j ij)]
  linarith [hl k i ik.symm,hl k j jk.symm,hx.2.1 k]

lemma atom (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X) (none : ¬has u f)
    {i j : A} (ij : i ≠ j) {g : G m} (hg : free X g)
    (gi : v u i (X i) < u i g) : ∃ a ∈ X i, f i ≤ u i a := by
  classical
  let C := (X i).powerset.filter (fun Z => f i ≤ v u i Z + v u i (X j))
  have pos : 0 ≤ v u i (X j) := sum_nonneg (fun b _ => hu _ b)
  have own := row u f X hf hx i
  have nn : C.Nonempty := ⟨X i,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by linarith⟩⟩
  obtain ⟨Z,hZ,opt⟩ := C.exists_min_image Finset.card nn
  obtain ⟨sub,h⟩ := mem_filter.mp hZ
  have inc := mem_powerset.mp sub
  have nz : Z.Nonempty := by
    by_contra! no
    rw [no,show v u i ∅ = 0 from sum_empty,zero_add] at h
    exact not_lt_of_ge h (hl i j ij)
  obtain ⟨a,ha⟩ := nz
  refine ⟨a,inc ha,?_⟩
  have w : v u i (Z.erase a) + v u i (X j) < f i := by
    by_contra! n
    exact (not_le_of_gt (card_erase_lt_of_mem ha))
      (opt (Z.erase a) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),n⟩))
  have dj := (hx.1 _ _ ij).mono_left inc
  have z : v u i (Z ∪ X j) = v u i Z + v u i (X j) := sum_union dj
  have p := deny u f X hu hf hx hl none ij hg (T:=Z ∪ X j)
    (union_subset_union inc (Subset.refl _)) (by rw [z];exact h)
    ((row u f X hf hx j).trans (mono u hu _ subset_union_right))
  have e : v u i (Z.erase a) = v u i Z - u i a := additive_valuation_erase_of_mem _ _ _ ha
  linarith [hx.2.1 i]

lemma cross (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X) (none : ¬has u f)
    {i j : A} (ij : i ≠ j) {g : G m} (hg : free X g)
    (gi : v u i (X i) < u i g) {a b : G m} (ha : a ∈ X i) (hb : b ∈ X j)
    (ai : f i ≤ u i a) (bj : f j ≤ u j b) : v u i ((X i).erase a) < u i b := by
  have ab : a ≠ b := by rintro rfl;exact disjoint_left.mp (hx.1 i j ij) ha hb
  have eq (r) : v u r {a,b} = u r a + u r b := by simp [v,additive_valuation,ab]
  have p := deny u f X hu hf hx hl none ij hg (T:={a,b})
    (by simp [insert_subset_iff,ha,hb]) (by rw [eq];linarith [hu i b]) (by rw [eq];linarith [hu j a])
  have e : v u i ((X i).erase a) = v u i (X i) - u i a := additive_valuation_erase_of_mem _ _ _ ha
  linarith [eq i]
lemma maximum (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i) (hx : high u f X)
    (hl : ∀ Y, high u f Y → low u f Y) (hno : ¬goal u f) :
    ∃ Y, high u f Y ∧ (∃ g, free Y g) ∧
      ∀ g, free Y g → ∃ i j, i ≠ j ∧ f i < u i g ∧ f j < u j g := by
  classical
  let S : Finset (Tab m) := univ.filter (high u f)
  have hs : S.Nonempty := ⟨X, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨Y, hY, maxY⟩ := Finset.exists_max_image S (fun Z => ∑ i, (Z i).card) hs
  have hy : high u f Y := (mem_filter.mp hY).2
  refine ⟨Y, hy, ?_, ?_⟩
  · by_contra none
    have full : ∀ g, ∃ i, g ∈ Y i := by
      intro g
      by_contra! h
      exact none ⟨g, h⟩
    have good : ok u f Y := by
      refine ⟨hy.1, ?_, ?_⟩
      · intro i
        linarith only [hf i, hy.2.1 i]
      · intro i j ne a _
        exact (mono u hu i (erase_subset a (Y j))).trans (hy.2.2 i j ne)
    exact hno (finish u f Y good full)
  · intro g hg
    by_contra noPair
    have single : ∃ k : A, ∀ i, i ≠ k → u i g ≤ f i := by
      by_cases anyLarge : ∃ i, f i < u i g
      · obtain ⟨k, hk⟩ := anyLarge
        exact ⟨k, fun i ne => le_of_not_gt fun hi => noPair ⟨i, k, ne, hi, hk⟩⟩
      · exact ⟨0, fun i _ => le_of_not_gt fun hi => anyLarge ⟨i, hi⟩⟩
    obtain ⟨k, small⟩ := single
    let Z : Tab m := fun i => if i = k then insert g (Y i) else Y i
    have memZ (i : A) (a : G m) : a ∈ Z i ↔ a ∈ Y i ∨ i = k ∧ a = g := by
      by_cases h : i = k <;> simp [Z, h, or_comm]
    have sub (i : A) : Y i ⊆ Z i := fun a ha => (memZ i a).mpr (Or.inl ha)
    have disj : is_partial_allocation Z := by
      intro i j ne
      apply Finset.disjoint_left.mpr
      intro a hi hj
      rcases (memZ i a).mp hi with ha | ⟨ik, ag⟩
      · rcases (memZ j a).mp hj with hb | ⟨_, ag⟩
        · exact Finset.disjoint_left.mp (hy.1 i j ne) ha hb
        · exact hg i (ag ▸ ha)
      · rcases (memZ j a).mp hj with hb | ⟨jk, _⟩
        · exact hg j (ag ▸ hb)
        · exact ne (ik.trans jk.symm)
    have hz : high u f Z := by
      refine ⟨disj, fun i => (hy.2.1 i).trans (mono u hu i (sub i)), ?_⟩
      intro i j ne
      refine le_trans ?_ (mono u hu i (sub i))
      by_cases hj : j = k
      · subst j
        have add : v u i (Z k) = u i g + v u i (Y k) := by
          simp only [Z, if_pos rfl, v, additive_valuation]
          exact Finset.sum_insert (hg k)
        rw [add]
        linarith only [hl Y hy i k ne, small i ne, hy.2.1 i]
      · simpa only [Z, if_neg hj] using hy.2.2 i j ne
    have inc : (∑ i, (Y i).card) < ∑ i, (Z i).card := by
      refine sum_lt_sum (fun i _ => card_le_card (sub i)) ⟨k, mem_univ _, ?_⟩
      simp [Z, card_insert_of_notMem (hg k)]
    exact (not_lt_of_ge (maxY Z (mem_filter.mpr ⟨mem_univ _, hz⟩))) inc

lemma big (hu : ∀ i g, 0 ≤ u i g) (hf : ∀ i, 0 ≤ f i)
    (hx : high u f X) (hl : low u f X)
    (i j k : A) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (g : G m) (hg : free X g) (unique : ∀ x, free X x → x = g)
    (gi : v u i (X i) < u i g) (gj : v u j (X j) < u j g)
    (a b : G m) (ha : a ∈ X i) (hb : b ∈ X j)
    (ai : f i ≤ u i a) (bj : f j ≤ u j b)
    (ib : v u i ((X i).erase a) < u i b)
    (ja : v u j ((X j).erase b) < u j a) : goal u f := by
  obtain ⟨part,twice,ef⟩ := hx
  have cases3 : ∀ r : A, r = i ∨ r = j ∨ r = k :=
    (by decide : ∀ p q s : Fin 3, p ≠ q → p ≠ s → q ≠ s →
      ∀ r : Fin 3, r = p ∨ r = q ∨ r = s) i j k ij ik jk
  -- Give g to i, both distinguished goods to j, and all remaining goods to k.
  let U := (X i).erase a
  let V := (X j).erase b
  let W := X k ∪ (U ∪ V)
  let Y : Tab m := fun r => if r = i then {g} else if r = j then {a,b} else W
  have yi : Y i = {g} := by simp [Y]
  have yj : Y j = {a,b} := by simp [Y,ij.symm]
  have yk : Y k = W := by simp [Y,ik.symm,jk.symm]
  have apart {r s : A} {x : G m} (rs : r ≠ s) (h : x ∈ X r) : x ∉ X s :=
    disjoint_left.mp (part r s rs) h
  have ab : a ≠ b := by
    intro h
    exact apart ij ha (h.symm ▸ hb)
  have atom (r : A) {x : G m} (h : x ∈ X r) : u r x ≤ v u r (X r) := by
    have sub : ({x} : Finset (G m)) ⊆ X r := singleton_subset_iff.mpr h
    simpa [v,additive_valuation] using mono u hu r sub
  have ga : g ≠ a := by
    intro h
    exact (not_le_of_gt gi) (h.symm ▸ atom i ha)
  have gb : g ≠ b := by
    intro h
    exact (not_le_of_gt gj) (h.symm ▸ atom j hb)
  have na : a ∉ W := by simp [W,U,V,apart ik ha,apart ij ha]
  have nb : b ∉ W := by simp [W,U,V,apart jk hb,apart ij.symm hb]
  have ng : g ∉ W := by simp [W,U,V,hg i,hg j,hg k]
  have dij : Disjoint (Y i) (Y j) := by
    rw [yi,yj]
    apply disjoint_left.mpr
    intro x hx
    rw [mem_singleton.mp hx]
    simp [ga,gb]
  have dik : Disjoint (Y i) (Y k) := by
    rw [yi,yk]
    exact disjoint_left.mpr fun x hx => (mem_singleton.mp hx).symm ▸ ng
  have djk : Disjoint (Y j) (Y k) := by
    rw [yj,yk]
    apply disjoint_left.mpr
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ na
    · exact (mem_singleton.mp h).symm ▸ nb
  have partY : is_partial_allocation Y := by
    intro r s rs
    rcases cases3 r with hr | hr | hr <;> rcases cases3 s with hs | hs | hs <;>
      rw [hr,hs] at rs ⊢
    · exact (rs rfl).elim
    · exact dij
    · exact dik
    · exact dij.symm
    · exact (rs rfl).elim
    · exact djk
    · exact dik.symm
    · exact djk.symm
    · exact (rs rfl).elim
  have allY (x : G m) : ∃ r, x ∈ Y r := by
    by_cases xg : x = g
    · exact ⟨i,by simp [yi,xg]⟩
    by_cases xa : x = a
    · exact ⟨j,by simp [yj,xa]⟩
    by_cases xb : x = b
    · exact ⟨j,by simp [yj,xb]⟩
    have old : ∃ r, x ∈ X r := by
      by_contra hn
      exact xg (unique x (fun r h => hn ⟨r,h⟩))
    obtain ⟨r,hr⟩ := old
    refine ⟨k,?_⟩
    rw [yk]
    rcases cases3 r with h | h | h <;> rw [h] at hr
    · simp [W,U,xa,hr]
    · simp [W,V,xb,hr]
    · simp [W,hr]
  have valU (r : A) : v u r U = v u r (X i) - u r a :=
    additive_valuation_erase_of_mem (u r) (X i) a ha
  have valV (r : A) : v u r V = v u r (X j) - u r b :=
    additive_valuation_erase_of_mem (u r) (X j) b hb
  have valW (r : A) : v u r W = v u r (X k) + (v u r U + v u r V) := by
    have dUV : Disjoint U V := by
      apply disjoint_left.mpr
      intro x hU hV
      exact apart ij (mem_erase.mp hU).2 (mem_erase.mp hV).2
    have dW : Disjoint (X k) (U ∪ V) := by
      apply disjoint_left.mpr
      intro x hK h
      rcases mem_union.mp h with hU | hV
      · exact apart ik (mem_erase.mp hU).2 hK
      · exact apart jk (mem_erase.mp hV).2 hK
    simp only [v,additive_valuation,W,sum_union dW,sum_union dUV]
  change v u i U < u i b at ib
  change v u j V < u j a at ja
  -- Each of i and j values both remainders together below a rival's old bundle.
  have wi : v u i W ≤ v u i (X i) := by
    rw [valW]
    linarith only [ib,valV i,hl i j ij,hl i k ik,twice i]
  have wj : v u j W ≤ v u j (X j) := by
    rw [valW]
    linarith only [ja,valU j,hl j i ij.symm,hl j k jk,twice j]
  have gain (r : A) : v u r (X r) ≤ v u r (Y r) := by
    rcases cases3 r with h | h | h
    · rw [h,yi]
      simpa [v,additive_valuation] using gi.le
    · rw [h,yj]
      have pair : v u j {a,b} = u j a + u j b := by
        simp [v,additive_valuation,ab]
      rw [pair]
      linarith only [ja,valV j]
    · rw [h,yk]
      exact mono u hu k (show X k ⊆ X k ∪ (U ∪ V) from
        fun _ hx => mem_union.mpr (Or.inl hx))
  have floors (r : A) : f r ≤ v u r (Y r) := by
    apply le_trans _ (gain r)
    rcases cases3 r with h | h | h <;> rw [h]
    · exact ai.trans (atom i ha)
    · exact bj.trans (atom j hb)
    · linarith only [hf k,twice k]
  have old_bound (r s : A) : v u r (X s) ≤ v u r (X r) := by
    by_cases h : r = s
    · subst s
      exact le_rfl
    exact ef r s h
  refine finish u f Y ⟨partY,floors,?_⟩ allY
  intro r s rs x hx
  refine le_trans ?_ (gain r)
  rcases cases3 s with h | h | h
  · rw [h,yi] at hx ⊢
    rw [mem_singleton.mp hx]
    exact mono u hu r (by simp)
  · rw [h,yj] at hx ⊢
    rcases mem_insert.mp hx with hxa | hxb
    · refine le_trans ?_ (old_bound r j)
      apply mono u hu r
      intro t ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      have hta : t ≠ a := fun e => hne (e.trans hxa.symm)
      exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left hta)).symm ▸ hb
    · refine le_trans ?_ (old_bound r i)
      apply mono u hu r
      intro t ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      have htb : t ∉ ({b} : Finset (G m)) :=
        fun h' => hne ((mem_singleton.mp h').trans (mem_singleton.mp hxb).symm)
      exact ((mem_insert.mp hm).resolve_right htb).symm ▸ ha
  · rw [h,yk]
    apply le_trans (mono u hu r (erase_subset x W))
    rcases cases3 r with hr | hr | hr
    · rw [hr]
      exact wi
    · rw [hr]
      exact wj
    · exact (rs (hr.trans h.symm)).elim
end EfxThird
open EfxThird

theorem efx_three_half_floor_reduction {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (f : Fin 3 → ℝ) (hf : ∀ i, 0 ≤ f i)
    (X : Fin 3 → Finset (Fin m)) (hd : is_partial_allocation X)
    (h2 : ∀ i, 2 * f i ≤ additive_valuation (u i) (X i))
    (he : ∀ i j, i ≠ j → additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i)) :
    (∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ additive_valuation (u i) (bundle_of σ i)) ∨
    ∃ Y : Fin 3 → Finset (Fin m), (is_partial_allocation Y ∧
      (∀ i, f i ≤ additive_valuation (u i) (Y i)) ∧
      ∀ i j, i ≠ j → ∀ g ∈ Y j,
        additive_valuation (u i) ((Y j).erase g) ≤ additive_valuation (u i) (Y i)) ∧
      ∃ i j, i ≠ j ∧ f i ≤ additive_valuation (u i) (Y j) ∧
        additive_valuation (u i) (Y j) ≤ additive_valuation (u i) (Y i) ∧
        ∀ k, k ≠ i → k ≠ j → ∀ g ∈ Y k,
          additive_valuation (u i) ((Y k).erase g) ≤ additive_valuation (u i) (Y j) := by
  change goal u f ∨ has u f
  by_cases h : has u f
  · exact Or.inr h
  left
  by_contra no
  obtain ⟨Y,hy,⟨g,hg⟩,pair⟩ := EfxThird.maximum u f X hu hf ⟨hd,h2,he⟩
    (fun Z => small u f Z hu hf h) no
  have hl := small u f Y hu hf h hy
  have uni (x) (hx : free Y x) := lone u f Y hu hf hy hl h hx hg (pair x hx) (pair _ hg)
  obtain ⟨i,j,ij,fi,fj⟩ := pair g hg
  obtain ⟨k,ik,jk⟩ := three _ _ ij
  have gi := large u f Y hu hf hy hl h ij hg fi fj
  have gj := large u f Y hu hf hy hl h ij.symm hg fj fi
  obtain ⟨a,ha,ai⟩ := atom u f Y hu hf hy hl h ij hg gi
  obtain ⟨b,hb,bj⟩ := atom u f Y hu hf hy hl h ij.symm hg gj
  exact no (big u f Y hu hf hy hl i j k ij ik jk g hg uni gi gj a b ha hb ai bj
    (cross u f Y hu hf hy hl h ij hg gi ha hb ai bj)
    (cross u f Y hu hf hy hl h ij.symm hg gj hb ha bj ai))
