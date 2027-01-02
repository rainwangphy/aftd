import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_context_iff

Topic: fair_division   Node: 0ca6577a89f8

Provenance: helper lemma. OP-7, IN-4063. Experiments 104224, 104230, 104245, 104258 and 104285. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md. Builds on efx_release_comparison and the crossed offers proof.

Let n be at least two, take strictly positive additive values on m goods, fix an omitted row e and a full table X with nonempty mutually EFX regular seats (occupied). A system of scores supports X if each regular i scores a bundle monotonically by inclusion with scores depending only on the seats other than i and e, and X is Pareto maximal for regular payments among occupied tables where some regular i scores the free pile at least as highly as her own seat. X must itself meet that comparison. There exists such a score system if and only if no scopeBest table for the regulars' own values weakly increases all regular payments from X with some strict increase. Moreover, if such scores exist, all regulars in X cover every single deletion from the free pile.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin
namespace EfxRelease
variable {n m : ℕ}

def context (e i : Fin n) (Y Z : Table n m) :=
  ∀ j, j ≠ e → j ≠ i → Y j = Z j

abbrev Scores (n m : ℕ) := Fin n → Table n m → Bag m → ℝ

def admissible (e : Fin n) (f : Scores n m) :=
  (∀ i Y, Monotone (f i Y)) ∧
  ∀ i Y Z, context e i Y Z → f i Y = f i Z
def allowed (e : Fin n) (f : Scores n m) (Y : Table n m) :=
  ∃ i, i ≠ e ∧ f i Y (Y i) ≤ f i Y (Y e)

def supports (u : Row n m) (e : Fin n) (X : Table n m) (f : Scores n m) :=
  admissible e f ∧ allowed e f X ∧
    ∀ Y, occupied u e Y → allowed e f Y → gains u e X Y → False

variable {u : Row n m} {e i : Fin n} {X Y Z : Table n m}

lemma chain_gain (g : gains u e X Y) (inc : ∀ i, i ≠ e → val u i (Y i) ≤ val u i (Z i)) :
    gains u e X Z := by
  obtain ⟨le,i,ie,lt⟩ := g
  exact ⟨fun a ae => (le a ae).trans (inc _ ae),i,ie,lt.trans_le (inc i ie)⟩

lemma offers_fail (hu : ∀ i g, 0 < u i g) {f : Scores n m} (sup : supports u e X f)
    (op : scopeBest (val u) u e Y) (g : gains u e X Y) : False := by
  obtain ⟨i,ie,le⟩ := op.2.1
  have rev : f i Y (Y e) < f i Y (Y i) :=
    lt_of_not_ge fun h => sup.2.2 Y op.1 ⟨i,ie,h⟩ g
  have clean := (efx_release_comparison (e:=e) hu
    (fun j => fun _ _ sub => EfxRelease.monotone hu j sub)).1 Y op
  have non : (Y e).Nonempty := by
    by_contra bad
    have emp := not_nonempty_iff_eq_empty.mp bad
    have strict := EfxTwin.sm (hu i) (empty_ssubset.mpr (op.1.2.1 i ie))
    rw [emp] at le
    exact not_lt_of_ge le strict
  let q := Equiv.swap e i
  let Z : Table n m := Y ∘ q
  have zi : Z i = Y e := by simp [Z,q]
  have ze : Z e = Y i := by simp [Z,q]
  have same : context e i Z Y := by
    intro a ae ai
    simp [Z,q,Equiv.swap_apply_of_ne_of_ne ae ai]
  have inc (a : Fin n) (ae : a ≠ e) : val u a (Y a) ≤ val u a (Z a) := by
    by_cases ai : a = i
    · subst a; rwa [zi]
    rw [same a ae ai]
  have oz : occupied u e Z := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro a b ab
      exact op.1.1.1 _ _ (q.injective.ne ab)
    · intro x
      obtain ⟨a,ha⟩ := op.1.1.2 x
      exact ⟨q.symm a,by simpa [Z] using ha⟩
    · intro a ae
      by_cases ai : a = i
      · subst a; rwa [zi]
      rw [same a ae ai]
      exact op.1.2.1 a ae
    intro a ae b be x hx
    refine le_trans ?_ (inc a ae)
    by_cases bi : b = i
    · subst b
      rw [zi] at hx ⊢
      exact clean a ae x hx
    rw [same b be bi] at hx ⊢
    exact op.1.2.2 a ae b be x hx
  refine sup.2.2 Z oz ⟨i,ie,?_⟩ (chain_gain g inc)
  rw [sup.1.2 i Z Y same,zi,ze]
  exact rev.le

def option (u : Row n m) (e : Fin n) (X : Table n m) (i : Fin n) (Y : Table n m) (B : Bag m) :=
  ∃ Z, occupied u e Z ∧ gains u e X Z ∧ context e i Z Y ∧ Z i ⊆ B

noncomputable def supportScore (u : Row n m) (e : Fin n) (X : Table n m) : Scores n m := by
  classical
  exact fun i Y B => if option u e X i Y B then 1 else 0

lemma option_eq (con : context e i Y Z) (B : Bag m) :
    option u e X i Y B ↔ option u e X i Z B := by
  constructor
  · rintro ⟨T,ot,gt,ct,sub⟩
    exact ⟨T,ot,gt,fun j je ji => (ct _ je ji).trans (con _ je ji),sub⟩
  rintro ⟨T,ot,gt,ct,sub⟩
  exact ⟨T,ot,gt,fun j je ji => (ct _ je ji).trans (con _ je ji).symm,sub⟩

lemma admissible_score (u : Row n m) (e : Fin n) (X : Table n m) :
    admissible e (supportScore u e X) := by
  classical
  constructor
  · intro i Y A B sub
    by_cases ok : option u e X i Y A
    · obtain ⟨Z,oz,gz,cz,za⟩ := ok
      have yes : option u e X i Y B := ⟨Z,oz,gz,cz,za.trans sub⟩
      simp [supportScore,yes]
      split <;> norm_num
    simp [supportScore,ok]
    split <;> norm_num
  intro i Y Z con
  funext B
  simp only [supportScore,option_eq (u:=u) (X:=X) con B]

lemma supported (hn : 2 ≤ n) (hu : ∀ i g, 0 < u i g)
    (none : ∀ Y, occupied u e Y → scopeTest (val u) e Y → gains u e X Y → False) :
    supports u e X (supportScore u e X) := by
  classical
  refine ⟨admissible_score u e X,?_,?_⟩
  · have ex : ∃ i : Fin n, i ≠ e := by
      by_contra! bad
      have h0 := bad ⟨0,by omega⟩
      have h1 := bad ⟨1,by omega⟩
      exact Nat.zero_ne_one (congrArg Fin.val (h0.trans h1.symm))
    obtain ⟨i,ie⟩ := ex
    have no : ¬ option u e X i X (X i) := by
      rintro ⟨Z,_,⟨_,j,je,lt⟩,cz,sub⟩
      by_cases ji : j = i
      · subst j
        exact not_lt_of_ge (EfxRelease.monotone hu i sub) lt
      rw [cz j je ji] at lt
      exact lt_irrefl _ lt
    refine ⟨i,ie,?_⟩
    simp [supportScore,no]
    split <;> norm_num
  rintro Y oy ⟨i,ie,ok⟩ gy
  have yes : option u e X i Y (Y i) := ⟨Y,oy,gy,fun _ _ _ => rfl,Subset.refl _⟩
  have free : option u e X i Y (Y e) := by
    by_contra no
    norm_num [supportScore,yes,no] at ok
  obtain ⟨Z,oz,gz,cz,sub⟩ := free
  have reverse : Y i ⊆ Z e := by
    intro g hg
    obtain ⟨j,hj⟩ := oz.1.2 g
    by_cases je : j = e
    · rwa [← je]
    by_cases ji : j = i
    · subst j
      exact (disjoint_left.mp (oy.1.1 i e ie) hg (sub hj)).elim
    rw [cz j je ji] at hj
    exact (disjoint_left.mp (oy.1.1 j i ji) hj hg).elim
  rcases le_total (val u i (Z i)) (val u i (Y i)) with le|le
  · exact none Z oz ⟨i,ie,le.trans (EfxRelease.monotone hu i reverse)⟩ gz
  exact none Y oy ⟨i,ie,le.trans (EfxRelease.monotone hu i sub)⟩ gy
end EfxRelease

open EfxRelease

theorem efx_release_context_iff {n m : ℕ} (hn : 2 ≤ n)
    {u : EfxRelease.Row n m} (hu : ∀ i g, 0 < u i g)
    {e : Fin n} {X : EfxRelease.Table n m} (oc : occupied u e X) :
    ((∃ f, supports u e X f) ↔
      (∀ Y, scopeBest (EfxRelease.val u) u e Y → gains u e X Y → False)) ∧
    ((∃ f, supports u e X f) → clear u e X (X e)) := by
  have mf (i : Fin n) : Monotone (EfxRelease.val u i) :=
    fun _ _ sub => EfxRelease.monotone hu i sub
  have forward : (∃ f, supports u e X f) →
      ∀ Y, scopeBest (EfxRelease.val u) u e Y → gains u e X Y → False := by
    rintro ⟨f,sup⟩ Y op g
    exact offers_fail hu sup op g
  refine ⟨⟨forward,?_⟩,?_⟩
  · intro no
    refine ⟨_,supported hn hu ?_⟩
    intro Y oy sy g
    obtain ⟨Z,op,inc⟩ := above oy sy
    exact no Z op (chain_gain g inc)
  intro has
  by_contra bad
  obtain ⟨Y,op,_,g⟩ := (efx_release_comparison hu mf).2 X oc bad
  exact forward has Y op g
