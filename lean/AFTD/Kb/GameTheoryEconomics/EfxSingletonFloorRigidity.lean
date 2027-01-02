import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEfficientBlockedSharp
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound

/-!
# efx_singleton_floor_rigidity

Topic: fair_division   Node: 40c34b7cb846

Provenance: helper lemma. IN-4034, OP-7. Steps 70, 72, 84 and efx_efficient_blocked_sharp. Compare arXiv:2612.45371 Section 4 on partial payments and arXiv:2503.01368 Section 5 on fixed extensions. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103086.

For every t at least three, there is a positive market of 2t+1 agents and 4t+(t−1)+1 goods. There is a partial allocation Y where agent zero has good zero, the others have pairs and the remaining t−1 goods P are worth at most the own payment to every agent. The disjoint partial allocations with EFX and every payment at least every singleton in its own row are exactly Y with at most one good from P added to agent zero.
-/

set_option maxHeartbeats 1400000
namespace EfxFloorLimit
open Finset EfxTwin
variable {m n : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {U : Bag m}

def up (S : Bag m) : Bag (m+1) := S.image Fin.succ
def down (T : Bag (m+1)) : Bag m := univ.filter fun a => a.succ ∈ T

@[simp] lemma zero_up (S : Bag m) : (0 : Fin (m+1)) ∉ up S := by
  simp [up]

@[simp] lemma in_up (S : Bag m) (g : Fin m) : g.succ ∈ up S ↔ g ∈ S := by
  simp [up]

@[simp] lemma in_down (T : Bag (m+1)) (g : Fin m) : g ∈ down T ↔ g.succ ∈ T := by
  simp [down]

lemma up_size (S : Bag m) : (up S).card = S.card := card_image_of_injective _ (Fin.succ_injective _)

lemma back (T : Bag (m+1)) (h : 0 ∉ T) : up (down T) = T := by
  ext x
  cases x using Fin.cases
  · simp [h]
  simp

lemma up_dis {S T : Bag m} (h : Disjoint S T) : Disjoint (up S) (up T) := by
  apply disjoint_left.mpr
  intro x hx ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp h ha ((in_up _ _).mp ht)

noncomputable def val (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) :
    Fin (n+1) → Fin (m+1) → ℝ :=
  Fin.cases (fun x => if x = 0 then (m : ℝ) + 1 else 1)
    (fun i => Fin.cases (EfxTwin.V (u i) (X i)) (u i))

@[simp] lemma val00 : val u X 0 0 = (m : ℝ) + 1 := by simp [val]

@[simp] lemma val0 (x : Fin m) : val u X 0 x.succ = 1 := by simp [val]

@[simp] lemma valS0 (i : Fin n) : val u X i.succ 0 = EfxTwin.V (u i) (X i) := by
  simp [val]

@[simp] lemma valS (i : Fin n) (g : Fin m) : val u X i.succ g.succ = u i g := by
  simp [val]

lemma pos (hn : ∀ i, 0 < EfxTwin.V (u i) (X i)) (hu : ∀ i g, 0 < u i g)
    (i : Fin (n+1)) (x : Fin (m+1)) : 0 < val u X i x := by
  cases i using Fin.cases <;> cases x using Fin.cases <;> simp [hn,hu] <;> positivity

@[simp] lemma sumUp (i : Fin n) (S : Bag m) :
    EfxTwin.V (val u X i.succ) (up S) = EfxTwin.V (u i) S := by
  unfold EfxTwin.V additive_valuation up
  rw [sum_image (Fin.succ_injective _).injOn]
  simp

@[simp] lemma sumZero (S : Bag m) : EfxTwin.V (val u X 0) (up S) = S.card := by
  unfold EfxTwin.V additive_valuation up
  rw [sum_image (Fin.succ_injective _).injOn]
  simp

def seat (X : Fin n → Bag m) : Fin (n+1) → Bag (m+1) :=
  Fin.cases {0} (fun i => up (X i))

@[simp] lemma seatZero : seat X 0 = {0} := by simp [seat]
@[simp] lemma seatS (i : Fin n) : seat X i.succ = up (X i) := by simp [seat]

lemma disjoint (dis : is_partial_allocation X) : is_partial_allocation (seat X) := by
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · simp
  · simp
  case succ.succ i j =>
    rw [seatS,seatS]
    exact up_dis (dis _ _ (fun e => ne (congrArg Fin.succ e)))

lemma apart (free : ∀ i, Disjoint U (X i)) (i) : Disjoint (up U) (seat X i) := by
  cases i using Fin.cases
  · simp
  case succ j =>
    rw [seatS]
    exact up_dis (free j)

lemma cover (all : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i) (x : Fin (m+1)) :
    x ∈ up U ∨ ∃ i, x ∈ seat X i := by
  cases x using Fin.cases
  · exact .inr ⟨0,by simp⟩
  case succ g =>
    rcases all g with h|⟨i,hi⟩
    · exact .inl (by simpa using h)
    exact .inr ⟨i.succ,by simpa using hi⟩

lemma basePay (h : ∀ i x, u i x ≤ EfxTwin.V (u i) (X i))
    (i : Fin (n+1)) (x : Fin (m+1)) :
    val u X i x ≤ EfxTwin.V (val u X i) (seat X i) := by
  cases i using Fin.cases
  · rw [seatZero,EfxTwin.V,additive_valuation,sum_singleton]
    cases x using Fin.cases <;> simp
  case succ j =>
    rw [seatS,sumUp]
    cases x using Fin.cases <;> simp [h]

lemma poolPay (h : ∀ i, EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) (i : Fin (n+1)) :
    EfxTwin.V (val u X i) (up U) ≤ EfxTwin.V (val u X i) (seat X i) := by
  cases i using Fin.cases
  · rw [sumZero,seatZero,EfxTwin.V,additive_valuation,sum_singleton,val00]
    have le : (U.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ U).trans (Fintype.card_fin m).le
    linarith
  case succ j =>
    simpa using h j

lemma forced (Z : Fin (n+1) → Bag (m+1))
    (pay : ∀ i g, val u X i g ≤ EfxTwin.V (val u X i) (Z i)) : (0 : Fin (m+1)) ∈ Z 0 := by
  by_contra no
  have h := pay 0 0
  rw [← back _ no,sumZero,val00] at h
  have t : (down (Z 0)).card ≤ m := (card_le_univ _).trans (Fintype.card_fin _).le
  exact (not_lt_of_ge h) (lt_of_le_of_lt (by exact_mod_cast t) (lt_add_one _))

lemma unchanged (fixed : ∀ Y, is_partial_allocation Y →
    (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) →
    (∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) → Y = X)
    (Z : Fin (n+1) → Bag (m+1)) (dis : is_partial_allocation Z)
    (fair : ∀ i j, i ≠ j → Pass (val u X i) (Z i) (Z j))
    (pay : ∀ i g, val u X i g ≤ EfxTwin.V (val u X i) (Z i)) :
    ∀ i : Fin n, Z i.succ = up (X i) := by
  let Y (i : Fin n) := down (Z i.succ)
  have old (i : Fin n) : Z i.succ = up (Y i) :=
    (back _ (fun z => disjoint_left.mp (dis _ _ (Fin.succ_ne_zero i)) z (forced Z pay))).symm
  suffices eq : Y = X by
    intro i
    rw [old,eq]
  apply fixed
  · intro i j ne
    exact disjoint_left.mpr fun g a b => disjoint_left.mp
      (dis _ _ ((Fin.succ_injective _).ne ne)) ((in_down _ g).mp a) ((in_down _ _).mp b)
  · intro i
    have h := pay i.succ 0
    rwa [old,sumUp,valS0] at h
  intro i j ne g hg
  have h := fair i.succ j.succ ((Fin.succ_injective _).ne ne) g.succ
    (by rw [old];exact (in_up _ _).mpr hg)
  have eq : (up (Y j)).erase g.succ = up ((Y j).erase g) := by
    ext x
    cases x using Fin.cases <;> simp
  rwa [old,old,eq,sumUp,sumUp] at h

lemma onlyOne (hn : 0 < n) (h : ∀ i x, 0 < val u X i x)
    (Z : Fin (n+1) → Bag (m+1))
    (fair : ∀ i j, i ≠ j → Pass (val u X i) (Z i) (Z j))
    (keep : ∀ i : Fin n, Z i.succ = up (X i))
    (z : (0 : Fin (m+1)) ∈ Z 0) : ((Z 0).erase 0).card ≤ 1 := by
  by_contra! large
  obtain ⟨x,xm,y,ym,ne⟩ := one_lt_card.mp large
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨nx,xz⟩ := mem_erase.mp xm
  obtain ⟨ny,yz⟩ := mem_erase.mp ym
  have want := fair i.succ 0 (Fin.succ_ne_zero _) x xz
  rw [keep,sumUp] at want
  have sub : ({0,y} : Bag (m+1)) ⊆ (Z 0).erase x :=
    insert_subset (mem_erase.mpr ⟨nx.symm,z⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨ne.symm,yz⟩))
  have mono : EfxTwin.V (val u X i.succ) {0,y} ≤ EfxTwin.V (u i) (X i) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => (h _ g).le)).trans want
  rw [EfxTwin.V,additive_valuation,sum_pair ny.symm,valS0] at mono
  have hy := h i.succ y
  exact (lt_add_of_pos_right _ hy).not_ge mono

lemma classify (hn : 0 < n) (hp : ∀ i g, 0 < val u X i g)
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (all : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i) (sz : ∀ i, (X i).card = 2)
    (base : ∀ i g, u i g ≤ EfxTwin.V (u i) (X i))
    (fixed : ∀ Y, is_partial_allocation Y →
      (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) →
      (∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) → Y = X)
    (Z : Fin (n+1) → Bag (m+1)) :
    (is_partial_allocation Z ∧ (∀ i g, val u X i g ≤ EfxTwin.V (val u X i) (Z i)) ∧
       ∀ i j, i ≠ j → Pass (val u X i) (Z i) (Z j)) ↔
    (∃ D ⊆ up U, D.card ≤ 1 ∧ Z 0 = insert 0 D ∧ ∀ i, i ≠ 0 → Z i = seat X i) := by
  constructor
  · rintro ⟨dz,pay,fair⟩
    have keep := unchanged fixed Z dz fair pay
    have z := forced Z pay
    have orig (i : Fin (n+1)) (ne : i ≠ 0) : Z i = seat X i := by
      cases i using Fin.cases
      · exact (ne rfl).elim
      case succ i => rw [seatS,keep]
    refine ⟨(Z 0).erase 0,?_,onlyOne hn hp Z fair keep z,(insert_erase z).symm,orig⟩
    intro g hg
    obtain ⟨ng,hg⟩ := mem_erase.mp hg
    rcases cover (X:=X) all g with h|⟨i,gi⟩
    · exact h
    by_cases h : i = 0
    · simp [h,ng] at gi
    rw [← orig i h] at gi
    exact (disjoint_left.mp (dz i 0 h) gi hg).elim
  rintro ⟨D,sub,ds,z,orig⟩
  have size (i) : (Z i).card ≤ 2 := by
    cases i using Fin.cases
    · rw [z]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ds)
    case succ i =>
      rw [orig _ (Fin.succ_ne_zero _),seatS,up_size,sz]
  have pay (i) (g) : val u X i g ≤ EfxTwin.V (val u X i) (Z i) := by
    apply (basePay base i g).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => (hp _ _).le)
    by_cases e : i = 0
    · subst i
      rw [seatZero,z]
      simp
    rw [orig i e]
  refine ⟨?_,pay,?_⟩
  · intro i j ne
    have dj := disjoint dis i j ne
    by_cases a : i = 0
    · subst i
      rw [z,orig j ne.symm]
      rw [seatZero] at dj
      exact disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp dj,(apart free j).mono_left sub⟩
    rw [orig i a]
    by_cases b : j = 0
    · subst j
      rw [z]
      rw [seatZero] at dj
      exact disjoint_insert_right.mpr ⟨disjoint_singleton_right.mp dj,((apart free i).mono_left sub).symm⟩
    rw [orig j b]
    exact dj
  intro i j _ x hx
  have bound : ((Z j).erase x).card < 2 := (card_erase_lt_of_mem hx).trans_le (size _)
  by_cases empty : ((Z j).erase x).card = 0
  · rw [card_eq_zero.mp empty,EfxTwin.V,additive_valuation,sum_empty]
    exact sum_nonneg (fun g _ => (hp _ g).le)
  obtain ⟨g,hg⟩ := card_eq_one.mp (show ((Z j).erase x).card = 1 by omega)
  rw [hg,EfxTwin.V,additive_valuation,sum_singleton]
  exact pay i g

end EfxFloorLimit
open Finset EfxTwin EfxFloorLimit

theorem efx_singleton_floor_rigidity (t : ℕ) (ht : 3 ≤ t) :
    ∃ (w : Fin (2*t+1) → Fin (4*t+(t-1)+1) → ℝ) (Y : Fin (2*t+1) → Bag (4*t+(t-1)+1)) (P : Bag (4*t+(t-1)+1)),
      (∀ i g, 0 < w i g) ∧ is_partial_allocation Y ∧ Y 0 = {0} ∧
      (∀ i, i ≠ 0 → (Y i).card = 2) ∧ (∀ i, Disjoint P (Y i)) ∧
      (∀ g, g ∈ P ∨ ∃ i, g ∈ Y i) ∧ P.card = t - 1 ∧
      (∀ i, EfxTwin.V (w i) P ≤ EfxTwin.V (w i) (Y i)) ∧
      ∀ Z : Fin (2*t+1) → Bag (4*t+(t-1)+1),
        (is_partial_allocation Z ∧ (∀ i g, w i g ≤ EfxTwin.V (w i) (Z i)) ∧
          ∀ i j, i ≠ j → Pass (w i) (Z i) (Z j)) ↔
        (∃ D ⊆ P, D.card ≤ 1 ∧ Z 0 = insert 0 D ∧ ∀ i, i ≠ 0 → Z i = Y i) := by
  obtain ⟨u,X,U,h,dis,sz,free,all,num,low,_,_,_,_,_,fixed⟩ :=
    efx_efficient_blocked_sharp t (by omega)
  have hn (i) : 0 < EfxTwin.V (u i) (X i) := by
    let g : Fin (4*t+(t-1)) := ⟨0,by omega⟩
    exact (h i g).1.trans (h i g).2
  have hp := EfxFloorLimit.pos hn (fun i g => (h i g).1)
  refine ⟨EfxFloorLimit.val u X,seat X,up U,hp,EfxFloorLimit.disjoint dis,seatZero,?_,
    apart free,cover all,(up_size _).trans num,poolPay (fun i => (low i).le),
    EfxFloorLimit.classify (by omega) hp dis free all sz (fun i g => (h i g).2.le) fixed⟩
  intro i ne
  cases i using Fin.cases
  · exact (ne rfl).elim
  rw [seatS,up_size,sz]
