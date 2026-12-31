import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.Tcs.G

/-!
# efx_partial_quarter_charity

Topic: fair_division   Node: 00f5ce3415c7

Provenance: original. Related work: OP-7, IN-3602, N44. Original paper argument in state/campaigns/efx_additive_exists_of_five_le/quarter.md. Compare arXiv:1907.04596 §2 and arXiv:2102.10654 §§3–4 on unallocated items and discarded parts.

For every positive number n of agents, any number m of goods and any nonnegative real additive item values, there is a disjoint partial allocation X which is EFX and which leaves a number k of unallocated goods satisfying either k = 0 or 4k + 4 ≤ m. Here k is the cardinality of EfxReach.spare X, the goods in none of the bundles. EFX compares each agent's own utility to every other bundle's value after removing any one good, including a good of value zero.
-/

namespace EfxCarry
open Finset
variable {n m : ℕ}
noncomputable section

def neighbors (edge : Fin m → Fin n → Prop) (D : Finset (Fin m)) (A : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact A.filter fun b => ∃ g ∈ D, edge g b

lemma mem_neighbors {edge : Fin m → Fin n → Prop} {D : Finset (Fin m)}
    {A : Finset (Fin n)} {b : Fin n} :
    b ∈ neighbors edge D A ↔ b ∈ A ∧ ∃ g ∈ D, edge g b := by
  classical
  exact mem_filter

def deficient (edge : Fin m → Fin n → Prop) (W : Finset (Fin m))
    (A : Finset (Fin n)) (g : Fin m) : Prop :=
  ∃ D ⊆ W, g ∈ D ∧ (neighbors edge D A).card < D.card ∧
    ∀ E ⊂ D, E.card ≤ (neighbors edge E A).card

lemma minimal_deficit {edge : Fin m → Fin n → Prop} {W : Finset (Fin m)}
    {A : Finset (Fin n)} (h : (neighbors edge W A).card < W.card) :
    ∃ D ⊆ W, (neighbors edge D A).card < D.card ∧
      ∀ E ⊂ D, E.card ≤ (neighbors edge E A).card := by
  classical
  let pool := W.powerset.filter fun D => (neighbors edge D A).card < D.card
  have hw : W ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩
  obtain ⟨D, hd, least⟩ := pool.exists_min_image card ⟨W, hw⟩
  obtain ⟨hs, lt⟩ := mem_filter.mp hd
  have sub := mem_powerset.mp hs
  refine ⟨D, sub, lt, ?_⟩
  intro E he
  apply le_of_not_gt
  intro lo
  have he' : E ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (he.1.trans sub), lo⟩
  exact not_lt_of_ge (least E he') (card_lt_card he)

lemma pick (edge : Fin m → Fin n → Prop) (W : Finset (Fin m))
    (A : Finset (Fin n)) (h : A.card < W.card) : ∃ g ∈ W, deficient edge W A g := by
  classical
  have le : neighbors edge W A ⊆ A := fun _ hb => (mem_neighbors.mp hb).1
  obtain ⟨D, hs, lt, least⟩ := minimal_deficit ((card_le_card le).trans_lt h)
  obtain ⟨g, hg⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt)
  exact ⟨g, hs hg, D, hs, hg, lt, least⟩

lemma pivot {edge : Fin m → Fin n → Prop} {W : Finset (Fin m)}
    {A : Finset (Fin n)} {g : Fin m} {b : Fin n}
    (hd : deficient edge W A g) (hb : b ∈ A) (hadj : edge g b) :
    ∃ h ∈ W.erase g, deficient edge (W.erase g) (A.erase b) h ∧ edge h b := by
  classical
  obtain ⟨D, dw, gd, lt, least⟩ := hd
  have bn : b ∈ neighbors edge D A := mem_neighbors.mpr ⟨hb, g, gd, hadj⟩
  have sub : neighbors edge (D.erase g) (A.erase b) ⊆ (neighbors edge D A).erase b := by
    intro x hx
    obtain ⟨xa, y, yd, e⟩ := mem_neighbors.mp hx
    obtain ⟨ne, xa⟩ := mem_erase.mp xa
    exact mem_erase.mpr ⟨ne, mem_neighbors.mpr ⟨xa, y, (mem_erase.mp yd).2, e⟩⟩
  have small : (neighbors edge (D.erase g) (A.erase b)).card < (D.erase g).card := by
    apply lt_of_le_of_lt (card_le_card sub)
    rw [card_erase_of_mem bn, card_erase_of_mem gd]
    have := card_pos.mpr (show (neighbors edge D A).Nonempty from ⟨b, bn⟩)
    omega
  obtain ⟨E, ed, cut, newmin⟩ := minimal_deficit small
  have old := least E ⟨ed.trans (erase_subset _ _), fun de => notMem_erase _ _ (ed (de gd))⟩
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card (cut.trans_le old)
  obtain ⟨xa, y, ye, ey⟩ := mem_neighbors.mp hx
  have eq : x = b := by
    by_contra ne
    exact hn (mem_neighbors.mpr ⟨mem_erase.mpr ⟨ne, xa⟩, y, ye, ey⟩)
  subst x
  have ew : E ⊆ W.erase g := by
    intro z hz
    obtain ⟨ne, zd⟩ := mem_erase.mp (ed hz)
    exact mem_erase.mpr ⟨ne, dw zd⟩
  exact ⟨y, ew ye, ⟨E, ew, ye, cut, newmin⟩, ey⟩

lemma shift {edge : Fin m → Fin n → Prop} {W : Finset (Fin m)}
    {A B : Finset (Fin n)} {g : Fin m} (hd : deficient edge W A g) (he : B = A) :
    deficient edge W B g := he.symm ▸ hd

end
end EfxCarry


set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
namespace EfxCarry
open Finset EfxReach EfxSparePath
open scoped Classical
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (X : Table n m) (e : Fin n)
noncomputable section

def cost (b : Fin n) : ℕ :=
  if b ∈ group u f X e then 0 else if want u e X (X b) then 1 else (X b).card - 2
def left (R : Finset (Fin n)) : ℕ := ∑ b ∈ univ \ R, cost u f X e b
def ones (R : Finset (Fin n)) := (univ \ R).filter fun b => cost u f X e b = 1

lemma ones_bound (R : Finset (Fin n)) : (ones u f X e R).card ≤ left u f X e R := by
  calc
    _ = ∑ _b ∈ ones u f X e R, (1 : ℕ) := by simp
    _ = ∑ b ∈ ones u f X e R, cost u f X e b :=
      sum_congr rfl fun _ h => (mem_filter.mp h).2.symm
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma spend {R : Finset (Fin n)} {b : Fin n} (hb : b ∉ R) :
    left u f X e (insert b R) + cost u f X e b = left u f X e R := by
  have eq : univ \ insert b R = (univ \ R).erase b := by ext i;simp
  unfold left
  rw [eq]
  exact sum_erase_add _ _ (mem_sdiff.mpr ⟨mem_univ _,hb⟩)

lemma ones_erase (R : Finset (Fin n)) (b : Fin n) :
    ones u f X e (insert b R) = (ones u f X e R).erase b := by
  ext i
  simp [ones]
  tauto

lemma count (he : 2 ≤ (X e).card) (many : ∀ b, 1 ≤ (X b).card)
    (j : Fin n) (hj : j ∈ group u f X e) (ne : j ≠ e) (jb : 2 ≤ (X j).card)
    (big : ∀ b, b ∉ group u f X e → ¬ want u e X (X b) → 2 ≤ (X b).card)
    (num : (spare X).card ≤ (univ.filter fun b => b ∉ group u f X e ∧
      ∀ i, i ≠ e → additive_valuation (u i) (X b) ≤ additive_valuation (u i) (X i)).card)
    (bd : (spare X).card ≤ left u f X e {e} + ((X e).card - 2))
    (total : (∑ i, (X i).card) + (spare X).card ≤ m) :
    4 * (spare X).card + 4 ≤ m := by
  let U := univ.filter fun b => b ∉ group u f X e ∧
      ∀ i, i ≠ e → additive_valuation (u i) (X b) ≤ additive_valuation (u i) (X i)
  let A := insert j U
  have hju : j ∉ U := fun h => (mem_filter.mp h).2.1 hj
  have heu : e ∉ U := fun h => (mem_filter.mp h).2.1 (inside u f X e)
  have ea : e ∉ A := fun h => (mem_insert.mp h).elim (Ne.symm ne) heu
  have ca : A.card = U.card + 1 := card_insert_of_notMem hju
  have more (i : Fin n) (hi : i ∈ univ \ ({e} : Finset (Fin n))) :
      cost u f X e i + (if i ∈ A then 2 else 0) ≤ (X i).card := by
    unfold cost
    by_cases h : i ∈ group u f X e
    · rw [if_pos h]
      split_ifs with hm
      · have eq := (mem_insert.mp hm).resolve_right (fun w => (mem_filter.mp w).2.1 h)
        subst i
        simpa using jb
      simp
    rw [if_neg h]
    by_cases w : want u e X (X i)
    · have na : i ∉ A := by
        intro hin
        have uw := (mem_insert.mp hin).resolve_left (show i ≠ j by rintro rfl;exact h hj)
        obtain ⟨b,bn,bl⟩ := w
        exact (not_lt_of_ge ((mem_filter.mp uw).2.2 b bn)) bl
      rw [if_pos w,if_neg na]
      exact many i
    rw [if_neg w]
    have := big i h w
    split <;> omega
  have le := sum_le_sum more
  rw [sum_add_distrib,← sum_filter] at le
  have eq : (univ \ ({e} : Finset (Fin n))).filter (fun i => i ∈ A) = A := by
    ext i
    simp only [mem_filter,mem_sdiff,mem_univ,mem_singleton,true_and,and_iff_right_iff_imp]
    exact fun hi h => ea (h ▸ hi)
  rw [eq,sum_const,smul_eq_mul,ca] at le
  have all := sum_erase_add (univ : Finset (Fin n)) (fun i => (X i).card) (mem_univ e)
  rw [← sdiff_singleton_eq_erase] at all
  change (spare X).card ≤ U.card at num
  unfold left at bd
  omega
end
end EfxCarry


namespace EfxCarry
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
  (X : Table n m) (e : Fin n)

def offer (b : Fin n) (g : Fin m) (F : Finset (Fin m)) : Prop :=
  F ⊂ X b ∧ F.Nonempty ∧ safe u e X (insert g F) ∧
  (want u e X (insert g F) ∨ accepts u f X e (insert g F)) ∧
  additive_valuation (u b) (insert g F) ≤ additive_valuation (u b) (X b)

lemma offer_holder (hx : legal u f e X) (opt : best u f e X)
    {b : Fin n} (out : b ∉ group u f X e)
    {T : Finset (Fin m)} (sub : T ⊆ X b ∪ spare X)
    (ok : safe u e X T) (rej : ∀ x ∈ T, ¬ accepts u f X e (T.erase x)) :
    additive_valuation (u b) T ≤ additive_valuation (u b) (X b) := by
  by_contra! win
  have ne : b ≠ e := by rintro rfl; exact out (inside u f X b)
  obtain ⟨p,hp,fix⟩ := fixed u f e X hx
  let Y := Function.update X b T
  have eq : Y b = T := Function.update_self _ _ _
  have same (i) (hi : i ≠ b) : Y i = X i := Function.update_of_ne hi _ _
  have up (i) (_ : i ≠ e) :
      additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
    by_cases ib : i = b
    · subst i; rw [eq]; exact win.le
    rw [same i ib]
  have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) :=
    transfer u f Y (EfxReach.update u f X b (restrict u f X b (hx.2.1 i hi))
      (ok i hi)) (up i hi)
  have all (i) : efx_slot_accepts u f Y univ i (Y (p i)) := by
    by_cases hi : i ∈ group u f X e
    · have ib : p i ≠ b := fun h => out ((p.injective (h.trans (fix b out).symm)) ▸ hi)
      rw [same _ ib]
      apply EfxReach.update u f X b (restrict u f X b (hp i))
      intro x h
      by_contra! lt
      exact rej x h ⟨i,hi,restrict u f X e (transfer u f X (hp i) lt.le)⟩
    rw [fix i hi]
    exact diag i (by rintro rfl; exact hi (inside u f X i))
  have hy : legal u f e Y := ⟨separate b X hx.1 sub,diag,p,all⟩
  have le := (opt Y hy up).1 b ne
  rw [eq] at le
  exact not_lt_of_ge le win

lemma make_offer (hu : ∀ i g, 0 < u i g) (hx : legal u f e X) (opt : best u f e X)
    {b : Fin n} (out : b ∉ group u f X e) (un : ¬ want u e X (X b))
    {g : Fin m} (hg : g ∈ spare X) (low : ¬ want u e X {g})
    (no : ¬ accepts u f X e {g}) : ∃ F, offer u f X e b g F := by
  classical
  have ne : b ≠ e := by rintro rfl; exact out (inside u f X b)
  have fresh := (mem_filter.mp hg).2 b
  let D := insert g (X b)
  let P (V : Finset (Fin m)) := want u e X V ∨ accepts u f X e V
  have inc : additive_valuation (u b) (X b) < additive_valuation (u b) D := by
    simp only [D,additive_valuation,sum_insert fresh]
    exact lt_add_of_pos_left _ (hu b g)
  obtain ⟨T,ht,least⟩ := (D.powerset.filter P).exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),Or.inl ⟨b,ne,inc⟩⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp ht).1
  have hit := (mem_filter.mp ht).2
  have minT (x) (h : x ∈ T) : ¬ P (T.erase x) := by
    intro hP
    exact not_lt_of_ge (least (T.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),hP⟩)) (card_erase_lt_of_mem h)
  have safeT : safe u e X T := by
    intro i hi x h
    exact le_of_not_gt (fun lt => minT x h (Or.inl ⟨i,hi,lt⟩))
  have le := offer_holder u f X e hx opt out (T:=T)
    (sub.trans (insert_subset (mem_union_right _ hg) subset_union_left)) safeT
    (fun x h ha => minT x h (Or.inr ha))
  have subF : T.erase g ⊆ X b := by
    intro x h
    exact (mem_insert.mp (sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  have mem : g ∈ T := by
    by_contra ng
    rw [erase_eq_of_notMem ng] at subF
    have mono (i) : additive_valuation (u i) T ≤ additive_valuation (u i) (X b) :=
      sum_le_sum_of_subset_of_nonneg subF (fun x _ _ => (hu i x).le)
    rcases hit with ⟨i,hi,lt⟩ | ⟨i,hi,ha⟩
    · exact un ⟨i,hi,lt.trans_le (mono i)⟩
    exact out (stable u f X e i hi b ne ⟨ha.1.trans (mono i),
      fun j hj x h => (ha.2 j hj x h).trans (mono i)⟩)
  have eq := insert_erase mem
  refine ⟨T.erase g,⟨subF,?_⟩,?_,by rw [eq]; exact safeT,by rw [eq]; exact hit,
    by rw [eq]; exact le⟩
  · intro rev
    have hD : T = D := eq.symm.trans (congrArg (insert g) (Subset.antisymm subF rev))
    rw [hD] at le
    exact not_lt_of_ge le inc
  · apply nonempty_iff_ne_empty.mpr
    intro h
    rw [h] at eq
    rw [← eq] at hit
    exact hit.elim low no

end EfxCarry


set_option maxHeartbeats 1500000
namespace EfxCarry
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
  (X : Table n m) (e : Fin n)

def nice (i : Fin n) (T : Finset (Fin m)) : Prop :=
  i ∉ group u f X e ∧ safe u e X T ∧ (∀ x ∈ T, ¬ accepts u f X e (T.erase x)) ∧
  additive_valuation (u i) (X i) < additive_valuation (u i) T
def usable (i : Fin n) (T : Finset (Fin m)) : Prop :=
  T = X i ∨ nice u f X e i T

lemma finish (hu : ∀ i g, 0 ≤ u i g)
    (hx : legal u f e X) (opt : best u f e X) (Y : Table n m)
    (hd : is_partial_allocation Y)
    (rest : ∀ i, i ≠ e → usable u f X e i (Y i))
    (ok : safe u e X (Y e)) (acc : accepts u f X e (Y e)) :
    (∀ i, i ≠ e → Y i = X i) ∧ ¬ want u e X (Y e) := by
  classical
  let S := group u f X e
  have same (i) (hi : i ∈ S) (ne : i ≠ e) : Y i = X i := by
    rcases rest i ne with eq|w
    · exact eq
    exact (w.1 hi).elim
  have ge (i) (ne : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
    rcases rest i ne with eq|w
    · rw [eq]
    exact w.2.2.2.le
  have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) := by
    apply transfer u f Y (B:=X i) _ (ge i hi)
    refine ⟨(hx.2.1 _ hi).1,fun j _ => ?_⟩
    by_cases hj : j = e
    · subst j;exact ok i hi
    rcases rest j hj with eq|w
    · rw [eq];exact (hx.2.1 _ hi).2 j (mem_univ _)
    exact w.2.1 i hi
  let R := fun i j => efx_slot_accepts u f Y univ i (Y j)
  have hall : ∃ p : Equiv.Perm (Fin n), ∀ i, R i (p i) := by
    apply finite_assignment_closed_vacancy R e diag
    intro B he hc
    by_contra! no
    have step (i) (hi : i ∈ B ∩ S) (V) (ha : atOld u f X e i V) :
        efx_slot_accepts u f Y univ i V := by
      have lift (T) (ht : additive_valuation (u i) V ≤ additive_valuation (u i) T)
          (ht' : additive_valuation (u i) (Y e) ≤ additive_valuation (u i) T) :
          efx_slot_accepts u f Y univ i T := by
        refine ⟨ha.1.trans ht,fun j _ g hg => ?_⟩
        by_cases hj : j = e
        · subst j
          rw [additive_valuation_erase_of_mem _ _ _ hg]
          exact (sub_le_self _ (hu i g)).trans ht'
        rcases rest j hj with eq|w
        · rw [eq] at hg ⊢
          exact (ha.2 j (mem_erase.mpr ⟨hj,mem_univ _⟩) g hg).trans ht
        by_contra! lt
        have le := ht.trans lt.le
        exact w.2.2.1 g hg ⟨i,(mem_inter.mp hi).2,ha.1.trans le,
          fun k hk x h => (ha.2 k hk x h).trans le⟩
      rcases le_total (additive_valuation (u i) (Y e)) (additive_valuation (u i) V) with le|le
      · exact lift _ le_rfl le
      exact (no i (mem_inter.mp hi).1 (lift _ le le_rfl)).elim
    have hs : closed u f X e (B ∩ S) := by
      intro i hi j ne h
      have sj := stable u f X e _ (mem_inter.mp hi).2 j ne h
      refine mem_inter.mpr ⟨hc i (mem_inter.mp hi).1 j ne ?_,sj⟩
      unfold R
      rw [same j sj ne]
      exact step i hi _ h
    obtain ⟨a,ha,h⟩ := acc
    have hB : a ∈ B ∩ S := (mem_filter.mp ha).2 (B ∩ S)
      (mem_inter.mpr ⟨he,inside u f X e⟩) hs
    exact no a (mem_inter.mp hB).1 (step a hB _ h)
  have hy : legal u f e Y := ⟨hd,diag,hall⟩
  have eq (i) (ne : i ≠ e) : Y i = X i := by
    rcases rest i ne with h|w
    · exact h
    exact (not_lt_of_ge ((opt Y hy ge).1 i ne) w.2.2.2).elim
  exact ⟨eq,fun ⟨i,ne,h⟩ => not_lt_of_ge ((vacancy u f e X opt hy eq).2 i ne) h⟩

def front (R : Finset (Fin n)) (W T : Finset (Fin m)) : Prop :=
  ∀ q ∈ R, ∃ Y : Table n m, is_partial_allocation Y ∧ W ⊆ spare Y ∧ Y q = T ∧
    (∀ i, i ≠ q → usable u f X e i (Y i)) ∧ (∀ i, i ∉ R → Y i = X i)

lemma front_start (hx : legal u f e X) :
    front u f X e {e} (spare X) (X e) := by
  intro q hq
  rw [mem_singleton.mp hq]
  exact ⟨X,hx.1,Subset.refl _,rfl,fun _ _ => Or.inl rfl,fun _ _ => rfl⟩

lemma front_cut {R W T} (h : front u f X e R W T)
    {L} (hsw : L ⊆ W) {Z} (ht : Z ⊆ T ∪ (W \ L)) :
    front u f X e R L Z := by
  intro q hq
  obtain ⟨Y,hd,hw,eq,ha,hb⟩ := h q hq
  let A := Function.update Y q Z
  have hz : A q = Z := Function.update_self _ _ _
  have same (i) (hi : i ≠ q) : A i = Y i := Function.update_of_ne hi _ _
  have sub : Z ⊆ Y q ∪ spare Y := by
    rw [eq]
    exact ht.trans (union_subset_union (Subset.refl _) (sdiff_subset.trans hw))
  refine ⟨A,separate q Y hd sub,?_,hz,?_,?_⟩
  · intro x hx
    have old := (mem_filter.mp (hw (hsw hx))).2
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_cases hi : i = q
    · subst i
      rw [hz]
      intro hh
      apply old q
      rw [eq]
      exact (mem_union.mp (ht hh)).resolve_right (fun bad => (mem_sdiff.mp bad).2 hx)
    rw [same i hi]
    exact old i
  · intro i hi
    rw [same i hi]
    exact ha i hi
  intro i hi
  rw [same i (by rintro rfl; exact hi hq)]
  exact hb i hi

lemma front_extend (hx : legal u f e X)
    {R W T} (h : front u f X e R W T) {b} (hb : b ∉ R)
    {K} (inc : nice u f X e b (T ∪ K)) (hk : K ⊆ X b) (hw : W ⊆ spare X) :
    front u f X e (insert b R) W (X b \ K) := by
  intro q hq
  by_cases heq : q = b
  · subst q
    let A := Function.update X b (X b \ K)
    have same (i) (hi : i ≠ b) : A i = X i := Function.update_of_ne hi _ _
    have eq : A b = X b \ K := Function.update_self _ _ _
    refine ⟨A,separate b X hx.1 (sdiff_subset.trans subset_union_left),?_,eq,
      fun i hi => Or.inl (same i hi),fun i hi => same i (fun hh => hi (mem_insert.mpr (Or.inl hh)))⟩
    intro x hm
    have old := (mem_filter.mp (hw hm)).2
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_cases hi : i = b
    · subst i
      rw [eq]
      exact fun hh => old b (mem_sdiff.mp hh).1
    rw [same i hi]
    exact old i
  have mem := (mem_insert.mp hq).resolve_left heq
  obtain ⟨Y,hd,fresh,eq,rest,hs⟩ := h q mem
  have yb := hs b hb
  let A := Function.update Y b (X b \ K)
  have ab : A b = X b \ K := Function.update_self _ _ _
  have same (i) (hi : i ≠ b) : A i = Y i := Function.update_of_ne hi _ _
  have da : is_partial_allocation A := by
    apply separate b Y hd
    rw [yb]
    exact sdiff_subset.trans subset_union_left
  have free : K ⊆ spare A := by
    intro x hm
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_cases hi : i = b
    · subst i
      rw [ab]
      exact fun hh => (mem_sdiff.mp hh).2 hm
    rw [same i hi]
    exact disjoint_left.mp (hd b i (Ne.symm hi)) (yb.symm ▸ hk hm)
  let Z := Function.update A q (T ∪ K)
  have zq : Z q = T ∪ K := Function.update_self _ _ _
  have other (i) (hi : i ≠ q) : Z i = A i := Function.update_of_ne hi _ _
  have dz : is_partial_allocation Z := by
    apply separate q A da
    rw [same q heq,eq]
    exact union_subset_union (Subset.refl _) free
  have fw : W ⊆ spare Z := by
    intro x hm
    have old := (mem_filter.mp (fresh hm)).2
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_cases hi : i = q
    · subst i
      rw [zq]
      intro hg
      rcases mem_union.mp hg with hg|hg
      · exact old q (eq.symm ▸ hg)
      exact old b (yb.symm ▸ hk hg)
    rw [other i hi]
    by_cases ib : i = b
    · subst i
      rw [ab]
      exact fun hg => old b (yb.symm ▸ (mem_sdiff.mp hg).1)
    rw [same i ib]
    exact old i
  let p := Equiv.swap b q
  have pb : p b = q := Equiv.swap_apply_left _ _
  have pq : p q = b := Equiv.swap_apply_right _ _
  have ps (i) (ib : i ≠ b) (iq : i ≠ q) : p i = i := Equiv.swap_apply_of_ne_of_ne ib iq
  refine ⟨fun i => Z (p i),fun i j hij => dz _ _ (p.injective.ne hij),?_,?_,?_,?_⟩
  · intro x hh
    exact mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (fw hh)).2 (p i)⟩
  · change Z (p q) = X b \ K
    rw [pq,other b (Ne.symm heq),ab]
  · intro i hi
    change usable u f X e i (Z (p i))
    by_cases ib : i = b
    · subst i
      rw [pb,zq]
      exact Or.inr inc
    rw [ps i ib hi,other i hi,same i ib]
    exact rest i hi
  intro i hi
  have ib : i ≠ b := fun hh => hi (mem_insert.mpr (Or.inl hh))
  have ir : i ∉ R := fun hh => hi (mem_insert.mpr (Or.inr hh))
  have iq : i ≠ q := by rintro rfl; exact ir mem
  change Z (p i) = X i
  rw [ps i ib iq,other i iq,same i ib]
  exact hs i ir

lemma front_fresh (nn : ∀ i g, 0 ≤ u i g)
    (hx : legal u f e X) (opt : best u f e X)
    {R W T} (h : front u f X e R W T) (_he : e ∈ R) {b}
    (inc : nice u f X e b T) : b ∉ R := by
  intro hb
  obtain ⟨Y,hd,_,eq,rest,_⟩ := h b hb
  have ne : b ≠ e := fun hbe => inc.1 (hbe.symm ▸ inside u f X e)
  have ye : Y e = X e := by
    rcases rest e ne.symm with h'|w
    · exact h'
    exact (w.1 (inside u f X e)).elim
  have ok' : safe u e X (Y e) := by
    rw [ye]
    exact fun i hi => (hx.2.1 i hi).2 e (mem_univ _)
  have acc' : accepts u f X e (Y e) := by rw [ye]; exact base u f e X hx
  have rest' (i) (_ : i ≠ e) : usable u f X e i (Y i) := by
    by_cases hi : i = b
    · subst i
      rw [eq]
      exact Or.inr inc
    exact rest i hi
  have old := (finish u f X e nn hx opt Y hd rest' ok' acc').1 b ne
  exact (ne_of_lt inc.2.2.2) (congrArg (additive_valuation (u b)) (old.symm.trans eq))

lemma front_reject (nn : ∀ i g, 0 ≤ u i g)
    (hx : legal u f e X) (opt : best u f e X)
    {R W T} (h : front u f X e R W T) (he : e ∈ R) (ok : safe u e X T)
    (bad : want u e X T ∨ ∃ j, j ≠ e ∧ ∃ x ∈ X j, x ∈ T) :
    ¬ accepts u f X e T := by
  intro acc
  obtain ⟨Y,hd,_,eq,rest,_⟩ := h e he
  obtain ⟨old,no⟩ := finish u f X e nn hx opt Y hd rest (eq.symm ▸ ok) (eq.symm ▸ acc)
  rcases bad with win | ⟨j,ne,x,hxj,ht⟩
  · exact no (eq.symm ▸ win)
  exact disjoint_left.mp (hd j e ne) ((old j ne).symm ▸ hxj) (eq.symm ▸ ht)

end EfxCarry


set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace EfxCarry
open Finset EfxReach EfxSparePath
open scoped Classical
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (X : Table n m) (e : Fin n)

def link (g : Fin m) (b : Fin n) : Prop :=
  ∃ F, offer u f X e b g F ∧ F.card = 1

def live (R : Finset (Fin n)) : Prop :=
  ∃ W T, W ⊆ spare X ∧ front u f X e R W T ∧ safe u e X T ∧
    want u e X T ∧ ¬ accepts u f X e T ∧
    (left u f X e R < W.card ∨
      ∃ g x, g ∉ W ∧ g ∈ spare X ∧ g ≠ x ∧ T = insert g {x} ∧
        left u f X e R ≤ W.card ∧
        front u f X e R (insert g W) {x} ∧
        deficient (link u f X e) (insert g W) (ones u f X e R) g)

def supply : Prop :=
  ∀ g ∈ spare X, ¬ want u e X {g} ∧ ¬ accepts u f X e {g} ∧
    ∃ T ⊆ insert g (X e), g ∈ T ∧ safe u e X T ∧ want u e X T ∧ ¬ accepts u f X e T

lemma reject_sub (nn : ∀ i g, 0 ≤ u i g) {A B : Finset (Fin m)}
    (r : ¬ accepts u f X e B) (h : A ⊆ B) : ¬ accepts u f X e A := by
  rintro ⟨i,hi,a⟩
  have le : additive_valuation (u i) A ≤ additive_valuation (u i) B := sum_le_sum_of_subset_of_nonneg h (fun j _ _ => nn i j)
  exact r ⟨i,hi,a.1.trans le,fun k hk x hx => (a.2 k hk x hx).trans le⟩

variable (hu : ∀ i g, 0 < u i g) (hx : legal u f e X) (opt : best u f e X)
  (sup : supply u f X e)
include hu hx opt

lemma emit {R W D} (he : e ∈ R) (hw : W ⊆ spare X) (hf : front u f X e R W D)
    {b g F} (hg : g ∈ W) (hs : F ⊆ D) (hs' : F ⊆ X b) (hn : F.Nonempty)
    (ok : safe u e X (insert g F))
    (trig : want u e X (insert g F) ∨ accepts u f X e (insert g F))
    (baseW : b = e → want u e X (insert g F))
    (bud : left u f X e R < W.card)
    (charge : 2 ≤ F.card → left u f X e R + 1 < W.card)
    (sel : F.card = 1 → deficient (link u f X e) W (ones u f X e R) g) :
    live u f X e R := by
  have fr : front u f X e R (W.erase g) (insert g F) :=
    front_cut u f X e hf (erase_subset _ _) (insert_subset
      (mem_union_right _ (mem_sdiff.mpr ⟨hg,notMem_erase _ _⟩)) (hs.trans subset_union_left))
  have rej : ¬ accepts u f X e (insert g F) := by
    apply front_reject u f X e (fun i j => (hu i j).le) hx opt fr he ok
    by_cases be : b = e
    · exact Or.inl (baseW be)
    obtain ⟨x,hxx⟩ := hn
    exact Or.inr ⟨b,be,x,hs' hxx,mem_insert_of_mem hxx⟩
  refine ⟨_,_,(erase_subset _ _).trans hw,fr,ok,trig.resolve_right rej,rej,?_⟩
  have size := card_erase_of_mem hg
  by_cases long : 2 ≤ F.card
  · have := charge long
    exact Or.inl (by omega)
  have one : F.card = 1 := by have := card_pos.mpr hn;omega
  have pickg := sel one
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  have gx : g ≠ x := by rintro rfl;exact (mem_filter.mp (hw hg)).2 b (hs' (mem_singleton_self _))
  refine Or.inr ⟨g,x,notMem_erase _ _,hw hg,gx,rfl,by omega,?_,?_⟩
  · rw [insert_erase hg]
    exact front_cut u f X e hf (Subset.refl _) (hs.trans subset_union_left)
  rw [insert_erase hg];exact pickg

include sup
lemma restart {R W b} (he : e ∈ R) (hw : W ⊆ spare X)
    (hf : front u f X e R W (X b))
    (out : b = e ∨ b ∉ group u f X e)
    (bud : left u f X e R < W.card)
    (charge : ¬want u e X (X b) → 3 ≤ (X b).card → left u f X e R + 1 < W.card) :
    live u f X e R := by
  have nn (i j) := (hu i j).le
  by_cases win : want u e X (X b)
  · have ok : safe u e X (X b) := fun i ne => (hx.2.1 i ne).2 b (mem_univ _)
    exact ⟨W,X b,hw,hf,ok,win,front_reject u f X e nn hx opt hf he ok (Or.inl win),Or.inl bud⟩
  obtain ⟨g,hg,sel⟩ := pick (link u f X e) W (ones u f X e R) ((ones_bound u f X e R).trans_lt bud)
  obtain ⟨low,no,T,sub,tg,ok,w,rej⟩ := sup g (hw hg)
  rcases out with rfl|out
  · have fs : T.erase g ⊆ X b := by
      intro i hi
      exact (mem_insert.mp (sub (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have lt : (T.erase g).card < (X b).card := by
      apply card_lt_card
      refine ⟨fs,fun rev => ?_⟩
      exact reject_sub u f X b nn rej (rev.trans (erase_subset _ _)) (base u f b X hx)
    have ne : (T.erase g).Nonempty := by
      by_contra! emp
      have eq := insert_erase tg
      rw [emp] at eq
      rw [← eq] at w;exact low w
    apply emit u f X b hu hx opt he hw hf hg fs fs ne
    · rw [insert_erase tg];exact ok
    · rw [insert_erase tg];exact Or.inl w
    · rw [insert_erase tg];exact fun _ => w
    · exact bud
    · exact fun h => charge win (by omega)
    · exact fun _ => sel
  obtain ⟨F,fo⟩ := make_offer u f X e hu hx opt out win (hw hg) low no
  have lt := card_lt_card fo.1
  exact emit u f X e hu hx opt he hw hf hg fo.1.1 fo.1.1 fo.2.1 fo.2.2.1 fo.2.2.2.1
    (fun eq => (out (eq.symm ▸ inside u f X e)).elim) bud
    (fun h => charge win (by omega)) (fun _ => sel)
end EfxCarry


set_option maxHeartbeats 2200000
namespace EfxCarry
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (X : Table n m) (e : Fin n)

lemma retained (nn : ∀ i g, 0 ≤ u i g) (hx : legal u f e X)
    {b g x F} (out : b ∉ group u f X e) (hg : g ∈ spare X) (gx : g ≠ x) (nx : x ∉ X b)
    (ok : safe u e X (insert g {x})) (no : ¬ accepts u f X e (insert g {x}))
    (win : additive_valuation (u b) (X b) < additive_valuation (u b) (insert g {x}))
    (fo : offer u f X e b g F) (sz : (X b).card = F.card + 1) :
    ∃ y ∈ X b, X b \ {y} = F ∧ nice u f X e b ({x} ∪ {y}) := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (X b \ F).card = 1 by rw [card_sdiff_of_subset fo.1.1];omega)
  have ym : y ∈ X b ∧ y ∉ F := mem_sdiff.mp (show y ∈ X b \ F by rw [hy];simp)
  have eq : insert y F = X b := by
    refine Subset.antisymm (insert_subset ym.1 fo.1.1) ?_
    intro z hz
    by_cases h : z ∈ F
    · exact mem_insert_of_mem h
    have sub : z ∈ X b \ F := mem_sdiff.mpr ⟨hz,h⟩
    rw [hy] at sub
    exact mem_insert.mpr (Or.inl (mem_singleton.mp sub))
  have ge : u b g ≤ u b y := by
    have le := fo.2.2.2.2
    have ng : g ∉ F := fun h => (mem_filter.mp hg).2 b (fo.1.1 h)
    rw [← eq] at le
    simp only [additive_valuation,sum_insert ng,sum_insert ym.2] at le
    exact le_of_add_le_add_right le
  have nb : b ≠ e := by rintro rfl;exact out (inside u f X b)
  have xne : x ≠ y := fun h => nx (h.symm ▸ ym.1)
  have xy : x ∉ ({y} : Finset (Fin m)) := by simpa using xne
  have ng : g ∉ ({x} : Finset (Fin m)) := by simpa using gx
  refine ⟨y,ym.1,?_,out,?_,?_,?_⟩
  · rw [sdiff_singleton_eq_erase]
    exact (congrArg (fun T : Finset (Fin m) => T.erase y) eq.symm).trans (erase_insert ym.2)
  · obtain ⟨t,ht⟩ := fo.2.1
    intro i ne j hj
    rw [singleton_union] at hj ⊢
    rcases mem_insert.mp hj with rfl|h
    · rw [erase_insert xy]
      have sub : ({y} : Finset (Fin m)) ⊆ (X b).erase t :=
        singleton_subset_iff.mpr (mem_erase.mpr ⟨by rintro rfl;exact ym.2 ht,ym.1⟩)
      exact (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => nn i z)).trans
        ((hx.2.1 i ne).2 b (mem_univ _) t (fo.1.1 ht))
    have jey := mem_singleton.mp h
    subst j
    rw [erase_insert_of_ne xne,erase_singleton]
    have le := ok i ne g (mem_insert_self _ _)
    rw [erase_insert ng] at le
    exact le
  · have ny : ¬ accepts u f X e (X b) := by
      rintro ⟨i,hi,a⟩
      exact out (stable u f X e i hi b nb a)
    intro j hj
    rw [singleton_union] at hj ⊢
    rcases mem_insert.mp hj with rfl|h
    · rw [erase_insert xy]
      exact reject_sub u f X e nn ny (singleton_subset_iff.mpr ym.1)
    have jey := mem_singleton.mp h
    subst j
    rw [erase_insert_of_ne xne,erase_singleton]
    exact reject_sub u f X e nn no (subset_insert _ _)
  rw [singleton_union]
  simp only [additive_valuation,sum_insert ng,sum_insert xy,sum_singleton] at win ⊢
  linarith only [win,ge]
end EfxCarry


set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace EfxCarry
open Finset EfxReach EfxSparePath
open scoped Classical
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (X : Table n m) (e : Fin n)
variable (hu : ∀ i g, 0 < u i g) (hx : legal u f e X) (opt : best u f e X)
  (sup : supply u f X e)
include hu hx opt sup

lemma proceed {R} (he : e ∈ R) (h : live u f X e R) :
    ∃ b, b ∉ R ∧ live u f X e (insert b R) := by
  have nn (i j) := (hu i j).le
  obtain ⟨W,T,hw,fr,ok,⟨b,ne,win⟩,no,credit⟩ := h
  have out := outside u f e X hx ne win (fun i hi acc => no ⟨i,hi,acc⟩)
  have good : nice u f X e b T := ⟨out,ok,fun _ _ =>
    reject_sub u f X e nn no (erase_subset _ _),win⟩
  have hb := front_fresh u f X e nn hx opt fr he good
  refine ⟨b,hb,?_⟩
  have step := spend u f X e hb
  have eq : cost u f X e b = if want u e X (X b) then 1 else (X b).card - 2 := by
    unfold cost;rw [if_neg out]
  have old : front u f X e (insert b R) W (X b) := by
    have ext := front_extend u f X e hx fr hb (K:=∅) (by simpa using good) (empty_subset _) hw
    simpa using ext
  have he' : e ∈ insert b R := mem_insert_of_mem he
  have free := restart u f X e hu hx opt sup he' hw old (Or.inr out)
  rcases credit with plenty|⟨g,x,ng,hg,gx,rfl,paid,frontX,sel⟩
  · refine free (by omega) (fun un sz => ?_)
    rw [if_neg un] at eq
    omega
  by_cases env : want u e X (X b)
  · rw [if_pos env] at eq
    exact free (by omega) (fun un => (un env).elim)
  rw [if_neg env] at eq
  by_cases big : 4 ≤ (X b).card
  · exact free (by omega) (fun _ _ => by omega)
  have len : (X b).card ≤ 3 := by omega
  by_cases special : cost u f X e b = 1 ∧ link u f X e g b
  · have bm : b ∈ ones u f X e R := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,hb⟩,special.1⟩
    obtain ⟨j,hj,dj,F,fo,one⟩ := pivot sel bm special.2
    rw [erase_insert ng] at hj dj
    rw [← ones_erase] at dj
    have c := special.1
    exact emit u f X e hu hx opt he' hw old hj fo.1.1 fo.1.1 fo.2.1 fo.2.2.1 fo.2.2.2.1
      (fun h => (ne h).elim) (by omega) (fun h => by omega) (fun _ => dj)
  obtain ⟨F,fo⟩ := make_offer u f X e hu hx opt out env hg (sup _ hg).1 (sup _ hg).2.1
  have lt := card_lt_card fo.1
  have pos := card_pos.mpr fo.2.1
  have short (one : F.card = 1) : cost u f X e b = 0 := by
    have n1 : cost u f X e b ≠ 1 := fun h => special ⟨h,F,fo,one⟩
    omega
  have sz : (X b).card = F.card + 1 := by
    by_cases h : F.card = 1
    · have := short h;omega
    omega
  have nx : x ∉ X b := by
    obtain ⟨Y,hd,_,ye,_,same⟩ := frontX e he
    intro hh
    exact disjoint_left.mp (hd b e ne) (by rw [same b hb];exact hh) (by rw [ye];simp)
  obtain ⟨y,hy,cut,niceY⟩ := retained u f X e nn hx out hg gx nx ok no win fo sz
  have hws : insert g W ⊆ spare X := insert_subset hg hw
  have ext := front_extend u f X e hx frontX hb niceY (singleton_subset_iff.mpr hy) hws
  rw [cut] at ext
  have cards := card_insert_of_notMem ng
  refine emit u f X e hu hx opt he' hws ext (mem_insert_self g W) (Subset.refl _)
    fo.1.1 fo.2.1 fo.2.2.1 fo.2.2.2.1 (fun h => (ne h).elim) (by omega)
    (fun h => by omega) (fun one => ?_)
  have bm : b ∉ ones u f X e R := by
    intro h
    have := (mem_filter.mp h).2
    have := short one
    omega
  rw [ones_erase,erase_eq_of_notMem bm]
  exact sel

lemma bound :
    (spare X).card ≤ left u f X e {e} + ((X e).card - 2) := by
  by_contra! bad
  have start : live u f X e {e} := restart u f X e hu hx opt sup
    (mem_singleton_self e) (Subset.refl _) (front_start u f X e hx) (Or.inl rfl)
    (by omega) (fun _ sz => by omega)
  let A := (univ : Finset (Finset (Fin n))).filter fun R => e ∈ R ∧ live u f X e R
  obtain ⟨R,hR,top⟩ := A.exists_max_image card
    ⟨{e},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,start⟩⟩
  obtain ⟨he,hl⟩ := (mem_filter.mp hR).2
  obtain ⟨b,hb,next⟩ := proceed u f X e hu hx opt sup he hl
  have c := top (insert b R) (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem he,next⟩)
  rw [card_insert_of_notMem hb] at c
  omega
end EfxCarry


set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace EfxQuarter
open Finset EfxReach
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g)
  (X : Table n m) (e : Fin n)
abbrev V (i : Fin n) := additive_valuation (u i)
abbrev pass (Y : Table n m) :=
  is_partial_allocation Y ∧ (∀ i j, i ≠ j → ∀ g ∈ Y j,
    V u i ((Y j).erase g) ≤ V u i (Y i)) ∧
    ((spare Y).card = 0 ∨ 4 * (spare Y).card + 4 ≤ m)

lemma small {T : Finset (Fin m)} (ht : T.card ≤ 1) {g x : Fin m} (ng : g ∉ T)
    (hx : x ∈ insert g T) (i : Fin n) (r : ℝ) (a : V u i T ≤ r) (b : u i g ≤ r) :
    V u i ((insert g T).erase x) ≤ r := by
  by_cases h : x = g
  · subst x;rw [erase_insert ng];exact a
  have mem := (mem_insert.mp hx).resolve_left h
  have eq : T = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa using ht)).symm
  subst T
  rw [erase_insert_of_ne (Ne.symm h),erase_singleton]
  simpa [V,additive_valuation] using b

include hu
lemma positive (hn : 0 < n) : ∃ Y : Table n m, pass u Y := by
  classical
  let e : Fin n := ⟨0,hn⟩
  let f : Fin n → ℝ := fun _ => 0
  have nn (i g) := (hu i g).le
  have nonneg (i) (T : Finset (Fin m)) : 0 ≤ V u i T := sum_nonneg fun g _ => nn i g
  by_cases complete : ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ V u i (bundle_of σ i)
  · obtain ⟨σ,hs,_⟩ := complete
    refine ⟨bundle_of σ,?_,hs,Or.inl (card_eq_zero.mpr ?_)⟩
    · intro i j ne
      exact disjoint_left.mpr fun g a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    refine eq_empty_of_forall_notMem fun g h => ?_
    exact (mem_filter.mp h).2 (σ g) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  let empty : Table n m := fun _ => ∅
  have hd : is_partial_allocation empty := by intro i j _;simp [empty]
  have h0 (i) : efx_slot_accepts u f empty univ i (empty i) := by
    exact ⟨nonneg _ _,fun _ _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨X,hx,opt,ng,he,⟨p,hp,_⟩,⟨a,ha,acc⟩,rej,low,_,step⟩ :=
    efx_partial_replacement_barrier u nn f e empty hd h0 complete
  let S := group u f X e
  let G := spare X
  let U := univ.filter fun j => j ∉ S ∧ ∀ i, i ≠ e → V u i (X j) ≤ V u i (X i)
  have num : G.card ≤ U.card := efx_spares_bounded_by_unenvied_outsiders u hu f e X hx opt
  obtain ⟨g,hg⟩ := ng
  have fresh := (mem_filter.mp hg).2
  obtain ⟨_,_,_,_,⟨w,wo,_⟩,_⟩ := step g hg
  have lone (i) (hi : i ≠ e) : u i g ≤ V u i (X i) := by
    have le : V u i {g} ≤ V u i G :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hg) (fun x _ _ => nn _ _)
    simpa [V,additive_valuation] using le.trans (low i hi).2
  have bigE : 2 ≤ (X e).card := by
    by_contra! h
    have ok : safe u e X (insert g (X e)) := fun i hi _ h' =>
      small u (by omega) (fresh e) h' i _ (low i hi).1 (lone i hi)
    have le : V u a (X e) ≤ V u a (insert g (X e)) :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun x _ _ => nn _ _)
    have lt := (change_vacancy u f e X nn hx opt
      (insert_subset (mem_union_right _ hg) subset_union_left) ok ha
      ⟨acc.1.trans le,fun j hj x h' => (acc.2 j hj x h').trans le⟩).1
    rw [card_insert_of_notMem (fresh e)] at lt
    omega
  have sup : EfxCarry.supply u f X e := by
    intro z hz
    obtain ⟨B,bs,bz,ok,⟨b,bo,win⟩,no⟩ := step z hz
    have no' : ¬ EfxSparePath.accepts u f X e B := fun ⟨i,hi,ai⟩ => no i hi ai
    have ne : b ≠ e := by rintro rfl;exact bo he
    refine ⟨?_,EfxCarry.reject_sub u f X e nn no' (singleton_subset_iff.mpr bz),
      B,bs,bz,ok,⟨b,ne,win⟩,no'⟩
    rintro ⟨i,ine,lt⟩
    have le : V u i {z} ≤ V u i G :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hz) (fun x _ _ => nn _ _)
    exact (not_lt_of_ge (le.trans (low i ine).2)) lt
  have bd := EfxCarry.bound u f X e hu hx opt sup
  have bigU (b) (bo : b ∉ S) (un : ¬ want u e X (X b)) : 2 ≤ (X b).card := by
    obtain ⟨F,fo⟩ := EfxCarry.make_offer u f X e hu hx opt bo un hg (sup _ hg).1 (sup _ hg).2.1
    have := card_lt_card fo.1
    have := card_pos.mpr fo.2.1
    omega
  have many (i) : 1 ≤ (X i).card := by
    by_cases ie : i = e
    · subst i;omega
    obtain ⟨x,xm⟩ := card_pos.mp (show 0 < (X e).card by omega)
    have pos : 0 < V u i ((X e).erase x) := by
      apply sum_pos (fun y _ => hu i y)
      apply card_pos.mp
      rw [card_erase_of_mem xm];omega
    have gt := pos.trans_le ((hx.2.1 i ie).2 e (mem_univ _) x xm)
    by_contra! lt
    rw [card_eq_zero.mp (show (X i).card = 0 by omega)] at gt
    simp [additive_valuation] at gt
  have extra : ∃ j ∈ S, j ≠ e ∧ 2 ≤ (X j).card := by
    by_contra! no
    let O := univ \ S
    obtain ⟨j,hj,top⟩ := O.exists_max_image (fun b => V u e (X b))
      ⟨w,mem_sdiff.mpr ⟨mem_univ _,wo⟩⟩
    refine rej e he j (mem_sdiff.mp hj).2 ⟨nonneg _ _,fun k hk x hx' => ?_⟩
    by_cases sk : k ∈ S
    · have tiny := no k sk (mem_erase.mp hk).1
      have empty' : (X k).erase x = ∅ := card_eq_zero.mp (by
        rw [card_erase_of_mem hx'];omega)
      rw [empty'];simpa [V,additive_valuation] using nonneg e (X j)
    rw [additive_valuation_erase_of_mem _ _ _ hx']
    exact (sub_le_self _ (nn _ _)).trans (top k (mem_sdiff.mpr ⟨mem_univ _,sk⟩))
  obtain ⟨j,js,je,jbig⟩ := extra
  have total : (∑ i, (X i).card) + G.card ≤ m := by
    have dis : Disjoint (univ.biUnion X) G := by
      apply disjoint_left.mpr
      intro t ht h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp h).2 i hi
    have h := card_le_univ ((univ.biUnion X) ∪ G)
    rw [card_union_of_disjoint dis,card_biUnion (by exact fun i _ j _ ne => hx.1 i j ne),
      Fintype.card_fin] at h
    exact h
  let Y := fun i => X (p i)
  have same : spare Y = G := by
    ext t
    simp only [G,spare,mem_filter,mem_univ,true_and,Y]
    exact ⟨fun h i => by simpa using h (p.symm i),fun h i => h _⟩
  exact ⟨Y,fun i j ne => hx.1 _ _ (p.injective.ne ne),
    fun i j _ => (hp i).2 (p j) (mem_univ _),Or.inr (by rw [same];exact EfxCarry.count u f X e bigE many j js je jbig bigU num bd total)⟩
end EfxQuarter
open Finset EfxReach EfxQuarter

theorem efx_partial_quarter_charity {n m : ℕ} (hn : 0 < n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ X : Fin n → Finset (Fin m), is_partial_allocation X ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
        additive_valuation (u i) (X i)) ∧
      ((EfxReach.spare X).card = 0 ∨ 4 * (EfxReach.spare X).card + 4 ≤ m) := by
  classical
  have hX (Y : Table n m) :
      IsClosed {r : ℝ | pass (fun i g => u i g + r) Y} := by
    unfold EfxQuarter.pass
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_const) (IsClosed.inter ?_ isClosed_const)
    refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
      (fun ne => isClosed_iInter (fun g => isClosed_iInter (fun hg => ?_)))))
    dsimp [EfxQuarter.V,additive_valuation]
    apply isClosed_le <;> fun_prop
  have hC : IsClosed {r : ℝ | ∃ Y : Table n m, pass (fun i g => u i g + r) Y} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite hX
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi];exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have h : Set.Ioi (0 : ℝ) ⊆ {r : ℝ | ∃ Y : Table n m, pass (fun i g => u i g + r) Y} :=
    fun r hr => EfxQuarter.positive _ (fun i g => add_pos_of_nonneg_of_pos (hu i g) hr) hn
  have hh := (closure_minimal h hC) hz
  change ∃ Y, pass (fun i g => u i g + 0) Y at hh
  simpa only [add_zero] using hh
