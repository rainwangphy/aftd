import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ExistsSubmodularInstanceNoEf1EnvyFreeableAllocationWithBobwLottery
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# submodular_no_ef1_envy_freeable_all_populations

Topic: fair_division   Node: 746e0653c22f

Provenance: original. Related work: OP-4563. Extends the three-agent example of arXiv:2610.14994, Theorem 5.1, by cloning its first row and first good. Experiment 81893 checks n = 3 through 9. Rechecked in experiment 81933.

For every natural number n at least three, there are n monotone submodular real valuations on subsets of n+1 goods, each zero on the empty set, such that no complete allocation is both EF1 and envy-freeable.
-/

namespace EfcClone
open Finset
def row {k : ℕ} (i : Fin (k+3)) : Fin 3 :=
  if h : i.val < 3 then ⟨i.val,h⟩ else 0
def good {k : ℕ} (g : Fin (k+4)) : Fin 4 :=
  if h : g.val < 4 then ⟨g.val,h⟩ else 0
def val (k : ℕ) (i : Fin (k+3)) (S : Finset (Fin (k+4))) : ℝ :=
  (ef1_efable_cex_value (row i) (S.image good) : ℝ)

theorem mono {k : ℕ} (i : Fin (k+3)) {S T : Finset (Fin (k+4))} (h : S ⊆ T) :
    val k i S ≤ val k i T := by
  unfold val
  exact_mod_cast ef1_efable_cex_mono _ _ _ (image_subset_image h)
@[simp] theorem empty {k : ℕ} (i : Fin (k+3)) : val k i ∅ = 0 := by
  have e : ∀ a, ef1_efable_cex_value a ∅ = 0 := by decide
  simp [val,e]
theorem pos {k : ℕ} (i : Fin (k+3)) (g : Fin (k+4)) : 0 < val k i {g} := by
  have e : ∀ a b, 0 < ef1_efable_cex_value a {b} := by decide
  simp only [val,image_singleton]
  exact_mod_cast e (row i) (good g)
end EfcClone
namespace EfcClone
open Finset

theorem sizes {k : ℕ} (A : Fin (k+4) → Fin (k+3)) (ef : allocation_is_ef1 (val k) A) :
    ∃ i, (allocation_bundle A i).card = 2 ∧
      ∀ j, j ≠ i → (allocation_bundle A j).card = 1 := by
  have total : (∑ j, (allocation_bundle A j).card) = k + 4 := by
    have h : (univ : Finset (Fin (k+4))).card = ∑ j, (allocation_bundle A j).card :=
      card_eq_sum_card_fiberwise (f := A) (fun _ _ => mem_univ _)
    simpa only [card_univ, Fintype.card_fin] using h.symm
  have big : ∃ i, 1 < (allocation_bundle A i).card := by
    by_contra! h
    have b : (∑ j, (allocation_bundle A j).card) ≤ ∑ _ : Fin (k+3), (1 : ℕ) :=
      sum_le_sum fun j _ => h j
    simp only [total, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at b
    omega
  obtain ⟨i,hi⟩ := big
  have posCard (j : Fin (k+3)) : 1 ≤ (allocation_bundle A j).card := by
    by_contra! bad
    have e := card_eq_zero.mp (show (allocation_bundle A j).card = 0 by omega)
    have good (S : Finset (Fin (k+4))) (hs : 0 < S.card) : 0 < val k j S := by
      obtain ⟨g,hg⟩ := card_pos.mp hs
      exact lt_of_lt_of_le (pos j g) (mono j (singleton_subset_iff.mpr hg))
    rcases ef j i with h | ⟨g,hg,h⟩
    · rw [e, empty] at h
      exact (good _ (by omega : 0 < (allocation_bundle A i).card)).not_ge h
    · rw [e, empty] at h
      exact (good ((allocation_bundle A i).erase g) (by
        rw [card_erase_of_mem hg]
        omega)).not_ge h
  let rest := (univ : Finset (Fin (k+3))).erase i
  have count : (∑ _ ∈ rest, (1 : ℕ)) = k + 2 := by
    simp only [sum_const, smul_eq_mul, mul_one, rest, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]; omega
  have eq : (∑ j ∈ rest, (allocation_bundle A j).card) + (allocation_bundle A i).card =
      k + 4 := (sum_erase_add univ (fun j => (allocation_bundle A j).card) (mem_univ i)).trans total
  have lower : (∑ _ ∈ rest, (1 : ℕ)) ≤ ∑ j ∈ rest, (allocation_bundle A j).card :=
    sum_le_sum fun j _ => posCard j
  refine ⟨i, by omega, ?_⟩
  intro j hji
  by_contra bad
  have strict : (∑ _ ∈ rest, (1 : ℕ)) < ∑ x ∈ rest, (allocation_bundle A x).card :=
    sum_lt_sum (fun x _ => posCard x)
      ⟨j,mem_erase.mpr ⟨hji,mem_univ j⟩,lt_of_le_of_ne (posCard j) (Ne.symm bad)⟩
  omega

end EfcClone
namespace EfcClone
open Finset

theorem single {k : ℕ} (hk : 0 < k) (A : Fin (k+4) → Fin (k+3))
    (ef : allocation_is_ef1 (val k) A)
    (free : allocation_is_envy_freeable (val k) A) :
    ∃ i g, row i = 0 ∧ good g = 0 ∧ allocation_bundle A i = {g} := by
  obtain ⟨d, -, hs⟩ := sizes A ef
  -- At least one of the two copies of row zero owns a singleton.
  obtain ⟨i, hi, hid⟩ : ∃ i : Fin (k+3), row i = 0 ∧ i ≠ d := by
    let u : Fin (k+3) := ⟨0, by omega⟩
    let w : Fin (k+3) := ⟨3, by omega⟩
    have hwu : w ≠ u := by
      intro h
      have : (3 : ℕ) = 0 := congrArg Fin.val h
      omega
    by_cases h : u = d
    · exact ⟨w, rfl, fun hw => hwu (hw.trans h.symm)⟩
    exact ⟨u, rfl, h⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp (hs i hid)
  by_cases hx0 : good x = 0
  · exact ⟨i, x, hi, hx0, hx⟩
  -- A pair of copies of good zero would still be envied after either deletion.
  have prefer (g : Fin (k+4)) (hg : good g = 0) (T : Finset (Fin (k+4))) (ht : g ∈ T) :
      val k i (allocation_bundle A i) < val k i T := by
    have tab : ∀ b : Fin 4, b ≠ 0 →
        ef1_efable_cex_value 0 {b} < ef1_efable_cex_value 0 {0} := by decide
    refine lt_of_lt_of_le ?_ (mono i (singleton_subset_iff.mpr ht))
    rw [hx]
    simp only [val, image_singleton, hi, hg]
    exact_mod_cast tab (good x) hx0
  obtain ⟨g, hg, hgd⟩ : ∃ g : Fin (k+4), good g = 0 ∧ A g ≠ d := by
    let a : Fin (k+4) := ⟨0, by omega⟩
    let b : Fin (k+4) := ⟨4, by omega⟩
    have hba : b ≠ a := by
      intro h
      have : (4 : ℕ) = 0 := congrArg Fin.val h
      omega
    by_cases ha : A a = d
    · by_cases hb : A b = d
      · exfalso
        have ma : a ∈ allocation_bundle A d := by simp [allocation_bundle, ha]
        have mb : b ∈ allocation_bundle A d := by simp [allocation_bundle, hb]
        rcases ef i d with h | ⟨y, -, h⟩
        · exact (prefer a rfl _ ma).not_ge h
        by_cases e : a = y
        · exact (prefer b rfl ((allocation_bundle A d).erase y) (mem_erase.mpr ⟨fun hby => hba (hby.trans e.symm), mb⟩)).not_ge h
        exact (prefer a rfl ((allocation_bundle A d).erase y) (mem_erase.mpr ⟨e, ma⟩)).not_ge h
      exact ⟨b, rfl, hb⟩
    exact ⟨a, rfl, ha⟩
  obtain ⟨z, hz⟩ := card_eq_one.mp (hs (A g) hgd)
  have mg : g ∈ allocation_bundle A (A g) := by simp [allocation_bundle]
  rw [hz, mem_singleton] at mg
  have hsingle : allocation_bundle A (A g) = {g} := hz.trans (by rw [mg])
  by_cases hj : row (A g) = 0
  · exact ⟨A g, g, hj, hg, hsingle⟩
  -- The comparative advantage of row zero makes the swap strictly profitable.
  have tab : ∀ r : Fin 3, r ≠ 0 → ∀ b : Fin 4, b ≠ 0 →
      ef1_efable_cex_value 0 {b} + ef1_efable_cex_value r {0} <
        ef1_efable_cex_value 0 {0} + ef1_efable_cex_value r {b} := by decide
  have gain : val k i (allocation_bundle A i) + val k (A g) (allocation_bundle A (A g)) <
      val k i (allocation_bundle A (A g)) + val k (A g) (allocation_bundle A i) := by
    rw [hx, hsingle]
    simp only [val, image_singleton, hi, hg]
    exact_mod_cast tab _ hj _ hx0
  obtain ⟨p, -, hp⟩ := free
  exfalso
  linarith only [gain, hp i (A g), hp (A g) i]
end EfcClone
namespace EfcClone
open Finset

def skipIndex {n : ℕ} (x : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  Equiv.swap x (Fin.last n) j.castSucc

theorem skip_inj {n : ℕ} (x : Fin (n+1)) : Function.Injective (skipIndex x) :=
  (Equiv.swap x (Fin.last n)).injective.comp (Fin.castSucc_injective n)

theorem skip_ne {n : ℕ} (x : Fin (n+1)) (j : Fin n) : skipIndex x j ≠ x := by
  intro h
  exact Fin.castSucc_ne_last j ((Equiv.swap x (Fin.last n)).injective
    (h.trans (Equiv.swap_apply_right x (Fin.last n)).symm))

theorem skip_range {n : ℕ} (x : Fin (n+1)) {y : Fin (n+1)} (h : y ≠ x) :
    ∃ j, skipIndex x j = y := by
  have ne : Equiv.swap x (Fin.last n) y ≠ Fin.last n := by
    intro he
    exact h ((Equiv.swap x (Fin.last n)).injective
      (he.trans (Equiv.swap_apply_left x (Fin.last n)).symm))
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr ne
  exact ⟨j, by rw [skipIndex, hj, Equiv.swap_apply_self]⟩

theorem skip_preserves {n : ℕ} {β : Type} (x : Fin (n+1)) (f : Fin (n+1) → β)
    (h : f x = f (Fin.last n)) (j : Fin n) :
    f (skipIndex x j) = f j.castSucc := by
  by_cases he : j.castSucc = x
  · rw [skipIndex, he, Equiv.swap_apply_left, h]
  · rw [skipIndex, Equiv.swap_apply_of_ne_of_ne he (Fin.castSucc_ne_last j)]

theorem drop {k : ℕ} (A : Fin (k+1+4) → Fin (k+1+3))
    (ef : allocation_is_ef1 (val (k+1)) A)
    (free : allocation_is_envy_freeable (val (k+1)) A)
    (i : Fin (k+1+3)) (g : Fin (k+1+4)) (hi : row i = 0) (hg : good g = 0)
    (s : allocation_bundle A i = {g}) :
    ∃ B, allocation_is_ef1 (val k) B ∧ allocation_is_envy_freeable (val k) B := by
  let I : Fin (k+3) → Fin (k+1+3) := skipIndex (n := k+3) i
  let G : Fin (k+4) → Fin (k+1+4) := skipIndex (n := k+4) g
  have ii : Function.Injective I := skip_inj (n := k+3) i
  have ig : Function.Injective G := skip_inj (n := k+4) g
  have ri : ∀ j, row (I j) = row j := by
    intro j
    have h : row i = row (k := k+1) (Fin.last (k+3)) := by
      rw [hi]
      unfold row
      rw [dif_neg (show ¬ (Fin.last (k+3)).val < 3 by change ¬ k + 3 < 3; omega)]
    exact skip_preserves (n := k+3) i (row (k := k+1)) h j
  have rg : (good (k := k+1)) ∘ G = good (k := k) := by
    funext x
    have h : good g = good (k := k+1) (Fin.last (k+4)) := by
      rw [hg]
      unfold good
      rw [dif_neg (show ¬ (Fin.last (k+4)).val < 4 by change ¬ k + 4 < 4; omega)]
    exact skip_preserves (n := k+4) g (good (k := k+1)) h x
  have vv : ∀ j (S : Finset (Fin (k+4))), val (k+1) (I j) (S.image G) = val k j S := by
    intro j S
    unfold val
    rw [ri, image_image, rg]
  have exists_owner : ∀ x, ∃ j, I j = A (G x) := by
    intro x
    apply skip_range (n := k+3) i
    intro e
    have m : G x ∈ allocation_bundle A i := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [s] at m
    exact skip_ne (n := k+4) g x (mem_singleton.mp m)
  choose B owner using exists_owner
  have ag : A g = i := (mem_filter.mp
    (show g ∈ allocation_bundle A i by rw [s]; exact mem_singleton_self _)).2
  have bu : ∀ j, (allocation_bundle B j).image G = allocation_bundle A (I j) := by
    intro j
    ext u
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_univ _, (owner x).symm.trans (congrArg I (mem_filter.mp hx).2)⟩
    · intro m
      have hu : A u = I j := (mem_filter.mp m).2
      have ne : u ≠ g := by
        intro e
        exact skip_ne (n := k+3) i j (hu.symm.trans ((congrArg A e).trans ag))
      obtain ⟨x,hx⟩ := skip_range (n := k+4) g ne
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,
        ii ((owner x).trans ((congrArg A hx).trans hu))⟩, hx⟩
  refine ⟨B, ?_, ?_⟩
  · intro a b
    have h := ef (I a) (I b)
    rw [← bu b, ← bu a, vv, vv] at h
    rcases h with h | ⟨u,hu,h⟩
    · exact Or.inl h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [← image_erase ig, vv] at h
    exact Or.inr ⟨x,hx,h⟩
  · obtain ⟨p,hp,h⟩ := free
    refine ⟨fun j => p (I j), fun j => hp (I j), ?_⟩
    intro a b
    have r := h (I a) (I b)
    rw [← bu b, ← bu a, vv, vv] at r
    exact r

end EfcClone
namespace EfcClone
open Finset

theorem submod {k : ℕ} (i : Fin (k+3)) (S T : Finset (Fin (k+4))) :
    val k i (S ∪ T) + val k i (S ∩ T) ≤ val k i S + val k i T := by
  have a : (S ∩ T).image good ⊆ S.image good ∩ T.image good :=
    subset_inter (image_subset_image inter_subset_left) (image_subset_image inter_subset_right)
  have h := le_trans (add_le_add_right (ef1_efable_cex_mono (row i) _ _ a) _)
    (ef1_efable_cex_submod (row i) (S.image good) (T.image good))
  simp only [val,image_union]
  exact_mod_cast h

theorem no (k : ℕ) (A : Fin (k+4) → Fin (k+3)) (ef : allocation_is_ef1 (val k) A)
    (free : allocation_is_envy_freeable (val k) A) : False := by
  induction k with
  | zero =>
    have eq : val 0 = fun i S => (ef1_efable_cex_value i S : ℝ) := by
      have r : @row 0 = id := by funext i; exact dif_pos i.isLt
      have g : @good 0 = id := by funext i; exact dif_pos i.isLt
      funext i S
      simp only [val,r,g,id_eq,image_id]
    rw [eq] at ef free
    rcases ef1_efable_cex_key A with h|⟨σ,_,h⟩
    · exact h ((ef1_efable_cex_ef1_iff A).mp ef)
    exact ef1_efable_cex_not_envy_freeable_of_perm _ A σ (by exact_mod_cast h) free
  | succ k ih =>
    obtain ⟨i,g,hi,hg,h⟩ := single (Nat.succ_pos k) A ef free
    obtain ⟨B,b,d⟩ := drop A ef free i g hi hg h
    exact ih B b d
end EfcClone

theorem submodular_no_ef1_envy_freeable_all_populations (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : Fin n → Finset (Fin (n+1)) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T) ∧
      ∀ A, ¬ (allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 3 := ⟨n-3,by omega⟩
  refine ⟨EfcClone.val k,fun i => ⟨EfcClone.empty _,?_,fun S T h => EfcClone.mono i h⟩,
    EfcClone.submod,fun A p => EfcClone.no k A p.1 p.2⟩
  simp
