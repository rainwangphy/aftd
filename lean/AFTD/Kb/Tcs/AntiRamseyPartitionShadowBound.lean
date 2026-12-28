import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# anti_ramsey_partition_shadow_bound

Topic: combinatorics   Node: 8acfe6e17e93

Provenance: helper lemma. OP-4114, arXiv:2612.30376 Question 6.1. Helper for the finite middle-deficit bounds using the Kruskal–Katona theorem.

For a uniform family of j-sets on r points of size at least n, the size of the i-fold lower shadow is at least the i-fold iteration of the explicit colex shadow formula, decreasing the set size at each step.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARShadow
open Finset Finset.Colex
open scoped FinsetFamily
variable {R r n j : ℕ}

-- Factorial division keeps the arithmetic in the finite checks small.
def binom (r j : ℕ) : ℕ :=
  r.factorial / (j.factorial * (r-j).factorial)

lemma binom_eq (hj : j ≤ r) : binom r j = r.choose j :=
  (Nat.choose_eq_factorial_div_factorial hj).symm

/-- Lower shadow size for an initial segment of n sets of size j on r points,
when n is attainable. Skip unused points until a whole layer fits. -/
def sh : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, n, j =>
    if n = 0 then 0
    else if 0 < j ∧ j ≤ r then
      if n ≤ binom r j then sh r n j
      else binom r (j-1) + sh r (n - binom r j) (j-1)
    else j

lemma init_closed (w : Fin R) (j : ℕ) : IsInitSeg (powersetCard j (Iic w)) j := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro s t hs ht
  refine mem_powersetCard.mpr ⟨?_,ht.2⟩
  obtain ⟨a,ha,_,hb⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp ht.1
  intro b eb
  by_cases e : b ∈ s
  · exact (mem_powersetCard.mp hs).1 e
  exact mem_Iic.mpr ((hb _ eb e).le.trans (mem_Iic.mp ((mem_powersetCard.mp hs).1 ha)))

-- The full layer below w gives the whole lower layer below w. The remaining
-- sets all contain w and give a disjoint contribution from their link.
lemma link_step (w : Fin R) (hj : 0 < j) (hw : j ≤ w.val)
    (hn : n ≤ (w.val+1).choose j) (ht : w.val.choose j < n)
    {F : Finset (Part R)} (hf : (F : Set (Part R)).Sized j) (hc : n ≤ F.card) :
    ∃ L : Finset (Part R), (L : Set (Part R)).Sized (j-1) ∧
      L.card = n - w.val.choose j ∧
      w.val.choose (j-1) + (∂ L).card ≤ (∂ F).card := by
  obtain ⟨C,sub,size,init⟩ := init_exists (init_closed w j) n (by
    rw [card_powersetCard, Fin.card_Iic]
    exact hn)
  let A := powersetCard j (Iio w)
  have ca : A.card = w.val.choose j := by
    unfold A
    rw [card_powersetCard, Fin.card_Iio]
  have full : A ⊆ C := by
    rcases init.total (init_range w j) with low | all
    · exact False.elim (ht.not_ge (size.ge.trans ((card_le_card low).trans ca.le)))
    exact all
  have base : powersetCard (j-1) (Iio w) ⊆ ∂ C := by
    intro S hS
    obtain ⟨su,sc⟩ := mem_powersetCard.mp hS
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Iio w \ S).card by
      rw [card_sdiff_of_subset su, Fin.card_Iio, sc]
      omega)
    obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
    refine mem_shadow_iff_insert_mem.mpr ⟨x,nx,full ?_⟩
    refine mem_powersetCard.mpr ⟨insert_subset hx su,?_⟩
    rw [card_insert_of_notMem nx, sc]
    omega
  let E := C \ A
  have ew (S : Part R) (hs : S ∈ E) : w ∈ S := by
    obtain ⟨cs,ns⟩ := mem_sdiff.mp hs
    obtain ⟨su,sc⟩ := mem_powersetCard.mp (sub cs)
    by_contra no
    apply ns
    refine mem_powersetCard.mpr ⟨?_,sc⟩
    intro x hx
    exact mem_Iio.mpr (lt_of_le_of_ne (mem_Iic.mp (su hx)) (fun e => no (e ▸ hx)))
  let L := E.image (fun S => S.erase w)
  refine ⟨L,?_,?_,?_⟩
  · intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    change (S.erase w).card = j-1
    rw [card_erase_of_mem (ew S hS), init.1 (mem_sdiff.mp hS).1]
  · have inj : Set.InjOn (fun S : Part R => S.erase w) E :=
      (erase_injOn' w).mono (fun S hs => ew S hs)
    unfold L
    rw [card_image_of_injOn inj]
    unfold E
    rw [card_sdiff_of_subset full, size, ca]
  let D := (∂ L).image (fun T => insert w T)
  have no (T : Part R) (ht : T ∈ ∂ L) : w ∉ T := by
    obtain ⟨S,hs,x,_,rfl⟩ := mem_shadow_iff.mp ht
    obtain ⟨V,_,rfl⟩ := mem_image.mp hs
    exact fun h => notMem_erase w V (mem_of_mem_erase h)
  have cd : D.card = (∂ L).card := by
    unfold D
    apply card_image_of_injOn
    intro S hs T ht e
    change insert w S = insert w T at e
    simpa only [erase_insert (no S hs), erase_insert (no T ht)] using
      congrArg (fun X : Part R => X.erase w) e
  have high : D ⊆ ∂ C := by
    intro Y hy
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨S,hs,x,hx,rfl⟩ := mem_shadow_iff.mp ht
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    have hw' : w ∈ V.erase x := mem_erase.mpr ⟨ne.symm,ew V hv⟩
    change insert w ((V.erase w).erase x) ∈ ∂ C
    rw [erase_right_comm, insert_erase hw']
    exact erase_mem_shadow (mem_sdiff.mp hv).1 mem
  have dis : Disjoint (powersetCard (j-1) (Iio w)) D := by
    refine disjoint_left.mpr ?_
    intro T ht hd
    obtain ⟨S,_,rfl⟩ := mem_image.mp hd
    exact lt_irrefl w (mem_Iio.mp ((mem_powersetCard.mp ht).1 (mem_insert_self w S)))
  have sum := card_le_card (union_subset base high)
  rw [card_union_of_disjoint dis, card_powersetCard, Fin.card_Iio, cd] at sum
  exact sum.trans (kruskal_katona hf (size.le.trans hc) init)

lemma sh_le_aux (r n j : ℕ) (F : Finset (Part R)) (hr : r ≤ R)
    (hn : n ≤ r.choose j) (hf : (F : Set (Part R)).Sized j) (hc : n ≤ F.card) :
    sh r n j ≤ (∂ F).card := by
  induction r generalizing n j F with
  | zero =>
    rw [sh]
    exact Nat.zero_le _
  | succ r ih =>
    rw [sh]
    by_cases z : n = 0
    · rw [if_pos z]
      exact Nat.zero_le _
    rw [if_neg z]
    by_cases active : 0 < j ∧ j ≤ r
    · rw [if_pos active, binom_eq active.2, binom_eq (show j-1 ≤ r by omega)]
      by_cases low : n ≤ r.choose j
      · rw [if_pos low]
        exact ih n j F (by omega) low hf hc
      rw [if_neg low]
      let w : Fin R := ⟨r,by omega⟩
      obtain ⟨L,ls,lc,step⟩ := link_step w active.1 active.2 hn (lt_of_not_ge low) hf hc
      rw [Nat.choose_succ_left r j active.1] at hn
      have ih' := ih (n - r.choose j) (j-1) L (by omega) (by omega) ls lc.ge
      exact (Nat.add_le_add_left ih' (r.choose (j-1))).trans step
    rw [if_neg active]
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < F.card by omega)
    rw [← hf hs, ← card_image_of_injOn S.erase_injOn]
    apply card_le_card
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact erase_mem_shadow hs hx

lemma sh_le {F : Finset (Part r)} (hf : (F : Set (Part r)).Sized j)
    (hc : n ≤ F.card) : sh r n j ≤ (∂ F).card := by
  have sub : F ⊆ powersetCard j (univ : Part r) :=
    fun S h => mem_powersetCard.mpr ⟨subset_univ _,hf h⟩
  have hn := hc.trans (card_le_card sub)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hn
  exact sh_le_aux r n j F le_rfl hn hf hc

lemma card_le_of_shadow {F : Finset (Part r)} {t u : ℕ}
    (hf : (F : Set (Part r)).Sized j) (cap : (∂ F).card ≤ t)
    (test : t < sh r (u+1) j) : F.card ≤ u := by
  by_contra! h
  exact test.not_ge ((sh_le hf (show u+1 ≤ F.card by omega)).trans cap)

def shIter (r n j : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => sh r (shIter r n j i) (j-i)
end ARShadow

open scoped FinsetFamily in
theorem anti_ramsey_partition_shadow_bound {r n j : ℕ} (i : ℕ)
    {F : Finset (Finset (Fin r))} (hf : (F : Set (Finset (Fin r))).Sized j)
    (hc : n ≤ F.card) : ARShadow.shIter r n j i ≤ (∂^[i] F).card := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    rw [ARShadow.shIter, Function.iterate_succ_apply']
    exact ARShadow.sh_le (hf.shadow_iterate (k := i)) ih
