import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.C

/-!
# lu_prefix_monic_mass

Topic: graphs   Node: 01e8fd569690

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

For finite fields with 2 nonzero and n≥3, the top prefix count at r equals the sum over nonzero K and monic D of compressed degree floor((n−1)/2) of the number of admissible roots passing the first r splits after packing.
-/

namespace LUMark
open Polynomial LUCount LUPoly LUGap LUShift Finset Classical
variable {F : Type} [Field F] [Fintype F] {n r m : ℕ} {K : F}
noncomputable section

def cutRoots (n : ℕ) (K : F) (r : ℕ) (D : F[X]) :=
  (solutions n K (X^(LUCount.c n)*D)).filter fun Y =>
    splitTest (pack n (D,Y)).1 (pack n (D,Y)).2 r

def compressedWidth (n : ℕ) := n/2 - LUCount.c n

lemma cut_pack {D Y : F[X]} (hn : 3 ≤ n) (hd : D ∈ mons F (compressedWidth n))
    (hy : Y ∈ cutRoots n K r D) :
    let t := pack n (D,Y)
    State n K t.1 t.2 ∧ splitTest t.1 t.2 r ∧ t.1.natDegree=n-1 := by
  obtain ⟨hm,he⟩ := mem_mons.mp hd
  have hc : LUCount.c n=1-n%2 := rfl
  unfold compressedWidth at he
  obtain ⟨a,b⟩ := mem_filter.mp hy
  rw [mem_sol ((monic_X_pow _).mul hm).ne_zero,sizeX hm] at a
  refine ⟨(pack_state ..).mpr ⟨D.natDegree+LUCount.c n,by omega,by omega,hm,rfl,a.1,a.2⟩,b,?_⟩
  change (subst2 (LUCount.c n) D).natDegree=n-1
  rw [subst2_deg _ hm.ne_zero]
  omega

lemma cut_card (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) (K : F) (r : ℕ) :
    ∑ D ∈ mons F (compressedWidth n), (cutRoots n K r D).card =
      ((LUEdge.states n K).filter fun t => splitTest t.1 t.2 r ∧ t.1.natDegree=n-1).card := by
  rw [←card_sigma]
  apply card_bij (fun w _ => pack n (w.1,w.2))
  · rintro ⟨D,Y⟩ hw
    obtain ⟨a,b⟩ := mem_sigma.mp hw
    obtain ⟨h,u⟩ := cut_pack hn a b
    exact mem_filter.mpr ⟨(LUEdge.mem_states h2).mpr h,u⟩
  · rintro ⟨D,Y⟩ _ ⟨E,Z⟩ _ e
    obtain ⟨a,b⟩ := Prod.mk.inj (pack_inj n e)
    change D=E at a
    change Y=Z at b
    rw [a,b]
  · rintro ⟨B,P⟩ ht
    obtain ⟨h,u,w⟩ := mem_filter.mp ht
    have hb : State n K B P := (LUEdge.mem_states h2).mp h
    obtain ⟨⟨D,Y⟩,e⟩ := state_pack h2 hb
    have h0 := (pack_state n K (D,Y)).mp (by rw [e]; exact hb)
    obtain ⟨s,_,_,hs⟩ := h0
    have hm : D.Monic := hs.mon
    have hdeg : (subst2 (LUCount.c n) D).natDegree=n-1 := by
      change (pack n (D,Y)).1.natDegree=n-1
      rw [e]
      exact w
    rw [subst2_deg _ hm.ne_zero] at hdeg
    refine ⟨⟨D,Y⟩,mem_sigma.mpr ⟨mem_mons.mpr ⟨hm,?_⟩,mem_filter.mpr ⟨?_,?_⟩⟩,e⟩

    · change D.natDegree=compressedWidth n
      unfold compressedWidth LUCount.c
      unfold LUCount.c at hdeg
      omega
    · change Y ∈ solutions n K (X^(LUCount.c n)*D)
      rw [mem_sol ((monic_X_pow _).mul hm).ne_zero,sizeX hm,show D.natDegree+LUCount.c n=s from hs.size]
      exact ⟨hs.low,hs.div⟩
    · change splitTest (pack n (D,Y)).1 (pack n (D,Y)).2 r
      rw [e]
      exact u
end
end LUMark

open Polynomial LUCount LUPoly LUGap LUMark Finset Classical in
theorem lu_prefix_monic_mass {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    ∑ K ∈ univ.erase (0:F), ∑ D ∈ mons F (compressedWidth n), (cutRoots n K r D).card =
      prefixPool F n r true := by
  classical
  let T := fun K : F => ({K} : Finset F) ×ˢ ((LUEdge.states n K).filter
    fun t => splitTest t.1 t.2 r ∧ t.1.natDegree=n-1)
  let S := (univ.erase (0:F)).biUnion T
  have hc : S.card = ∑ K ∈ univ.erase (0:F), ∑ D ∈ mons F (compressedWidth n), (cutRoots n K r D).card := by
    unfold S
    rw [card_biUnion]
    · refine sum_congr rfl fun K hk => ?_
      rw [cut_card h2 hn]
      simp [T]
    intro K _ L _ ne
    exact disjoint_left.mpr (by
      rintro ⟨k,x⟩ hk hl
      simp only [T,mem_product,mem_singleton] at hk hl
      exact ne (hk.1.symm.trans hl.1))
  have hh : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←hc,←hh,prefixPool]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨k,B,P⟩
  simp only [S,T,mem_biUnion,mem_erase,mem_univ,and_true,mem_product,mem_singleton,
    mem_filter,LUEdge.mem_states h2,eq_self,iff_true]
  exact ⟨fun ⟨_,hk,e,h,u⟩ => by subst k;exact ⟨hk,h,u⟩,fun ⟨hk,h,u⟩ => ⟨k,hk,rfl,h,u⟩⟩
