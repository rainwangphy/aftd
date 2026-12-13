import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeLiftCount
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuShiftFree

/-!
# lu_edge_lift_space_bounds

Topic: graphs   Node: 3004f90954f4

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

The space of all scalar-lift data for reduced states of order n at least two over an odd finite field has size at most (q−1)q times the reduced population. The space of regular lift data misses at most the stated bound from bad scalars and lower layers.
-/

set_option maxHeartbeats 2800000

namespace LURed
open Polynomial LUShift LUCurve Finset Classical
variable {F : Type} [Field F] {n m a b r : ℕ} {K : F} {B P D Q f g : F[X]}
noncomputable section

open LUCount
variable [Fintype F]

open LUPoly
variable {w : F[X] × F[X]}

def dlayer (n : ℕ) (K : F) (r : ℕ) :=
  (mons F r ×ˢ small F r).filter fun w => w.1 ∣ N n K w.2

theorem mem_dl : w ∈ dlayer n K r ↔
    w.1.Monic ∧ w.1.natDegree=r ∧ w.2.degree < w.1.degree ∧ w.1 ∣ N n K w.2 := by
  rw [dlayer,mem_filter,mem_product,mem_mons,mem_small]
  constructor
  · rintro ⟨⟨⟨hm,hr⟩,hl⟩,hd⟩
    exact ⟨hm,hr,by rwa [degree_eq_natDegree hm.ne_zero,hr],hd⟩
  · rintro ⟨hm,hr,hl,hd⟩
    exact ⟨⟨⟨hm,hr⟩,by rwa [degree_eq_natDegree hm.ne_zero,hr] at hl⟩,hd⟩

theorem dlayer_card (n r : ℕ) (K : F) : (dlayer n K r).card = amount (2*n) K 0 r := by
  have hf : ∀ w ∈ dlayer n K r, w.1 ∈ mons F r := fun w hw =>
    mem_mons.mpr ⟨(mem_dl.mp hw).1,(mem_dl.mp hw).2.1⟩
  have hc := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hc
  rw [←hc,amount]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hd,hdeg⟩ := mem_mons.mp hD
  rw [pow_zero,one_mul]
  refine card_bij (fun w _ => w.2) ?_ ?_ ?_
  · rintro ⟨A,P⟩ ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    change A=D at e
    subst A
    obtain ⟨_,_,hl,hv⟩ := mem_dl.mp ha
    rw [mem_sol hd.ne_zero]
    exact ⟨hl,by simpa [H,N] using hv⟩
  · intro v hv w hw e
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) e
  · intro P hP
    rw [mem_sol hd.ne_zero] at hP
    exact ⟨(D,P),mem_filter.mpr ⟨mem_dl.mpr ⟨hd,hdeg,hP.1,by simpa [H,N] using hP.2⟩,rfl⟩,rfl⟩

def dtotal (n : ℕ) (K : F) (m : ℕ) := (range m).biUnion fun j => dlayer n K (j+1)

theorem mem_dt : w ∈ dtotal n K m ↔
    w.1.Monic ∧ 0 < w.1.natDegree ∧ w.1.natDegree ≤ m ∧ w.2.degree < w.1.degree ∧ w.1 ∣ N n K w.2 := by
  rw [dtotal,mem_biUnion]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨hm,hr,hl,hv⟩ := mem_dl.mp h
    have := mem_range.mp hj
    exact ⟨hm,by omega,by omega,hl,hv⟩
  · rintro ⟨hm,hp,hr,hl,hv⟩
    exact ⟨w.1.natDegree-1,mem_range.mpr (by omega),mem_dl.mpr ⟨hm,by omega,hl,hv⟩⟩

theorem dtotal_card (n m : ℕ) (K : F) :
    (dtotal n K m).card = ∑ j ∈ range m, amount (2*n) K 0 (j+1) := by
  unfold dtotal
  simp_rw [←dlayer_card n]
  apply card_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hv hw =>
    hij (Nat.succ.inj ((mem_dl.mp hv).2.1.symm.trans (mem_dl.mp hw).2.1))

def pool (n : ℕ) (K : F) := dtotal n K (n-1)
def safe (n : ℕ) (K : F) := (pool n K).filter fun (w : F[X] × F[X]) =>
  w.1.natDegree=n-1 ∧ LUShift.Free w.1 w.2 (n-1)

theorem mem_pool : w ∈ pool n K ↔ Reduced n K w.1 w.2 := by
  rw [pool,mem_dt]
  exact ⟨fun ⟨hm,hp,hr,hl,hv⟩ => ⟨hm,hp,by omega,hl,hv⟩,
    fun h => ⟨h.monic,h.pos,by have := h.small;omega,h.low,h.divides⟩⟩

theorem count_safe (hn : 2 ≤ n) (hk : K ≠ 0) :
    (pool n K).card ≤ (safe n K).card + n*(dtotal n K (n-2)).card := by
  let S := pool n K
  let f := shift n K
  let B (j : ℕ) := S.filter fun w => (f^[j] w).1.natDegree ≠ n-1
  have he : (S : Set (F[X] × F[X])) = {s | Reduced n K s.1 s.2} := Set.ext fun _ => mem_pool
  obtain ⟨hi,hm⟩ := permutes n K hk
  rw [←he] at hi hm
  have hB : B 0 = dtotal n K (n-2) := by
    ext w
    change w ∈ ((dtotal n K (n-1)).filter (fun v => v.1.natDegree ≠ n-1)) ↔ _
    rw [mem_filter,mem_dt,mem_dt]
    constructor
    · rintro ⟨⟨h1,h2,h3,h4,h5⟩,h6⟩;exact ⟨h1,h2,by omega,h4,h5⟩
    · rintro ⟨h1,h2,h3,h4,h5⟩;exact ⟨⟨h1,h2,by omega,h4,h5⟩,by omega⟩
  have hb (j : ℕ) : (B j).card ≤ (dtotal n K (n-2)).card := by
    rw [← hB]
    apply card_le_card_of_injOn (f^[j])
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm.iterate j hx,h⟩
    · exact (hi.iterate hm j).mono (filter_subset _ _)
  have hh : ((range n).biUnion B).card ≤ n*(dtotal n K (n-2)).card := by
    apply le_trans (card_biUnion_le ..)
    simpa using sum_le_sum (s:=range n) (fun j _ => hb j)
  have hsub : S ⊆ (safe n K ∪ (range n).biUnion B) := by
    intro w hw
    by_cases h : w ∈ (range n).biUnion B
    · exact mem_union_right _ h
    have hg (j : ℕ) (hj : j < n) : (f^[j] w).1.natDegree = n-1 := by
      by_contra hp
      exact h (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨hw,hp⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hw,hg 0 (by omega),fun a b ha =>
      partR hk a b ha (by omega) (mem_pool.mp hw) (fun j hj => hg j (by omega))⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hh _))


abbrev Point (F : Type) [Field F] := F × (Σ _ : F, Σ _ : F[X] × F[X], F × F)

def space (F : Type) [Field F] [Fintype F] (n : ℕ) (all : Bool) : Finset (Point F) :=
  (univ.erase 0) ×ˢ ((univ.erase 0).sigma fun K =>
    (if all then pool n K else safe n K).sigma fun w =>
      if all then pairs n K w else goodPairs n K w)

def pop (F : Type) [Field F] [Fintype F] (n r : ℕ) :=
  ∑ K ∈ univ.erase (0:F), (dtotal n K r).card

theorem pop_succ (F : Type) [Field F] [Fintype F] (n r : ℕ) :
    pop F n (r+1) = pop F n r + population F (2*n) 0 (r+1) := by
  unfold pop population
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro K _
  rw [dtotal_card,dtotal_card,sum_range_succ]

theorem pop_bound (hn : 2 ≤ n) (hq : 2*n ≤ Nat.card F) (hr : r < n)
    (h : ∀ j, 0 < j → j ≤ 2*n →
      Nat.dist (population F (2*n) 0 j) (Nat.card F^(j+1)) ≤ a*(2*n)*Nat.card F^j) :
    pop F n r ≤ 2*(a+1)*Nat.card F^(r+1) := by
  have hq' : 2 ≤ Nat.card F := Finite.one_lt_card
  induction r with
  | zero => simp [pop,dtotal]
  | succ r ih =>
    rw [pop_succ,pow_succ _ (r+1)]
    have hb := h (r+1) (by omega) (by omega)
    have he : population F (2*n) 0 (r+1) ≤ (a+1)*Nat.card F^(r+1)*Nat.card F := by
      have hh := (Nat.dist_tri_left' (population F (2*n) 0 (r+1)) (Nat.card F^(r+1+1))).trans (Nat.add_le_add_right hb _)
      apply hh.trans
      rw [pow_succ _ (r+1)]
      have k := Nat.mul_le_mul_right (Nat.card F^(r+1)) (Nat.mul_le_mul_left a hq)
      linarith only [k]
    apply (Nat.add_le_add (ih (by omega)) he).trans
    have hh := Nat.mul_le_mul_left ((a+1)*Nat.card F^(r+1)) hq'
    linarith only [hh]

theorem space_all (F : Type) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) :
    (space F n true).card ≤ (Nat.card F-1)*(Nat.card F * pop F n (n-1)) := by
  simp only [space,if_true,card_product,card_sigma,card_erase_of_mem (mem_univ _),
    card_univ,←Nat.card_eq_fintype_card]
  apply Nat.mul_le_mul_left
  rw [pop,mul_sum]
  apply sum_le_sum
  intro K hK
  have he (w) (hw : w ∈ pool n K) : (pairs n K w).card ≤ Nat.card F := by
    have hm := (mem_pool.mp hw).monic
    rw [Nat.card_eq_fintype_card,←card_univ]
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ _ => mem_univ _
    · exact (pairs_inj (by omega) (mem_erase.mp hK).1 hm).1
  apply (sum_le_sum he).trans
  simp [pool,mul_comm]

theorem space_good (h2 : (2:F) ≠ 0) (hn : 2 ≤ n) :
    (Nat.card F-1)*(Nat.card F * pop F n (n-1)) ≤ (space F n false).card +
    (Nat.card F-1)*(5*n*pop F n (n-1)+Nat.card F*(n*pop F n (n-2))) := by
  have h (K) (hK : K ∈ univ.erase (0:F)) :
      Nat.card F * (pool n K).card ≤ (∑ w ∈ safe n K, (goodPairs n K w).card) +
        (5*n*(pool n K).card + Nat.card F*(n*(dtotal n K (n-2)).card)) := by
    have hk := (mem_erase.mp hK).1
    have hl (w) (hw : w ∈ safe n K) :
        Nat.card F ≤ (goodPairs n K w).card + 5*n := by
      obtain ⟨he,hd,hf⟩ := mem_filter.mp hw
      have hs := mem_pool.mp he
      exact good_low h2 (by omega) hk hs hd hf
    have hi := sum_le_sum hl
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hi
    have hc : (safe n K).card ≤ (pool n K).card := card_le_card (filter_subset _ _)
    linarith only [hi,Nat.mul_le_mul_left (5*n) hc,
      Nat.mul_le_mul_left (Nat.card F) (count_safe hn hk)]
  have hh := sum_le_sum h
  simp only [sum_add_distrib,←mul_sum] at hh
  simp only [space,reduceCtorEq,if_false,card_product,card_sigma,card_erase_of_mem (mem_univ _),
    card_univ,←Nat.card_eq_fintype_card]
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ hh

theorem numeric {q n a B N C : ℕ} (hn : 2 ≤ n) (hq : 2*n ≤ q)
    (ht : Nat.dist C (q^n) ≤ a*(2*n)*q^(n-1)) (hb : B ≤ 2*(a+1)*q^(n-1))
    (hu : N ≤ (q-1)*(q*(B+C))) (hl : (q-1)*(q*(B+C)) ≤
        N+(q-1)*(5*n*(B+C)+q*(n*B))) :
    Nat.dist N (q^(n+2)) ≤ (20*(a+1))*(2*n)*q^(n+1) := by
  have e : q^n = q^(n-1)*q := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have h1 : B+C ≤ 2*(a+1)*q^n := by
    have ht' := (Nat.dist_tri_left' C (q^n)).trans (Nat.add_le_add_right ht _)
    have h2 := Nat.mul_le_mul_right (q^(n-1)) (Nat.mul_le_mul_left a hq)
    have h3 := Nat.mul_le_mul_left ((a+1)*q^(n-1)) (by omega : 2 ≤ q)
    rw [e] at ht' ⊢
    linarith only [h2,h3,ht',hb]
  have h2 : Nat.dist (B+C) (q^n) ≤ 4*(a+1)*n*q^(n-1) := by
    have hl' : Nat.dist (B+C) C = B := by simp [Nat.dist]
    apply (Nat.dist.triangle_inequality _ C _).trans
    rw [hl']
    linarith only [ht,hb,Nat.mul_le_mul_left ((a+1)*q^(n-1)) hn,
      show 0 ≤ n*q^(n-1) by omega]
  have h3 : Nat.dist N ((q-1)*(q*(B+C))) ≤ q*(5*n*(B+C)+q*(n*B)) := by
    have h' := hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : q-1 ≤ q)) _)
    unfold Nat.dist;omega
  have h4 : Nat.dist ((q-1)*(q*(B+C))) ((q-1)*(q*q^n)) ≤ q*(q*(4*(a+1)*n*q^(n-1))) := by
    rw [Nat.dist_mul_left,Nat.dist_mul_left]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h2)
  have h5 : Nat.dist ((q-1)*(q*q^n)) (q^(n+2)) = q^(n+1) := by
    rw [pow_succ' q (n+1),pow_succ' q n,Nat.dist_mul_right,Nat.dist_eq_sub_of_le (by omega),
      show q-(q-1)=1 by omega,one_mul]
  apply ((Nat.dist.triangle_inequality N ((q-1)*(q*(B+C))) _).trans
    (Nat.add_le_add h3 ((Nat.dist.triangle_inequality _ ((q-1)*(q*q^n)) (q^(n+2))).trans
      (Nat.add_le_add h4 h5.le)))).trans
  rw [pow_succ,e]
  rw [e] at h1
  linarith only [Nat.mul_le_mul_left (q*(5*n)) h1,Nat.mul_le_mul_left (q*q*n) hb,
    Nat.mul_le_mul_right (q^(n-1)*q*q) hn,show 0 ≤ a*n*q^(n-1)*q*q by omega,
    show 0 ≤ n*q^(n-1)*q*q by omega,show 0 ≤ q^(n-1)*q*q by omega]


end
end LURed

theorem lu_edge_lift_space_bounds {F : Type} [Field F] [Fintype F] {n : ℕ}
    (h2 : (2:F) ≠ 0) (hn : 2 ≤ n) :
    let M := (Nat.card F-1)*(Nat.card F * LURed.pop F n (n-1))
    (LURed.space F n true).card ≤ M ∧ M ≤ (LURed.space F n false).card +
      (Nat.card F-1)*(5*n*LURed.pop F n (n-1)+Nat.card F*(n*LURed.pop F n (n-2))) := by
  exact ⟨LURed.space_all F n hn,LURed.space_good h2 hn⟩
