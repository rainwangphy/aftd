import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileSplit
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1FiniteSharedSampling
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileScale
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRestartBound
import AFTD.Kb.GameTheoryEconomics.RankingKendallTau
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery

/-!
# ordinal_ef1_profile_shared_upper

Topic: fair_division   Node: e41587404183

Provenance: helper lemma. OP-4471, IN-2772. Helper for op_4471_simultaneous_recourse_tradeoff. Uses the common-ranking sampler for OP-4259 and the inversion repair suggested in the OP-4259 technique note of 2026-12-24. The owner-change metric is from arXiv:2612.18859 §2.

For every even number m of goods and every positive integer L, some lottery rule has a single finite shared sampler with expected distance at most eight times the profile scale for every disagreement and edit budget.
-/

open Finset
set_option maxHeartbeats 800000
namespace SharedRankRepair
open BatchRestart
open scoped Fin.CommRing
variable {m L K h : ℕ} [NeZero L]

def incident (π σ : Perm m) : Finset (Fin m) :=
  let E := univ.filter (fun p : Fin m × Fin m =>
    π.symm p.1 < π.symm p.2 ∧ σ.symm p.2 < σ.symm p.1)
  E.image Prod.fst ∪ E.image Prod.snd

lemma incident_card (π σ : Perm m) : (incident π σ).card ≤ 2 * ranking_kendall_tau π σ := by
  unfold incident ranking_kendall_tau
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma fixed {π σ : Perm m} {x : Fin m} (hx : x ∉ incident π σ) :
    π.symm x = σ.symm x := by
  have rank (ρ : Perm m) :
      (univ.filter fun y => ρ.symm y < ρ.symm x).card = (ρ.symm x).val := by
    rw [← Fin.card_Iio, ← card_image_of_injective (Iio (ρ.symm x)) ρ.injective]
    congr 1
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_Iio]
    exact ⟨fun h => ⟨_, h, ρ.apply_symm_apply y⟩, by rintro ⟨z,hz,rfl⟩; simpa⟩
  apply Fin.ext
  rw [← rank π, ← rank σ]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro a
    by_contra! b
    have c := lt_of_le_of_ne b (fun e => a.ne (congrArg π.symm (σ.symm.injective e).symm))
    exact hx (mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_univ _,a,c⟩,rfl⟩))
  · intro a
    by_contra! b
    have c := lt_of_le_of_ne b (fun e => a.ne (congrArg σ.symm (π.symm.injective e).symm))
    exact hx (mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,c,a⟩,rfl⟩))

-- Repaint precisely the first-order pairs touched by an inversion.
def spread (π σ : Perm m) : Finset (Fin m) :=
  (incident π σ).biUnion fun y => univ.filter fun x => pos π x / 2 = pos π y / 2

lemma spread_card (π σ : Perm m) : (spread π σ).card ≤ 4 * ranking_kendall_tau π σ := by
  have small (y : Fin m) : (univ.filter fun x => pos π x / 2 = pos π y / 2).card ≤ 2 := by
    suffices h : (univ.filter fun x => pos π x / 2 = pos π y / 2).card ≤ (range 2).card by simpa using h
    apply card_le_card_of_injOn (fun x => pos π x % 2)
    · intro x _
      exact mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2))
    · intro x hx z hz e
      change pos π x % 2 = pos π z % 2 at e
      have a := (mem_filter.mp hx).2
      have b := (mem_filter.mp hz).2
      exact unique π (by omega)
  unfold spread
  refine card_biUnion_le.trans ((sum_le_sum (fun y _ => small y)).trans ?_)
  rw [sum_const,smul_eq_mul]
  have := incident_card π σ
  omega

lemma same {π σ : Perm m} {x y : Fin m} (e : pos π x / 2 = pos π y / 2) :
    x ∈ spread π σ ↔ y ∈ spread π σ := by simp [spread,e]

lemma agree {π σ : Perm m} {x : Fin m} (hx : x ∉ spread π σ) :
    π.symm x = σ.symm x :=
  fixed (fun h => hx (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))

lemma aligned {π σ : Perm m} {i j : Fin m} (e : i.val / 2 = j.val / 2)
    (hx : σ i ∉ spread π σ) : π i = σ i ∧ π j = σ j := by
  have test (u : Fin m) (hu : π u ∉ spread π σ) : π u = σ u := by
    have eq := agree hu
    simpa using congrArg σ eq.symm
  have a : π i = σ i := by simpa using congrArg π (agree hx).symm
  rw [← a] at hx
  exact ⟨a,test j fun bad => hx ((same (by simpa using e.symm :
    pos π (π j) / 2 = pos π (π i) / 2)).mp bad)⟩

def paint (π σ : Perm m) (a : Word m) (p : Seed m L) (x : Fin m) : Fin 2 :=
  if x ∈ spread π σ then a x + p.2 else draw π p x

lemma first_order (π σ : Perm m) (a : Word m) (p : Seed m L)
    (i : ℕ) (hi : 2*i+1 < m)
    (ha : a (π ⟨2*i,by omega⟩) ≠ a (π ⟨2*i+1,hi⟩)) :
    paint π σ a p (π ⟨2*i,by omega⟩) ≠ paint π σ a p (π ⟨2*i+1,hi⟩) := by
  have eq : (π ⟨2*i,by omega⟩) ∈ spread π σ ↔ (π ⟨2*i+1,hi⟩) ∈ spread π σ :=
    same (by simp only [pos_π]; omega)
  unfold paint
  rw [if_congr eq rfl rfl]
  split
  · simpa using ha
  · exact BatchRestart.split π p.1 p.2 i hi

lemma second_order (π σ : Perm m) (a : Word m) (p : Seed m L)
    (i : ℕ) (hi : 2*i+1 < m)
    (ha : a (π ⟨2*i,by omega⟩) ≠ a (π ⟨2*i+1,hi⟩))
    (hb : a (σ ⟨2*i,by omega⟩) ≠ a (σ ⟨2*i+1,hi⟩)) :
    paint π σ a p (σ ⟨2*i,by omega⟩) ≠ paint π σ a p (σ ⟨2*i+1,hi⟩) := by
  let j : Fin m := ⟨2*i,by omega⟩
  let k : Fin m := ⟨2*i+1,hi⟩
  have e : j.val / 2 = k.val / 2 := by dsimp [j,k]; omega
  have good (u : π j = σ j) (v : π k = σ k) :
      paint π σ a p (σ j) ≠ paint π σ a p (σ k) := by
    rw [← u, ← v]
    exact first_order π σ a p i hi ha
  by_cases x : σ j ∈ spread π σ
  · by_cases y : σ k ∈ spread π σ
    · change paint π σ a p (σ j) ≠ paint π σ a p (σ k)
      simp only [paint,if_pos x,if_pos y,ne_eq,add_left_inj]
      exact hb
    exact good (aligned e.symm y).2 (aligned e.symm y).1
  exact good (aligned e x).1 (aligned e x).2

lemma edits (π σ : Perm m) (a : Word m) (p : Seed m L) :
    allocation_dist (paint π σ a p) (draw π p) ≤ 4 * ranking_kendall_tau π σ := by
  apply le_trans _ (spread_card π σ)
  unfold allocation_dist hammingDist
  apply card_le_card
  intro x hx
  by_contra h
  exact (mem_filter.mp hx).2 (by simp [paint,h])


noncomputable def mass (L : ℕ) [NeZero L] (π σ : Perm m) (a b : Word m) :=
  avg fun p : Seed m L => if paint π σ a p = b then 1 else 0

lemma valid (π σ : Perm m) (a : Word m)
    (ha : ∀ (i : ℕ) (hi : 2*i+1 < m), a (π ⟨2*i,by omega⟩) ≠ a (π ⟨2*i+1,hi⟩))
    (hb : ∀ (i : ℕ) (hi : 2*i+1 < m), a (σ ⟨2*i,by omega⟩) ≠ a (σ ⟨2*i+1,hi⟩)) :
    ordinal_ef1_profile_lottery π σ (mass L π σ a) := by
  have prob : mass L π σ a ∈ stdSimplex ℝ _ := by
    refine ⟨fun b => ?_,?_⟩
    · unfold mass avg
      positivity
    · unfold mass avg
      rw [←sum_div,sum_comm]
      simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact div_self card_pos.ne'
  have fair : is_equal_marginal_lottery (mass L π σ a) := by
    intro g i
    have t (s : Tag m L) : (∑ v : Fin 2, if paint π σ a (s,v) g = i then (1:ℝ) else 0) = 1 := by
      have one (r : Fin 2) : (∑ v : Fin 2, if r + v = i then (1:ℝ) else 0) = 1 := by
        have iff (v) : r + v = i ↔ i - r = v := (sub_eq_iff_eq_add'.trans eq_comm).symm
        simp [iff]
      by_cases h : g ∈ spread π σ
      · simpa only [paint,if_pos h] using one (a g)
      simp only [paint,if_neg h,draw,alloc]
      exact one _
    rw [←sum_filter]
    unfold mass avg
    rw [←sum_div,sum_comm]
    simp only [sum_ite_eq,mem_filter,mem_univ,true_and,Fintype.sum_prod_type,t,
      sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat]
    have ht : (0:ℝ) < Fintype.card (Tag m L) := by exact_mod_cast Fintype.card_pos
    field_simp
  have support (b : Word m) (hb : 0 < mass L π σ a b) : ∃ p : Seed m L, paint π σ a p = b := by
    by_contra! bad
    simp [mass,avg,bad] at hb
  refine ⟨⟨prob,fair,?_⟩,⟨prob,fair,?_⟩⟩
  · intro b pb i hi
    obtain ⟨p,rfl⟩ := support b pb
    exact first_order π σ a p i hi (ha i hi)
  · intro b pb i hi
    obtain ⟨p,rfl⟩ := support b pb
    exact second_order π σ a p i hi (ha i hi) (hb i hi)

lemma cost {π σ ρ τ : Perm m} (e : ordinal_ef1_profile_edge K h π σ ρ τ) (a b : Word m) :
    (avg fun p : Seed m L => (allocation_dist (paint π σ a p) (paint ρ τ b p) : ℝ)) ≤
      8 * ordinal_ef1_profile_scale m L K h := by
  have step (p : Seed m L) : allocation_dist (paint π σ a p) (paint ρ τ b p) ≤
      8*K + allocation_dist (draw π p) (draw ρ p) := by
    have x := edits π σ a p
    have y := edits ρ τ b p
    have j := e.1
    have k := e.2.1
    unfold allocation_dist at *
    have t := hammingDist_triangle (paint π σ a p) (draw π p) (paint ρ τ b p)
    have u := hammingDist_triangle (draw π p) (draw ρ p) (paint ρ τ b p)
    rw [hammingDist_comm (draw ρ p) (paint ρ τ b p)] at u
    omega
  have orig : (avg fun p : Seed m L => (allocation_dist (draw π p) (draw ρ p) : ℝ)) ≤
      bound m h L := by
    unfold avg
    rw [div_le_iff₀ card_pos,Fintype.sum_prod_type,sum_comm]
    apply le_trans (sum_le_sum (s:=univ) (fun v _ => sum_cost (L:=L) e.2.2.1 v))
    simp [Fintype.card_prod,Seed]
    linarith
  have constant (x : ℝ) : (avg fun _ : Seed m L => x) = x := by
    simp only [avg,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ card_pos.ne'
  unfold ordinal_ef1_profile_scale
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  apply le_min
  · apply le_trans _ (show (m:ℝ) ≤ 8*m by linarith [Nat.cast_nonneg (α:=ℝ) m])
    rw [← constant (m:ℝ)]
    unfold avg
    apply div_le_div_of_nonneg_right _ card_pos.le
    apply sum_le_sum
    intro p _
    exact_mod_cast (show allocation_dist (paint π σ a p) (paint ρ τ b p) ≤ m from
      hammingDist_le_card_fintype.trans_eq (Fintype.card_fin _))
  · calc
      _ ≤ avg (fun p : Seed m L => 8*(K:ℝ) + allocation_dist (draw π p) (draw ρ p)) := by
        apply div_le_div_of_nonneg_right _ card_pos.le
        exact sum_le_sum fun p _ => by exact_mod_cast step p
      _ = 8*(K:ℝ) + avg (fun p : Seed m L => (allocation_dist (draw π p) (draw ρ p) : ℝ)) := by
        have c := constant (8*(K:ℝ))
        unfold avg at *
        rw [sum_add_distrib,add_div,c]
      _ ≤ _ := by
        unfold bound at orig
        linarith [show (0:ℝ) ≤ m/(L:ℝ) by positivity,
          show (0:ℝ) ≤ (h:ℝ)*L by positivity, Nat.cast_nonneg (α:=ℝ) h]

end SharedRankRepair

theorem ordinal_ef1_profile_shared_upper {m L : ℕ} (he : Even m) (hl : 1 ≤ L) :
    ∃ μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ,
      ordinal_ef1_finite_shared_sampling
        (fun K h => 8 * ordinal_ef1_profile_scale m L K h) μ := by
  classical
  let : NeZero L := ⟨by omega⟩
  choose a ha hb using ordinal_ef1_profile_split he
  let n := Fintype.card (BatchRestart.Seed m L)
  let e := (Fintype.equivFin (BatchRestart.Seed m L)).symm
  have hn : (0:ℝ) < n := BatchRestart.card_pos
  refine ⟨fun π σ => SharedRankRepair.mass L π σ (a π σ),
    fun π σ => SharedRankRepair.valid π σ _ (ha π σ) (hb π σ),
    n, fun _ => 1 / (n:ℝ), fun π σ s => SharedRankRepair.paint π σ (a π σ) (e s), ?_, ?_, ?_⟩
  · refine ⟨fun _ => by positivity, ?_⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · intro π σ b
    simp only [SharedRankRepair.mass,BatchRestart.avg,sum_div]
    refine Fintype.sum_equiv e _ _ (fun s => ?_)
    simp [n,ite_div]
  · intro K h _ π σ ρ τ hedge
    apply le_trans _ (SharedRankRepair.cost (L:=L) hedge (a π σ) (a ρ τ))
    apply le_of_eq
    unfold BatchRestart.avg
    rw [sum_div]
    refine Fintype.sum_equiv e _ _ (fun s => ?_)
    simp [n,div_eq_mul_inv,mul_comm]
