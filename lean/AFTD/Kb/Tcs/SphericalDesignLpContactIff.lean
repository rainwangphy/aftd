import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpDualBound

/-!
# spherical_design_lp_contact_iff

Topic: combinatorics   Node: d3562262bd2a

Provenance: helper lemma. Helper for OP-4252. OP-4252, the proposed subthreshold extension of Hexagon 2612.00434v1, Theorem 1. The preprint gives Fisher optimality for d at least n²+2. The proportional-strength regime of arXiv:2612.00830 differs from the transition here.

For d ≥ 2 a feasible finite test of degree at most m attains the unrestricted optimum at strength p if and only if a finite probability rule on the endpoint one and its zeros in [-1,1] has endpoint mass times the objective equal to one, nonnegative moments at every positive degree and vanishing moments through p and wherever a positive-degree test coefficient is nonzero.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace DesignContact

lemma collect (T : Set ℝ) [Fintype T] {ι : Type} (s : Finset ι)
    (w z : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ w i ∧ z i ∈ T) (hs : ∑ i ∈ s, w i = 1) :
    ∃ v : T → ℝ, v ∈ Set.Icc 0 1 ∧ ∀ g : ℝ → ℝ,
      (∑ x : T, v x * g x) = ∑ i ∈ s, w i * g (z i) := by
  classical
  let v (x : T) := ∑ i ∈ s, if z i = x.val then w i else 0
  have non (x : T) : 0 ≤ v x := by
    apply sum_nonneg
    intro i hi
    split
    · exact (hp i hi).1
    · exact le_rfl
  have eq (g : ℝ → ℝ) : (∑ x : T, v x * g x) = ∑ i ∈ s, w i * g (z i) := by
    simp only [v,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    let x : T := ⟨z i,(hp i hi).2⟩
    rw [sum_eq_single x]
    · simp [x]
    · intro y _ hy
      rw [if_neg (show z i ≠ y.val from fun h => hy (Subtype.ext h.symm)),zero_mul]
    · simp
  refine ⟨v,⟨non,?_⟩,eq⟩
  intro x
  have h : ∑ y : T, v y = 1 := by simpa [hs] using eq (fun _ => 1)
  exact (single_le_sum (f:=v) (fun i _ => non i) (mem_univ x)).trans h.le

lemma fixed (T : Type) [Fintype T] (d p m : ℕ) (f : ℕ → ℝ) (z : T → ℝ) (b : ℝ)
    (h : ∀ r : ℕ, ∃ v : T → ℝ, v ∈ Set.Icc 0 1 ∧ (∑ i, v i) = 1 ∧
      (∑ i, if z i = 1 then v i else 0)*b = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ r →
        let u := ∑ i, v i * spherical_zonal_term d k (z i)
        0 ≤ u ∧ (k ≤ p ∨ (k ≤ m ∧ f k ≠ 0) → u = 0)) :
    ∃ v : T → ℝ, v ∈ Set.Icc 0 1 ∧ (∑ i, v i) = 1 ∧
      (∑ i, if z i = 1 then v i else 0)*b = 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        let u := ∑ i, v i * spherical_zonal_term d k (z i)
        0 ≤ u ∧ (k ≤ p ∨ (k ≤ m ∧ f k ≠ 0) → u = 0) := by
  choose v vb vs ve vm using h
  obtain ⟨w,wb,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq vb
  have cv (i : T) : Tendsto (fun j => v (φ j) i) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp lim i
  refine ⟨w,wb,?_,?_,?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => cv i)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (vs (φ j)).symm))
  · have cm (i : T) : Tendsto (fun j => if z i = 1 then v (φ j) i else 0) atTop
        (𝓝 (if z i = 1 then w i else 0)) := by
      by_cases e : z i = 1
      · simpa only [if_pos e] using cv i
      · simp only [if_neg e]
        exact tendsto_const_nhds
    exact tendsto_nhds_unique ((tendsto_finsetSum univ fun i _ => cm i).mul_const b)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (ve (φ j)).symm))
  intro k hk
  have c := tendsto_finsetSum univ fun i _ => (cv i).mul_const (spherical_zonal_term d k (z i))
  have high : ∀ᶠ j in atTop, k ≤ φ j := mono.tendsto_atTop.eventually (eventually_ge_atTop k)
  refine ⟨ge_of_tendsto c (high.mono fun j hj => (vm (φ j) k hk hj).1),?_⟩
  intro h
  exact tendsto_nhds_unique c
    (tendsto_const_nhds.congr' (high.mono fun j hj => ((vm (φ j) k hk hj).2 h).symm))

end DesignContact

theorem spherical_design_lp_contact_iff (d p m : ℕ) (hd : 2 ≤ d)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1) ↔
    ∃ (ι : Type) (s : Finset ι) (w z : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m f (z i) = 0)) ∧
      (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, if z i = 1 then w i else 0)*spherical_zonal_series d m f 1 = 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        let u := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
        0 ≤ u ∧ (k ≤ p ∨ (k ≤ m ∧ f k ≠ 0) → u = 0) := by
  classical
  constructor
  · intro opt
    let T := {z : ℝ | |z| ≤ 1 ∧ (z = 1 ∨ spherical_zonal_series d m f z = 0)}
    letI : Fintype T := (ZonalShift.finiteContacts d m hd f hf).fintype
    suffices ∃ w : T → ℝ, w ∈ Set.Icc 0 1 ∧ (∑ i, w i) = 1 ∧
        (∑ i, if i.val = 1 then w i else 0)*spherical_zonal_series d m f 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          let u := ∑ i, w i * spherical_zonal_term d k i.val
          0 ≤ u ∧ (k ≤ p ∨ (k ≤ m ∧ f k ≠ 0) → u = 0) by
      obtain ⟨w,hw,h⟩ := this
      exact ⟨T,univ,w,Subtype.val,fun x _ => ⟨hw.1 x,x.property⟩,h⟩
    apply DesignContact.fixed T d p m f Subtype.val
    intro r
    let M := max m r
    let g (k : ℕ) := if k ≤ m then f k else 0
    have eg : spherical_zonal_series d M g = spherical_zonal_series d m f :=
      funext (DesignMass.extend d m M (le_max_left _ _) f)
    have top (k : ℕ) (hk : p < k) (_ : k ≤ M) : g k ≤ 0 := by
      unfold g
      split
      · exact ht k hk (by assumption)
      · exact le_rfl
    obtain ⟨ι,s,w,z,pos,mass,mom,one⟩ := op4040_contact_quadrature d p M hd g
      (by simp [g,hf]) top (by rw [eg];exact hF)
      (by
        rw [eg]
        exact fun f' hf' ht' hF' => opt.2 ⟨M,f',hf',ht',hF',rfl⟩)
    rw [eg] at pos one
    obtain ⟨v,bnd,agg⟩ := DesignContact.collect T s w z pos mass
    refine ⟨v,bnd,by simpa [mass] using agg (fun _ => 1),?_,?_⟩
    · have e := agg (fun z => if z = 1 then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at e
      rw [e,one]
    intro k hk kr
    dsimp only
    rw [agg (spherical_zonal_term d k)]
    have t := mom k hk (kr.trans (le_max_right _ _))
    refine ⟨t.1,fun H => t.2 (H.imp_right ?_)⟩
    rintro ⟨km,h⟩
    simpa [g,km] using h
  · rintro ⟨ι,s,w,z,pos,mass,one,mom⟩
    refine ⟨⟨m,f,hf,ht,hF,rfl⟩,?_⟩
    intro y hy
    have v := spherical_design_lp_dual_bound d p hd s w z
      (fun i hi => ⟨(pos i hi).1,(pos i hi).2.1⟩) mass
      (fun k hk => ⟨(mom k hk).1,fun h => (mom k hk).2 (Or.inl h)⟩) y hy
    have nn : 0 ≤ ∑ i ∈ s, if z i = 1 then w i else 0 := by
      apply sum_nonneg
      intro i hi
      split
      · exact (pos i hi).1
      · exact le_rfl
    have pp := nn.lt_of_ne (fun e => by rw [←e,zero_mul] at one;exact zero_ne_one one)
    exact le_of_mul_le_mul_left (v.trans one.ge) pp
