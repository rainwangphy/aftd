import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainParityMomentUpdate
import AFTD.Kb.Physics.CradleCappedParityWeightSelection
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_moderate_parity_rounding

Topic: classical_mechanics   Node: f030edae60c8

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the slope and separation conditions on the reference. Truncating the movers by a lower frequency threshold preserves their consecutive gaps. Round on the current grid with the capped rows, then transfer their signed sums and the squared norms by the exact moment update.

Given reference frequencies f satisfying CradleLowPick.Ref with parameters s,G, n+1≤2^L≤2(n+1), let V be spectral data at Y² for increasing Y starting at zero with |RY−f|≤4, R>0. Fix c,t>0 with 10³⁶tG≥1. Fix parity P of sign σ, take J its low part f≤3n·100G/5 and S the positive labels of the opposite parity in that low band with f>T. Suppose RY=f on S. Assume Aᵢ=c V.p pᵢ(Y²) Dᵢ(Y²) starts at zero, has increments ≤10¹²/n and entries ≤10¹²/(j+nt) on J and absolute row sums ≤10⁶ on P minus J. There is an increasing grid Z from zero with |RZ−f|≤4, unchanged off S, with RZ congruent to the label modulo 2 on S. Symmetric data W on Z² with scaled endpoint product matched give relative squared norm change ≤96/G through half degree and absolute change ≤10⁵⁸/G of each pairing of pᵢ,Dᵢ of total degree at most n.
-/

open Finset Polynomial CradleScale CradleLowPick
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000

theorem spring_chain_moderate_parity_rounding {n L : ℕ}
    {f Y m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {G s t R c T σ : ℝ}
    (V : CradleCuts.Spectral (fun j => Y j^2) m k)
    (h : CradleLowPick.Ref f s G) (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    (pc : 0 < c) (pr : 0 < R) (pt : 0 < t) (tg : 1 ≤ 10^36*t*G)
    (y0 : Y 0=0) (my : StrictMono Y) (ss : σ^2=1)
    (w : CradleLowPick.Near f (fun j => R*Y j))
    (p D : Fin (n+1) → Polynomial ℝ) :
    let S := (CradleLowPick.movers f G σ).filter (fun i => T < f i)
    let P := CradleLowPick.fixed n σ
    let J := P.filter (fun j => f j ≤ 3*((n:ℝ)*100*G)/5)
    let A := fun i j => c*V.p j*(p i).eval (Y j^2)*(D i).eval (Y j^2)
    (∀ i ∈ S, R*Y i=f i) →
    (∀ j, A 0 j=0) →
    (∀ i : Fin n, ∀ j ∈ J, (n:ℝ)*|A i.succ j-A i.castSucc j| ≤ 10^12) →
    (∀ i, ∀ j ∈ J, ((j.val:ℝ)+n*t)*|A i j| ≤ 10^12) →
    (∀ i, ∑ j ∈ P \ J, |A i j| ≤ 10^6) →
    ∃ (Z M : Fin (n+1) → ℝ) (K : Fin n → ℝ)
      (W : CradleCuts.Spectral (fun i => Z i^2) M K) (d : ℝ),
      0 < d ∧ Z 0=0 ∧ StrictMono Z ∧ CradleLowPick.Near f (fun j => R*Z j) ∧
      (∀ i ∉ S, Z i=Y i) ∧ (∀ i ∈ S, ∃ r : ℤ, R*Z i=(i.val:ℝ)+2*(r:ℝ)) ∧
      (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      d*(W.p 0*CradleWave.P (fun j => Z j^2))=c*(V.p 0*CradleWave.P (fun j => Y j^2)) ∧
      (∀ g : Polynomial ℝ, 2*g.natDegree ≤ n →
        |d*CradleScale.E W.p (CradleScale.ev (fun j => Z j^2) g)-
          c*CradleScale.E V.p (CradleScale.ev (fun j => Y j^2) g)| ≤
          (96/G)*(c*CradleScale.E V.p (CradleScale.ev (fun j => Y j^2) g))) ∧
      ∀ i, (p i).natDegree+(D i).natDegree ≤ n →
        |CradleScale.proj (fun j => Z j^2) (fun j => d*W.p j) (p i) (D i) -
          CradleScale.proj (fun j => Y j^2) (fun j => c*V.p j) (p i) (D i)| ≤ 10^58/G := by
  intro S P J A fresh start step cap rest
  let u := fun j => R*Y j
  have sub : S ⊆ movers f G σ := filter_subset _ _
  have dis : Disjoint P S := (CradleLowPick.disjoint f G σ).mono_right sub
  have a (i j : Fin (n+1)) (ne : i ≠ j) : G ≤ G*|(i.val:ℝ)-j.val| :=
    le_mul_of_one_le_right (gp h).le (sep_one ne)
  have sm : StrictMono u := CradleLowPick.mono h w
  have u0 : u 0=0 := by simp [u,y0]
  have pos (i) : 0 ≤ u i := u0 ▸ sm.monotone (Fin.zero_le i)
  have sep (i) (hi : i ∈ S) (j) (ne : i ≠ j) : G ≤ |u i-u j| :=
    (a i j ne).trans (CradleLowPick.extend h w ((inm _ _ _ _).mp (sub hi)).2.2 ne)
  have dist (i) (hi : i ∈ J) (j) (_hj : j ∈ J) (ne : i ≠ j) : G ≤ |u i-u j| :=
    (a i j ne).trans (CradleLowPick.extend h w (mem_filter.mp hi).2 ne)
  have far (i) (hi : i ∈ P) (j) (hj : j ∈ S) : G ≤ |u i-u j| := by
    rw [abs_sub_comm]
    exact sep j hj i (fun e => disjoint_left.mp dis hi (e ▸ hj))
  have consec (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ij : i < j)
      (next : ∀ l ∈ S, i < l → j ≤ l) : u j-u i ≤ 10^8*G := by
    apply jumps h w σ i (sub hi) j (sub hj) ij
    intro l hl il
    have e := (CradleLowPick.mono h (self f)) il
    exact next l (mem_filter.mpr ⟨hl,((mem_filter.mp hi).2).trans e⟩) il
  obtain ⟨v,fix,rnd,short,bound,signed⟩ := cradle_capped_parity_weight_selection h.hn lo hi
    (fun i => (i.val:ℝ)) A start step cap rest (show J ⊆ P from filter_subset _ _)
    (by linarith only [h.pg]) pt tg pos sm (fun i hi j _ => sep i hi j) dist far consec
  let Z := fun j => v j/R
  have dil (j) : R*Z j=v j := mul_div_cancel₀ _ pr.ne'
  have same (j) (hj : j ∉ S) : Z j=Y j := by
    apply mul_left_cancel₀ pr.ne'
    exact (dil j).trans (fix j hj)
  have z0 : Z 0=0 := (same _ (by intro e;exact ((inm _ _ _ _).mp (sub e)).1 rfl)).trans y0
  have vz : Near f v := by
    intro i
    by_cases e : i ∈ S
    · rw [←fresh i e];exact short i
    rw [fix _ e];exact w i
  have mz : StrictMono Z := fun i j ij => (div_lt_div_iff_of_pos_right pr).mpr
    (CradleLowPick.mono h vz ij)
  have d : (fun j => R*Z j)=v := funext dil
  have b : ∀ j, |CradleSelect.adjust P S u (fun j => R*Z j) j| ≤ 96/G := by rw [d];exact bound
  obtain ⟨M,K,W,r,rr,mm,kk,scale,energy,mom⟩ := spring_chain_parity_moment_update h.hn
    V pc pr y0 z0 my mz ss (infix_set n σ) dis same b
  refine ⟨Z,M,K,W,r,rr,z0,mz,by rw [d];exact vz,same,fun i a => by rw [dil];exact rnd i a,
    mm,kk,scale,energy,fun i hi => ?_⟩
  rw [mom _ _ hi,d]
  exact signed i
