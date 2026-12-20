import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPovmZeroFreeUnitary
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitPovmSkewSupport
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.MatrixCoordinateCut
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.V

/-!
# qubit_povm_small_coherence_cut

Topic: quantum   Node: b5b19fed792a

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. The scalar compression threshold permits complete dephasing at n outcomes. The conjecture concerns the loss from imposing exact readout.

Let n be any natural number and c any real number. The following are equivalent. First, for every nonzero complex n by n matrix S with ordinary transpose equal to minus S, c is at most matrix_coordinate_cut_ratio S. Second, for every real ε > 0 there exists a real δ > 0 such that every n-outcome POVM E on complex n-space satisfying qubit_measurement_coherence E false < δ also satisfies (c − ε) times qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexInnerProductSpace ComplexOrder MatrixOrder
open Matrix Finset ReadCut Filter Topology
namespace ReadAround
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n : ℕ}

lemma compactPovm (n : ℕ) : IsCompact {E : Ops n | is_povm n E} := by
  apply (isCompact_closedBall (0 : Ops n) ‖(1 : Mat n)‖).of_isClosed_subset
  · unfold is_povm
    rw [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_eq (by fun_prop) continuous_const)
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const (continuous_apply i)
  intro E hE
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h : E i ≤ 1 := by
    rw [← hE.2]
    exact single_le_sum (fun j _ => (hE.1 j).nonneg) (mem_univ i)
  exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (hE.1 i).nonneg h

lemma rotate (U : Mat n) (h : Uᴴ * U = 1) (E : Ops n) (g : is_povm n E) :
    is_povm n (fun i => U * E i * Uᴴ) := by
  refine ⟨fun i => (g.1 i).mul_mul_conjTranspose_same U,?_⟩
  rw [← Matrix.sum_mul,← Matrix.mul_sum,g.2,Matrix.mul_one,mul_eq_one_comm.mp h]

lemma atZeroFree {c : ℝ}
    (hcut : ∀ S : Mat n, S ≠ 0 → Sᵀ = -S → c ≤ matrix_coordinate_cut_ratio S)
    {ε : ℝ} (hε : 0 < ε) (E : Ops n) (hE : is_povm n E)
    (h0 : qubit_measurement_coherence E false = 0) :
    ∀ᶠ F in 𝓝 E, is_povm n F →
      (c-ε) * qubit_measurement_coherence F false ≤ qubit_measurement_coherence F true := by
  obtain ⟨U,hU,g⟩ := qubit_povm_zero_free_unitary E hE h0
  let R : Ops n → Ops n := fun F i => U * F i * Uᴴ
  have hd : Continuous R := by unfold R;fun_prop
  have he : R E = SkewApprox.e := by
    ext i : 1
    simp only [R,g,SkewApprox.e,Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,
      mul_eq_one_comm.mp hU,Matrix.one_mul,Matrix.mul_one]
  have ht := hd.tendsto E
  rw [he] at ht
  filter_upwards [ht.eventually (qubit_povm_near_coordinate_lower hcut hε)] with F h hF
  have k := h (rotate U hU F hF)
  simpa only [R,qubit_measurement_coherence_unitary_conj U hU] using k

lemma posWitness (E : Ops n) (h : 0 < qubit_measurement_coherence E false) :
    ∃ Q : ReadCut.Code n, Q.Isometry ∧ 0 < ∑ i, Real.sqrt (Qᴴ * E i * Q).det.re := by
  by_contra! g
  apply h.not_ge
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨Q,hQ,_,rfl⟩
  exact g Q hQ

lemma uniform {c : ℝ}
    (hcut : ∀ S : Mat n, S ≠ 0 → Sᵀ = -S → c ≤ matrix_coordinate_cut_ratio S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Ops n, is_povm n E → qubit_measurement_coherence E false < δ →
      (c-ε) * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  let G := {t : ℝ × Ops n | is_povm n t.2 → qubit_measurement_coherence t.2 false < t.1 →
    (c-ε) * qubit_measurement_coherence t.2 false ≤ qubit_measurement_coherence t.2 true}
  have h : ({0} : Set ℝ) ×ˢ {E : Ops n | is_povm n E} ⊆ interior G := by
    rintro ⟨r,E⟩ ⟨(rfl : r = 0),hE⟩
    apply mem_interior_iff_mem_nhds.mpr
    rcases (qubit_measurement_coherence_nonneg E false).eq_or_lt with e|e
    · have f : Tendsto Prod.snd (𝓝 ((0:ℝ),E)) (𝓝 E) := continuous_snd.tendsto _
      filter_upwards [f.eventually (atZeroFree hcut hε E hE e.symm)] with t ht
      exact fun htE _ => ht htE
    obtain ⟨Q,hQ,h⟩ := posWitness E e
    have hc : Continuous (fun t : ℝ × Ops n => ∑ i, Real.sqrt (Qᴴ * t.2 i * Q).det.re) := by
      fun_prop
    filter_upwards [(isOpen_lt continuous_fst hc).eventually_mem
      (x:=((0:ℝ),E)) h] with t ht
    exact fun _ hk => ((ht.trans_le (valueLe _ false Q hQ (by simp))).not_ge hk.le).elim
  obtain ⟨W,V,wo,_,we,wk,sub⟩ :=
    generalized_tube_lemma isCompact_singleton (compactPovm n) isOpen_interior h
  obtain ⟨δ,g,hp⟩ := (((wo.eventually_mem (we rfl)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨δ,hp,fun E hE hsmall => ?_⟩
  have m : (δ,E) ∈ G := interior_subset (sub ⟨g,wk hE⟩)
  exact m hE hsmall
open SkewApprox

lemma smallCurve (S : Mat n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in 𝓝 (0:ℝ), qubit_measurement_coherence (effect (curve S s)) false < δ := by
  obtain ⟨a,hp,hs⟩ := exists_between hd
  let U := {t : Par n × ReadCut.Code n | |t.1.1| * score t.1 t.2 < a}
  have ho : IsOpen U := isOpen_lt ((continuous_fst.fst.abs).mul contScore) continuous_const
  have h : ({atZero S} : Set (Par n)) ×ˢ {Q : ReadCut.Code n | Q.Isometry} ⊆ U := by
    rintro ⟨p,Q⟩ ⟨(rfl : p = atZero S),_⟩
    simp [U,atZero,hp]
  obtain ⟨W,V,wo,_,we,wk,sub⟩ :=
    generalized_tube_lemma isCompact_singleton (framesCompact n) ho h
  have hw : curve S 0 ∈ W := by rw [curveZero];exact we rfl
  filter_upwards [(contCurve S).eventually (wo.eventually_mem hw)] with s g
  apply lt_of_le_of_lt _ hs
  refine Real.sSup_le ?_ hp.le
  rintro _ ⟨Q,hQ,_,rfl⟩
  rw [value]
  exact le_of_lt (sub (show (curve S s,Q) ∈ W ×ˢ V from ⟨g,wk hQ⟩))

lemma smallWitness (S : Mat n) (hs : Sᵀ = -S) {a δ : ℝ} (ha : 0 < a)
    (h : cuts S < a * ‖S‖) (hd : 0 < δ) :
    ∃ E : Ops n, is_povm n E ∧ qubit_measurement_coherence E false < δ ∧
      qubit_measurement_coherence E true < a * qubit_measurement_coherence E false := by
  obtain ⟨Q,hQ,hfree⟩ := SkewApprox.select S hs a ha h
  obtain ⟨b,hb,hb'⟩ := exists_between hfree
  have bpos : 0 < b := (mul_nonneg (by norm_num) (cuts_pos S)).trans_lt hb
  have z : ContinuousAt (fun s => (curve S s,Q)) 0 :=
    (contCurve S).prodMk_nhds continuousAt_const
  have v := (contScore (n:=n)).continuousAt.comp z
  change ContinuousAt (fun s => score (curve S s) Q) 0 at v
  have ct : ContinuousAt (fun s => a * score (curve S s) Q) 0 := continuousAt_const.mul v
  have big : ∀ᶠ s : ℝ in 𝓝 0, b < a * score (curve S s) Q :=
    ct.eventually (lt_mem_nhds (by simpa only [curveZero] using hb'))
  have detok : ∀ᶠ s : ℝ in 𝓝 0, (base S s).det ≠ 0 :=
    (contBase S).matrix_det.continuousAt.eventually_ne (by simp)
  have all := (smallCurve S hd).and ((nearby S b hb).and (big.and detok))
  obtain ⟨s,⟨d,u,t,w⟩,sp⟩ := ((all.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  let p := curve S s
  have hp : 0 < |p.1| := abs_pos.mpr (ne_of_gt (mul_pos (by norm_num) (show 0<s from sp)))
  refine ⟨effect p,povmCurve S s w,d,?_⟩
  apply (readLe p b bpos.le u).trans_lt
  exact (mul_lt_mul_of_pos_left t hp).trans_le (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (freeLe p Q hQ) ha.le)

end
end ReadAround
open ReadAround

theorem qubit_povm_small_coherence_cut {n : ℕ} (c : ℝ) :
    (∀ S : Matrix (Fin n) (Fin n) ℂ, S ≠ 0 → S.transpose = -S →
      c ≤ matrix_coordinate_cut_ratio S) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Fin n → Matrix (Fin n) (Fin n) ℂ,
        is_povm n E → qubit_measurement_coherence E false < δ →
        (c - ε) * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  constructor
  · exact fun h ε hε => ReadAround.uniform h hε
  intro h S hn hs
  by_contra! hx
  obtain ⟨a,ha,hc⟩ := exists_between hx
  have h0 : 0 ≤ matrix_coordinate_cut_ratio S :=
    div_nonneg (SkewApprox.cuts_pos S) (norm_nonneg S)
  have g : SkewApprox.cuts S < a * ‖S‖ := (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp ha
  obtain ⟨δ,hd,w⟩ := h (c-a) (sub_pos.mpr hc)
  obtain ⟨E,hE,f,r⟩ := ReadAround.smallWitness S hs (h0.trans_lt ha) g hd
  have m := w E hE f
  rw [sub_sub_cancel] at m
  exact r.not_ge m
