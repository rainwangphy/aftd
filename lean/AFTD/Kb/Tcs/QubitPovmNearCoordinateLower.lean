import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPovmSkewSupport
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.MatrixCoordinateCut
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Code

/-!
# qubit_povm_near_coordinate_lower

Topic: quantum   Node: 474102470937

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

For every dimension and any real common lower bound c for the coordinate cut ratios of nonzero skew-symmetric complex matrices in that dimension, every positive epsilon admits a neighborhood of the coordinate projective measurement in which all POVMs satisfy (c minus epsilon) times free coherence at most readable coherence.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexInnerProductSpace ComplexOrder MatrixOrder
open Matrix Finset ReadCut Filter Topology
namespace ReadAround
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n : ℕ}

lemma implicitLocal {P D : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    (f : P × D → D) (a : P) (hf : ContDiff ℂ 1 f)
    (h : ∀ y, f (a,y) = y) {U : Set D} (hu : U ∈ 𝓝 (0 : D)) :
    ∀ᶠ p in 𝓝 a, ∃ z ∈ U, f (p,z) = 0 := by
  let F : P × D → P × D := fun t => (t.1,f t)
  have cd : ContDiff ℂ 1 F := contDiff_fst.prodMk hf
  let L := fderiv ℂ F (a,0)
  have fd : HasStrictFDerivAt F L (a,0) := cd.hasStrictFDerivAt (by decide)
  have h1 (p : P × D) : (L p).1 = p.1 := by
    have k := fd.hasFDerivAt.fst.unique (hasFDerivAt_fst (𝕜:=ℂ) (p:=(a,(0:D))))
    exact DFunLike.congr_fun k p
  have h2 (z : D) : L (0,z) = (0,z) := by
    have c := (hasFDerivAt_const (𝕜:=ℂ) a (0:D)).prodMk (hasFDerivAt_id (𝕜:=ℂ) (0:D))
    have g : F ∘ Prod.mk a = (Prod.mk a : D → P × D) := by
      ext y <;> simp [F,h]
    have e := fd.hasFDerivAt.comp (0:D) c
    rw [g] at e
    exact DFunLike.congr_fun (e.unique c) z
  have onto : L.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨p,y⟩
    refine ⟨(p,0)+(0,y-(L (p,0)).2),?_⟩
    change L _ = _
    rw [map_add,h2]
    ext <;> simp [h1]
  have ev : ∀ᶠ y in 𝓝 (a,(0:D)), ∃ z ∈ U, f (y.1,z) = y.2 := by
    rw [show (a,(0:D)) = F (a,0) by simp [F,h],← fd.map_nhds_eq_of_surj onto]
    apply eventually_map.mpr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hu] with y hy
    exact ⟨y.2,hy,rfl⟩
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ev

def bf (M : Mat n) (u v : ReadCut.V n) := ∑ j, ∑ k, u j * M j k * v k

lemma bfFrame (M : Mat n) (u v : ReadCut.V n) :
    ((frame u v)ᴴ * M * frame u v) 0 1 = bf M u v := by
  simp only [bf,Matrix.mul_apply,conjTranspose_apply,frame,Matrix.of_apply,
    Complex.star_def,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def entryLin (j k : Fin n) : Mat n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun M => M j k, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : Mat n →ₗ[ℂ] ℂ)

def xs (u v : ReadCut.V n) (z : W n) : ReadCut.V n :=
  WithLp.toLp 2 (fun i => if u i = 0 then z i / v i else u i)
def ys (u v : ReadCut.V n) (z : W n) : ReadCut.V n :=
  WithLp.toLp 2 (fun i => if u i = 0 then v i else z i / u i)
lemma localFull (u v : ReadCut.V n)
    (h : ∀ i, (u i = 0 ∧ v i ≠ 0) ∨ (u i ≠ 0 ∧ v i = 0))
    {U : Set (ReadCut.V n × ReadCut.V n)} (hu : U ∈ 𝓝 (u,v)) :
    ∀ᶠ E in 𝓝 (SkewApprox.e (n:=n)), ∃ x y, (x,y) ∈ U ∧ ∀ i, bf (E i) x y = 0 := by
  let f : Ops n × W n → W n := fun t i => bf (t.1 i) (xs u v t.2) (ys u v t.2)
  have hx (j : Fin n) : ContDiff ℂ 1 (fun z => xs u v z j) := by
    by_cases e : u j = 0 <;> simp only [xs,PiLp.toLp_apply,e,ite_true,ite_false] <;> fun_prop
  have hy (j : Fin n) : ContDiff ℂ 1 (fun z => ys u v z j) := by
    by_cases e : u j = 0 <;> simp only [ys,PiLp.toLp_apply,e,ite_true,ite_false] <;> fun_prop
  have hf : ContDiff ℂ 1 f := by
    apply contDiff_pi.mpr
    intro i
    unfold f bf
    apply ContDiff.sum
    intro j _
    apply ContDiff.sum
    intro k _
    have ce : ContDiff ℂ 1 (fun t : Ops n × W n => t.1 i j k) :=
      (entryLin j k).contDiff.comp (by fun_prop : ContDiff ℂ 1 (fun t : Ops n × W n => t.1 i))
    exact (( (hx j).comp contDiff_snd).mul ce).mul ((hy k).comp contDiff_snd)
  have hi (z : W n) : f (SkewApprox.e,z) = z := by
    ext i : 1
    have eq (M : W n) (x y : ReadCut.V n) :
        bf (diagonal M) x y = ∑ j, x j * M j * y j := by
      simp [bf,diagonal_apply]
    simp only [f,SkewApprox.e,eq]
    rw [Finset.sum_eq_single i _ (by simp)]
    · rcases h i with ⟨a,b⟩|⟨a,b⟩
      · simp [xs,ys,a,div_mul_cancel₀ _ b]
      · simp [xs,ys,a,mul_div_cancel₀ _ a]
    · intro j _ hn; simp [hn]
  have hc : Continuous (fun z => (xs u v z,ys u v z)) :=
    by
      apply Continuous.prodMk
      · exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi (fun j => (hx j).continuous))
      · exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi (fun j => (hy j).continuous))
  have hz : (xs u v 0,ys u v 0) = (u,v) := by
    apply Prod.ext <;> ext i : 1 <;> rcases h i with ⟨a,b⟩|⟨a,b⟩ <;> simp [xs,ys,a,b]
  have op := implicitLocal f SkewApprox.e hf hi
    (hc.continuousAt.preimage_mem_nhds (x:=0) (t:=U) (by simpa only [hz] using hu))
  filter_upwards [op] with E hE
  obtain ⟨z,hu,hz⟩ := hE
  exact ⟨xs u v z,ys u v z,hu,fun i => congrFun hz i⟩

lemma localPair (u v : ReadCut.V n) (h : ∀ i, u i = 0 ∨ v i = 0)
    {U : Set (ReadCut.V n × ReadCut.V n)} (hu : U ∈ 𝓝 (u,v)) :
    ∀ᶠ E in 𝓝 (SkewApprox.e (n:=n)), ∃ x y, (x,y) ∈ U ∧ ∀ i, bf (E i) x y = 0 := by
  let p : ℂ → ReadCut.V n := fun t => WithLp.toLp 2
    (fun i => if u i = 0 ∧ v i = 0 then t else u i)
  have ht : Continuous (fun t => (p t,v)) := by
    apply Continuous.prodMk _ continuous_const
    unfold p
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    apply continuous_pi
    intro i
    by_cases e : u i = 0 ∧ v i = 0
    · simp [e.1,e.2]; exact continuous_id
    · simp only [if_neg e]; exact continuous_const
  have he : p 0 = u := by
    ext i : 1
    by_cases a : u i = 0 <;> simp [p,a]
  have hd : ∀ᶠ t in 𝓝 (0:ℂ), (p t,v) ∈ interior U :=
    ht.continuousAt.eventually (isOpen_interior.eventually_mem
      (by simpa only [he] using mem_interior_iff_mem_nhds.mpr hu))
  obtain ⟨t,hm,ht⟩ := ((hd.filter_mono (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))).and
    self_mem_nhdsWithin).exists
  have hn : t ≠ 0 := ht
  refine localFull (p t) v ?_ (mem_interior_iff_mem_nhds.mp hm)
  intro i
  by_cases z : u i = 0
  · by_cases w : v i = 0 <;> simp [p,z,w,hn]
  · simp [p,z,(h i).resolve_left z]

lemma choosePair (S : Mat n) {c : ℝ} (hc : 0 ≤ c) (h : c < SkewApprox.cuts S) :
    ∃ u v : ReadCut.V n, (∀ i, u i = 0 ∨ v i = 0) ∧
      c * ‖u‖ * ‖v‖ < form S (frame u v) := by
  obtain ⟨A,_,hA⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun A => ‖matrix_coordinate_cut S A‖)
  unfold SkewApprox.cuts at h
  rw [hA] at h
  let T := L (matrix_coordinate_cut S A)
  have ex : ∃ v, c * ‖v‖ < ‖T v‖ := by
    by_contra! g
    exact h.not_ge (T.opNorm_le_bound hc g)
  obtain ⟨v,hv⟩ := ex
  have hp : 0 < ‖T v‖ := (mul_nonneg hc (norm_nonneg _)).trans_lt hv
  refine ⟨mask A (T v),mask Aᶜ v,?_,?_⟩
  · intro j; by_cases hj : j ∈ A <;> simp [mask,hj]
  rw [← cut_eval,frame_inner]
  change _ < (inner ℂ (T v) (T v)).re
  rw [show (inner ℂ (T v) (T v)).re = ‖T v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,sq]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left (contract A _) hc)
    (contract Aᶜ v) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))) ?_
  rw [mul_right_comm c]
  exact mul_lt_mul_of_pos_right hv hp

def hit (c : ℝ) (E : Ops n) (S : Mat n) :=
  ∃ u v : ReadCut.V n, (∀ i, bf (E i) u v = 0) ∧
    c * ‖u‖ * ‖v‖ < form S (frame u v)

lemma formCont : Continuous (fun t : Mat n × (ReadCut.V n × ReadCut.V n) =>
    form t.1 (frame t.2.1 t.2.2)) := by
  simp [form,frame]
  fun_prop

lemma witnessTransfer {P T D : Type} [TopologicalSpace P] [TopologicalSpace T]
    [TopologicalSpace D] {p : P} {t : T} {d : D}
    (A : P → D → Prop) (B : T → D → Prop)
    (h : ∀ U ∈ 𝓝 d, ∀ᶠ y in 𝓝 p, ∃ x ∈ U, A y x)
    (hb : ∀ᶠ z : T × D in 𝓝 (t,d), B z.1 z.2) :
    ∀ᶠ z : P × T in 𝓝 (p,t), ∃ x, A z.1 x ∧ B z.2 x := by
  obtain ⟨W,w,U,r,i⟩ := mem_nhds_prod_iff.mp hb
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually (h U r),
    tendsto_snd.eventually (eventually_mem_set.mpr w)] with y f g
  obtain ⟨x,hu,hx⟩ := f
  exact ⟨x,hx,i (show (y.2,x) ∈ W ×ˢ U from ⟨g,hu⟩)⟩

lemma hitOpen (S : Mat n) {c : ℝ} (hc : 0 ≤ c) (h : c < SkewApprox.cuts S) :
    ∀ᶠ p : Ops n × Mat n in 𝓝 (SkewApprox.e,S), hit c p.1 p.2 := by
  obtain ⟨u,v,h0,hv⟩ := choosePair S hc h
  let A (E : Ops n) (x : ReadCut.V n × ReadCut.V n) := ∀ i, bf (E i) x.1 x.2 = 0
  let B (T : Mat n) (x : ReadCut.V n × ReadCut.V n) :=
    c * ‖x.1‖ * ‖x.2‖ < form T (frame x.1 x.2)
  have hb : ∀ᶠ t : Mat n × (ReadCut.V n × ReadCut.V n) in 𝓝 (S,u,v), B t.1 t.2 := by
    have he : Continuous (fun t : Mat n × (ReadCut.V n × ReadCut.V n) => c * ‖t.2.1‖ * ‖t.2.2‖) := by fun_prop
    exact (isOpen_lt he formCont).eventually_mem hv
  have ha (U) (hu : U ∈ 𝓝 (u,v)) : ∀ᶠ E in 𝓝 (SkewApprox.e (n:=n)), ∃ x ∈ U, A E x := by
    filter_upwards [localPair u v h0 hu] with E g
    obtain ⟨x,y,r,s⟩ := g
    exact ⟨(x,y),r,s⟩
  filter_upwards [witnessTransfer A B ha hb] with p g
  obtain ⟨⟨x,y⟩,r,s⟩ := g
  exact ⟨x,y,r,s⟩

lemma allHit {c b : ℝ} (hc : 0 ≤ c) (hl : c < b)
    (hcut : ∀ S : Mat n, S ≠ 0 → Sᵀ = -S → b ≤ matrix_coordinate_cut_ratio S) :
    ∀ᶠ E in 𝓝 (SkewApprox.e (n:=n)), ∀ S : Mat n, Sᵀ = -S → ‖S‖ = 1 → hit c E S := by
  let K := Metric.sphere (0 : Mat n) 1 ∩ {S : Mat n | Sᵀ = -S}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq continuous_id.matrix_transpose continuous_id.neg)
  let U := {p : Ops n × Mat n | hit c p.1 p.2}
  have h : ({SkewApprox.e} : Set (Ops n)) ×ˢ K ⊆ interior U := by
    rintro ⟨E,S⟩ ⟨(rfl : E = SkewApprox.e),hS,g⟩
    have h1 : ‖S‖ = 1 := by simpa [Metric.mem_sphere] using hS
    have hn : S ≠ 0 := norm_ne_zero_iff.mp (by rw [h1];norm_num)
    have u := hl.trans_le (hcut S hn g)
    unfold matrix_coordinate_cut_ratio at u
    rw [h1,div_one] at u
    exact mem_interior_iff_mem_nhds.mpr (hitOpen S hc u)
  obtain ⟨W,V,wo,_,we,wk,sub⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  filter_upwards [wo.eventually_mem (we rfl)] with E hE S hs h1
  change (E,S) ∈ U
  exact interior_subset (sub (show (E,S) ∈ W ×ˢ V from
    ⟨hE,wk ⟨by simp [h1],hs⟩⟩))

lemma valueLe (E : Ops n) (b : Bool) (Q : ReadCut.Code n) (hQ : Q.Isometry)
    (h : b = true → ∀ i, (Qᴴ * E i * Q) 0 1 = 0) :
    (∑ i, Real.sqrt (Qᴴ * E i * Q).det.re) ≤ qubit_measurement_coherence E b := by
  let f : ReadCut.Code n → ℝ := fun R => ∑ i, Real.sqrt (Rᴴ * E i * R).det.re
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := (SkewApprox.framesCompact n).bddAbove_image hc.continuousOn
  apply le_csSup
  · refine ⟨C,?_⟩
    rintro _ ⟨R,hr,_,rfl⟩
    exact hC ⟨R,hr,rfl⟩
  exact ⟨Q,hQ,h,rfl⟩

lemma bfSum (E : Ops n) (hE : is_povm n E) (u v : ReadCut.V n) (h : ∀ i, bf (E i) u v = 0) :
    ∑ j, u j * v j = 0 := by
  have t : bf (∑ i, E i) u v = 0 := by
    rw [← bfFrame,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => by rw [bfFrame,h])
  rw [hE.2] at t
  simpa [bf,Matrix.one_apply] using t

lemma control (E : Ops n) (hE : is_povm n E) (S : Mat n)
    (hS : ∀ R : ReadCut.Code n, form S R ≤ ∑ i, Real.sqrt (Rᴴ * E i * R).det.re)
    (u v : ReadCut.V n) (h : ∀ i, bf (E i) u v = 0) :
    form S (frame u v) ≤ qubit_measurement_coherence E true * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [frame_inner,hu]
  by_cases hv : v = 0
  · simp [frame_inner,hv]
  let x : ReadCut.V n := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  let y : ReadCut.V n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx : ‖x‖ = 1 := by simp only [x,Complex.ofReal_inv]; exact norm_smul_inv_norm hu
  have hy : ‖y‖ = 1 := by simp only [y,Complex.ofReal_inv]; exact norm_smul_inv_norm hv
  have hd (i : Fin n) : bf (E i) x y = 0 := by
    have e : bf (E i) x y = ((‖u‖⁻¹ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) * bf (E i) u v := by
      simp only [bf,x,y,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by ring))
    rw [e,h,mul_zero]
  have hm : form S (frame x y) ≤ qubit_measurement_coherence E true :=
    (hS _).trans (valueLe _ _ _ (SkewApprox.frameUnit x y hx hy (bfSum E hE x y hd))
      (fun _ i => by rw [bfFrame,hd]))
  rw [frame_inner] at hm ⊢
  simp only [x,y,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hm
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hv),inv_mul_le_iff₀ (norm_pos_iff.mpr hu)] at hm
  exact hm.trans_eq (by ring)

lemma scaleForm (a : ℝ) (S : Mat n) (Q : ReadCut.Code n) :
    form ((a:ℂ) • S) Q = a * form S Q := by
  simp only [form,Matrix.smul_apply,smul_eq_mul,mul_assoc,Complex.re_ofReal_mul,Finset.mul_sum]

lemma boundForm (E : Ops n) (hE : is_povm n E) (S : Mat n) (hs : Sᵀ = -S) (hn : S ≠ 0)
    (hS : ∀ R : ReadCut.Code n, form S R ≤ ∑ i, Real.sqrt (Rᴴ * E i * R).det.re)
    {c : ℝ} (hh : ∀ T : Mat n, Tᵀ = -T → ‖T‖ = 1 → hit c E T) :
    c * ‖S‖ ≤ qubit_measurement_coherence E true := by
  let T := ((‖S‖⁻¹:ℝ) : ℂ) • S
  have ht : Tᵀ = -T := by simp [T,hs]
  have hm : ‖T‖ = 1 := by simp only [T,Complex.ofReal_inv]; exact norm_smul_inv_norm hn
  obtain ⟨u,v,h,g⟩ := hh T ht hm
  unfold T at g
  rw [scaleForm,lt_inv_mul_iff₀ (norm_pos_iff.mpr hn)] at g
  have w := g.trans_le (control E hE S hS u v h)
  by_contra! k
  apply w.not_ge
  rw [← mul_assoc,← mul_assoc,mul_comm ‖S‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k.le (norm_nonneg _)) (norm_nonneg _)

end
end ReadAround
open ReadAround

theorem qubit_povm_near_coordinate_lower {n : ℕ} {c : ℝ}
    (hcut : ∀ S : Matrix (Fin n) (Fin n) ℂ, S ≠ 0 → S.transpose = -S →
      c ≤ matrix_coordinate_cut_ratio S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ E in 𝓝 (fun i : Fin n => Matrix.diagonal (fun j : Fin n => if j = i then (1 : ℂ) else 0)),
      is_povm n E → (c - ε) * qubit_measurement_coherence E false ≤
        qubit_measurement_coherence E true := by
  rcases le_or_gt (c-ε) 0 with hl|hl
  · filter_upwards with E _
    exact (mul_nonpos_of_nonpos_of_nonneg hl (qubit_measurement_coherence_nonneg E false)).trans
      (qubit_measurement_coherence_nonneg E true)
  filter_upwards [allHit hl.le (sub_lt_self c hε) hcut] with E hh hE
  have hz := qubit_measurement_coherence_nonneg E true
  apply (le_div_iff₀' hl).mp
  refine Real.sSup_le ?_ (div_nonneg hz hl.le)
  rintro _ ⟨Q,hQ,_,rfl⟩
  apply (le_div_iff₀' hl).mpr
  obtain ⟨S,hs,he,hS⟩ := qubit_povm_skew_support E hE.1 Q
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (norm_lower S Q hQ) hl.le).trans ?_
  by_cases hn : S = 0
  · rwa [hn,norm_zero,mul_zero]
  exact boundForm E hE S hs hn hS hh
