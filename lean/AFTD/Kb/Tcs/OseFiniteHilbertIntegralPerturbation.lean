import AFTD.Prelude
import AFTD.Kb.Tcs.OseEquidistantSquaredCorrection
import AFTD.Kb.Tcs.C

/-!
# ose_finite_hilbert_integral_perturbation

Topic: algorithms   Node: ccabc9733af6

Provenance: helper lemma. OP-1304, arXiv:2611.08546 §§1–2. Related cut-cone constructions: arXiv:2512.18975. Finite approximation preserving every one-strong piece is derived here.

For any finite metric space X and any real ε>0 there is a map v from X to EuclideanSpace ℝ (X ⊕ (X × X)) with squared distances at most ε times the original squared distances and a positive integer N such that N² times the sum of the two squared distances is a squared integer on every pair.
-/

namespace OSERound
private theorem positive_scale {X : Type*} [Fintype X] [MetricSpace X] (ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ x y : X,x≠y → η≤ε*dist x y^2 := by
  classical
  let c (p : X×X) : ℝ := if p.1=p.2 then 1 else ε*dist p.1 p.2^2
  let S := insert 1 (Finset.univ.image c)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS,(Finset.lt_min'_iff _ _).2 ?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · rw [h]; norm_num
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    dsimp [c]; split_ifs with he
    · norm_num
    · exact mul_pos hε (pow_pos (dist_pos.mpr he) _)
  · intro x y h
    have := Finset.min'_le S (c (x,y)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simpa [c,h] using this

private theorem rational_between (η δ : ℝ) (hδ : 0<δ) (hη : δ≤η) (t : ℝ) :
    ∃ q : ℚ, 0≤q ∧ t^2+η-δ ≤ (q:ℝ)^2 ∧ (q:ℝ)^2 ≤ t^2+η := by
  have h0 : 0≤t^2+η-δ := by nlinarith [sq_nonneg t]
  have h1 : t^2+η-δ < t^2+η := by linarith
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt h0 h1)
  have hr := (Real.sqrt_nonneg _).trans hq.le
  refine ⟨q,by exact_mod_cast hr,?_,?_⟩
  · nlinarith [Real.sq_sqrt h0,Real.sqrt_nonneg (t^2+η-δ)]
  · nlinarith [Real.sq_sqrt (h0.trans h1.le),Real.sqrt_nonneg (t^2+η)]

private theorem denominator {I : Type*} [Fintype I] (q : I → ℚ) (h : ∀ i,0≤q i) :
    ∃ N : ℕ, 0<N ∧ ∀ i,∃ m : ℕ,(N:ℝ)*(q i:ℝ)=m := by
  classical
  let N := ∏ i,(q i).den
  refine ⟨N,Finset.prod_pos (fun i _ => (q i).den_pos),?_⟩
  intro i
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  have hc : ((q i).num.toNat : ℤ) = (q i).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h i))
  refine ⟨a*(q i).num.toNat,?_⟩
  change (N:ℝ)*((q i:ℚ):ℝ) = _
  have hd : ((q i).den:ℝ) * (q i:ℝ) = (q i).num := by
    exact_mod_cast (show ((q i).den:ℚ)*(q i)=(q i).num by
      nth_rw 2 [←(q i).num_div_den]; field_simp)
  have hc' : ((q i).num.toNat:ℝ)=(q i).num := by exact_mod_cast hc
  change N = (q i).den*a at ha
  rw [ha,Nat.cast_mul,Nat.cast_mul,hc']
  linear_combination (a:ℝ)*hd
end OSERound

theorem ose_finite_hilbert_integral_perturbation {X : Type*} [Fintype X] [MetricSpace X]
    (ε : ℝ) (hε : 0<ε) :
    ∃ (v : X → EuclideanSpace ℝ (X ⊕ (X×X))) (N : ℕ), 0<N ∧
      ∀ x y : X, dist (v x) (v y)^2 ≤ ε*dist x y^2 ∧
        ∃ m : ℕ,(N:ℝ)^2*(dist x y^2+dist (v x) (v y)^2)=(m:ℝ)^2 := by
  classical
  obtain ⟨η,hη,hscale⟩ := OSERound.positive_scale (X:=X) ε hε
  let δ := η/((Fintype.card X:ℝ)+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hdη : δ≤η := div_le_self hη.le (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card X)])
  choose q hq hlo hhi using OSERound.rational_between η δ hδ hdη
  let e (x y : X) : ℝ := if x=y then 0 else dist x y^2+η-(q (dist x y):ℝ)^2
  have he (x y : X) : 0≤e x y := by
    dsimp [e]; split_ifs; · rfl
    exact sub_nonneg.mpr (hhi _)
  have hle (x y : X) : e x y≤δ := by
    dsimp [e]; split_ifs; · exact hδ.le
    linarith [hlo (dist x y)]
  obtain ⟨v,hv⟩ := ose_equidistant_squared_correction e he (fun x y => by simp [e,eq_comm,dist_comm])
    (fun x => by simp [e]) η (by
      intro x
      calc ∑ y,e x y ≤ ∑ _ : X,δ := Finset.sum_le_sum (fun y _ => hle x y)
           _ = (Fintype.card X:ℝ)*δ := by simp
           _ ≤ η := by dsimp [δ]; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith)
  obtain ⟨N,hN,hden⟩ := OSERound.denominator (fun p : X×X => q (dist p.1 p.2)) (fun p => hq _)
  refine ⟨v,N,hN,?_⟩
  intro x y
  by_cases h : x=y
  · subst y; simp; exact ⟨0,by norm_num⟩
  rw [hv x y h]
  refine ⟨(sub_le_self η (he x y)).trans (hscale x y h),?_⟩
  obtain ⟨m,hm⟩ := hden (x,y)
  refine ⟨m,?_⟩
  simp only [e,if_neg h]
  change (N:ℝ)*(q (dist x y):ℝ)=m at hm
  rw [←hm]; ring
