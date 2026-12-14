import AFTD.Prelude

/-!
# cradle_inverse_sine_perturbation

Topic: classical_mechanics   Node: 37a42392e5e0

Provenance: helper lemma. AFTD construction for OP-3551, proposed here from arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. That paper recovers perfect free chains from prescribed odd frequency gaps. OP-3551 asks for control of both mass and spring contrast in terms of the maximum permitted gap. Quantitative local inverse spectral estimate for the large-budget construction.

For natural N≥1, real H>0 with 10⁹HN³≤1, and real d indexed by Fin N satisfying |d_j|≤H and |∑_{0<j<N}d_j cos(jt)|≤256H for all t in [0,8], there is b : ℕ → ℝ with |b_r−1|≤514H for all r<2N and b_r=b_s whenever r+s=2N. For each j in Fin N there is x : ℕ → ℝ with x_0=x_{2N}=0, x_1>0, and x_{r+2}+x_r=2 sin(jπ/(2N))(1+d_j)b_{r+1}x_{r+1} for every natural r with r+2≤2N.
-/

namespace CradleInverse

noncomputable def angle {N : ℕ} (j : Fin N) : ℝ :=
  ((N:ℝ) - j.val) * Real.pi / (2*N)

noncomputable def wave {N : ℕ} (z : Fin N → ℝ) (r : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.univ.filter (fun i : Fin N => 0 < i.val), z j * Real.cos (2 * r * angle j)

theorem cosine_zero (N k : ℕ) (hk : 0 < k) (hk' : k < 2*N) :
    ∑ r ∈ Finset.range (2*N), Real.cos (2*r*((k:ℝ)*Real.pi/(2*N))) = 0 := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  let x := (k:ℝ) * Real.pi / (2*N)
  have px : 0 < x := by unfold x; positivity
  have u : x < Real.pi := by
    unfold x
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk') Real.pi_pos
  have ps := Real.sin_pos_of_pos_of_lt_pi px u
  let f (i : ℕ) := Real.sin ((2*i-1)*x)
  apply (mul_left_cancel₀ (show 2 * Real.sin x ≠ 0 by positivity))
  rw [mul_zero,Finset.mul_sum]
  have eq (r : ℕ) : 2 * Real.sin x * Real.cos (2*r*x) = f (r+1) - f r := by
    unfold f
    push_cast
    rw [show (2*((r:ℝ)+1)-1)*x = 2*r*x+x by ring,
      show (2*(r:ℝ)-1)*x = 2*r*x-x by ring, Real.sin_add, Real.sin_sub]
    ring
  change (∑ r ∈ Finset.range (2*N), 2*Real.sin x * Real.cos (2*r*x)) = 0
  simp_rw [eq]
  rw [Finset.sum_range_sub]
  unfold f
  push_cast
  have e : 2 * (2*(N:ℝ)) * x = k*(2 * Real.pi) := by unfold x; field_simp
  rw [sub_mul, e, one_mul, show k*(2 * Real.pi) - x = -x+k*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]
  simp

theorem cosine_orth {N : ℕ} (j l : Fin N) (hj : 0 < j.val) (hl : 0 < l.val) :
    ∑ r ∈ Finset.range (2*N), Real.cos (2*r*angle j)*Real.cos (2*r*angle l) =
      if j = l then (N:ℝ) else 0 := by
  have p : 0 < N := by omega
  have add : (∑ r ∈ Finset.range (2*N), Real.cos (2*r*angle j + 2*r*angle l)) = 0 := by
    convert cosine_zero N ((N-j.val)+(N-l.val)) (by omega) (by omega) using 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    unfold angle
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have sub : (∑ r ∈ Finset.range (2*N), Real.cos (2*r*angle j - 2*r*angle l)) =
      if j = l then (2*N:ℝ) else 0 := by
    split
    · rename_i he; subst l; simp
    · rename_i he
      rcases lt_or_gt_of_ne he with h|h
      · convert cosine_zero N (l.val-j.val) (by omega) (by omega) using 1
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        unfold angle
        rw [Nat.cast_sub (by omega)]
        ring
      · convert cosine_zero N (j.val-l.val) (by omega) (by omega) using 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Real.cos_neg (2*r*angle j-2*r*angle l)]
        congr 1
        unfold angle
        rw [Nat.cast_sub (by omega)]
        ring
  have sm := congrArg₂ (· + ·) add sub
  rw [← Finset.sum_add_distrib] at sm
  have id (x y : ℝ) : Real.cos (x+y) + Real.cos (x-y) = 2*(Real.cos x*Real.cos y) := by
    rw [Real.cos_add,Real.cos_sub]; ring
  simp_rw [id, ← Finset.mul_sum] at sm
  split_ifs at sm ⊢ <;> linarith

end CradleInverse

namespace CradleInverse

theorem cos_vanish {N : ℕ} (j : Fin N) (hj : 0 < j.val) :
    ∑ r ∈ Finset.range (2*N), Real.cos (2*r*angle j) = 0 := by
  have z := cosine_zero N (N-j.val) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)] at z
  exact z

theorem project {N : ℕ} (j : Fin N) (hj : 0 < j.val) (z : Fin N → ℝ) :
    (∑ i ∈ Finset.range (2*N), Real.sin (i*angle j)^2) = (N:ℝ) ∧
    (∑ i ∈ Finset.range (2*N), wave z i * Real.sin (i*angle j)^2) = -(N:ℝ)*z j := by
  have eq (i : ℕ) : Real.sin (i*angle j)^2 = (1-Real.cos (2*i*angle j))/2 := by
    rw [mul_assoc, Real.cos_two_mul_eq_one_sub]
    ring
  constructor
  · simp_rw [eq, ← Finset.sum_div, Finset.sum_sub_distrib, cos_vanish j hj]
    simp
  · unfold wave
    simp only [eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · have e (i : ℕ) : 2 * (z j * Real.cos (2*i*angle j)) * ((1-Real.cos (2*i*angle j))/2) =
          z j * (Real.cos (2*i*angle j) - Real.cos (2*i*angle j)*Real.cos (2*i*angle j)) := by ring
      simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, cos_vanish j hj,
        cosine_orth j j hj hj, if_true]
      ring
    · intro l hl hne
      have h := (Finset.mem_filter.mp hl).2
      have e (i : ℕ) : 2 * (z l * Real.cos (2*i*angle l)) * ((1-Real.cos (2*i*angle j))/2) =
          z l * (Real.cos (2*i*angle l) - Real.cos (2*i*angle l)*Real.cos (2*i*angle j)) := by ring
      simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, cos_vanish l h,
        cosine_orth l j h hj, if_neg hne]
      ring
    · simp [hj]

end CradleInverse

namespace CradleInverse

variable {N : ℕ}

theorem ang (j : Fin N) :
    1 / (N:ℝ) ≤ Real.sin (angle j) ∧
    Real.sin (((2*N:ℕ):ℝ) * angle j) = 0 ∧
    2 * Real.cos (angle j) = 2 * Real.sin (j.val * Real.pi / (2*N)) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have pp := Real.pi_pos
  have h : (j.val:ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hn := Nat.cast_nonneg (α := ℝ) j.val
  unfold angle
  constructor
  · have h0 : 0 ≤ ((N:ℝ) - j.val) * Real.pi / (2*N) :=
      div_nonneg (mul_nonneg (by linarith) pp.le) (by positivity)
    have h1 : ((N:ℝ) - j.val) * Real.pi / (2*N) ≤ Real.pi/2 := by
      field_simp
      nlinarith
    apply le_trans _ (Real.mul_le_sin h0 h1)
    field_simp
    linarith
  constructor
  · rw [show ((2*N:ℕ):ℝ)*(((N:ℝ)-j.val)*Real.pi/(2*N)) = ((N-j.val:ℕ):ℝ)*Real.pi by
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp, Real.sin_nat_mul_pi]
  · rw [show ((N:ℝ)-j.val)*Real.pi/(2*N) = Real.pi/2 - j.val*Real.pi/(2*N)
          by field_simp, Real.cos_pi_div_two_sub]

theorem wave_rev (z : Fin N → ℝ) (r s : ℕ) (he : r+s = 2*N) :
    wave z r = wave z s := by
  unfold wave
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have pn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have h : (r:ℝ) + s = 2*N := by exact_mod_cast he
  have eq : 2*r*angle j = -(2*s*angle j) + (N-j.val:ℕ)*(2*Real.pi) := by
    unfold angle
    rw [Nat.cast_sub (by omega), show (r:ℝ) = 2*N-s by linarith]
    field_simp
    ring
  rw [eq,Real.cos_add_nat_mul_two_pi,Real.cos_neg]

theorem wave_eval (z : Fin N → ℝ) (r : ℕ) :
    wave z r = 2 * ((-1:ℝ)^r *
      ∑ j ∈ Finset.univ.filter (fun i : Fin N => 0 < i.val),
        z j * Real.cos (j.val * (r*Real.pi/N))) := by
  unfold wave
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have pn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  rw [show 2*r*angle j = r*Real.pi - j.val*(r*Real.pi/N) by unfold angle; field_simp,
    Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
  ring

end CradleInverse

namespace CradleInverse

variable {ι : Type} [Fintype ι]

def Controlled (f : (ι → ℝ) → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ x, ‖x‖ ≤ 1 → |f x| ≤ K) ∧
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |f x - f y| ≤ K * dist x y

variable {f g : (ι → ℝ) → ℝ} {K L : ℝ}

theorem Controlled.weaken (h : Controlled f K) (hle : K ≤ L) : Controlled f L :=
  ⟨h.1.trans hle, fun x hx => (h.2.1 x hx).trans hle,
    fun x y hx hy => (h.2.2 x y hx hy).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

theorem coord (i : ι) : Controlled (fun x : ι → ℝ => x i) 1 := by
  refine ⟨zero_le_one, fun x h => ?_, fun x y _ _ => ?_⟩
  · exact (norm_le_pi_norm x i).trans h
  · rw [one_mul, ← Real.dist_eq]
    exact dist_le_pi_dist x y i

theorem constant (v : ℝ) (h : |v| ≤ K) : Controlled (ι := ι) (fun _ => v) K := by
  have p := (abs_nonneg v).trans h
  exact ⟨p,fun _ _ => h,fun x y _ _ => by rw [sub_self, abs_zero]; positivity⟩

theorem Controlled.add (h : Controlled f K) (t : Controlled g L) :
    Controlled (fun x => f x + g x) (K+L) := by
  refine ⟨add_nonneg h.1 t.1,fun x hx => ?_,fun x y hx hy => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (h.2.1 _ hx) (t.2.1 _ hx))
  · rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.2.2 _ _ hx hy) (t.2.2 _ _ hx hy))

theorem Controlled.scale (h : Controlled f K) (v : ℝ) (b : |v| ≤ L) :
    Controlled (fun x => v * f x) (L*K) := by
  have p := (abs_nonneg v).trans b
  refine ⟨mul_nonneg p h.1, fun x hx => ?_, fun x y hx hy => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul b (h.2.1 _ hx) (abs_nonneg _) p
  · rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul b (h.2.2 _ _ hx hy) (abs_nonneg _) p

theorem Controlled.prod (h : Controlled f K) (t : Controlled g L) :
    Controlled (fun x => f x * g x) (2*K*L) := by
  have p := h.1
  have q := t.1
  refine ⟨by positivity,fun x hx => ?_,fun x y hx hy => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h.2.1 _ hx) (t.2.1 _ hx) (abs_nonneg _) p).trans
      (by nlinarith [mul_nonneg p q])
  · rw [show f x*g x - f y*g y = (f x-f y)*g x+f y*(g x-g y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (h.2.2 _ _ hx hy) (t.2.1 _ hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (h.2.1 _ hy) (t.2.2 _ _ hx hy) (abs_nonneg _) p)).trans_eq (by ring)

theorem controlled_sum {κ : Type} (s : Finset κ) (p : 0 ≤ K)
    (F : κ → (ι → ℝ) → ℝ) (h : ∀ i ∈ s, Controlled (F i) K) :
    Controlled (fun x => ∑ i ∈ s, F i x) (s.card*K) := by
  refine ⟨by positivity,fun x hx => ?_,fun x y hx hy => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i hi => (h i hi).2.1 x hx)).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))
  · rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i hi => (h i hi).2.2 x y hx hy)).trans_eq
        (by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]))

theorem fixed (F : (ι → ℝ) → ι → ℝ) (h : ∀ i, Controlled (fun x => F x i) (1/2)) :
    ∃ x : ι → ℝ, ‖x‖ ≤ 1 ∧ F x = x := by
  let s := Metric.closedBall (0 : ι → ℝ) 1
  have mem (x : ι → ℝ) : x ∈ s ↔ ‖x‖ ≤ 1 := by simp [s]
  have maps (x : ι → ℝ) (hx : x ∈ s) : F x ∈ s := by
    rw [mem, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((h i).2.1 x ((mem _).mp hx)).trans (by norm_num)
  have lip : LipschitzOnWith (1/2) F s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    simpa using (h i).2.2 x y ((mem _).mp hx) ((mem _).mp hy)
  obtain ⟨x,hx,m⟩ := (isCompact_closedBall (0 : ι → ℝ) 1).exists_isMinOn
    (show s.Nonempty from ⟨0,by simp [s]⟩) (show ContinuousOn (fun x => dist (F x) x) s from
      continuous_dist.comp_continuousOn (lip.continuousOn.prodMk continuousOn_id))
  refine ⟨x,(mem _).mp hx,dist_eq_zero.mp ?_⟩
  have r := lip.dist_le_mul (F x) (maps _ hx) x hx
  norm_num at r
  have t : dist (F x) x ≤ dist (F (F x)) (F x) := m (maps x hx)
  linarith [dist_nonneg (x := F x) (y := x)]

end CradleInverse

namespace CradleInverse

abbrev Idx (N : ℕ) := Fin N ⊕ (Fin N × Fin (2*N))

variable {N : ℕ}

noncomputable def offset (d : Fin N → ℝ) (Z : ℝ) (x : Idx N → ℝ) (j : Fin N) :=
  d j + Z * x (.inl j)

noncomputable def err (X : ℝ) (x : Idx N → ℝ) (j : Fin N) (r : ℕ) :=
  if h : r < 2*N then X * x (.inr (j,⟨r,h⟩)) else 0

noncomputable def mismatch (d : Fin N → ℝ) (Z : ℝ) (x : Idx N → ℝ) (j : Fin N) (r : ℕ) :=
  d j + (1+d j) * wave (offset d Z x) r

theorem bounds {H : ℝ} (hn : 1 ≤ N) (ph : 0 < H) (sh : H ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ j, |d j| ≤ H)
    (hw : ∀ r < 2*N, |wave d r| ≤ 512*H) (j : Fin N) (r : ℕ) (hr : r < 2*N) :
    Controlled (fun x => mismatch d (H/N) x j r) (1100*H) := by
  let s := Finset.univ.filter (fun i : Fin N => 0 < i.val)
  let F := fun (i : Fin N) (x : Idx N → ℝ) => Real.cos (2*r*angle i) * (H/N * x (.inl i))
  have pn : 0 < (N:ℝ) := by positivity
  have step (i : Fin N) (_ : i ∈ s) : Controlled (F i) (H/N) := by
    have h := ((coord (ι := Idx N) (.inl i)).scale (H/N) (abs_of_pos (by positivity : 0 < H/N)).le).scale
      _ (Real.abs_cos_le_one (2*r*angle i))
    simpa [F] using h
  have wc : Controlled (fun x => wave (offset d (H/N) x) r) (514*H) := by
    have st := (controlled_sum s (by positivity : 0 ≤ H/N) F step).scale 2 (show |(2:ℝ)| ≤ 2 by norm_num)
    have eq : (fun x => wave (offset d (H/N) x) r) =
        fun x => wave d r + 2 * ∑ i ∈ s, F i x := by
      funext x
      unfold wave F s offset
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    apply ((constant _ (hw r hr)).add st).weaken
    have hcard : (s.card:ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcard ph.le]
  have c : |1+d j| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hd j])
  exact ((constant _ (hd j)).add (wc.scale _ c)).weaken (by linarith)

end CradleInverse

namespace CradleInverse

noncomputable def response (t : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  (2 * Real.cos t / Real.sin t) *
    ∑ i ∈ Finset.range r, Real.sin (((r:ℝ) - i)*t) * f i

theorem response_recurrence (t : ℝ) (ht : Real.sin t ≠ 0) (f : ℕ → ℝ) (r : ℕ) :
    response t f (r+2) + response t f r =
      2 * Real.cos t * (response t f (r+1) + f (r+1)) := by
  have eq (x : ℝ) :
      Real.sin ((x+2)*t) + Real.sin (x*t) = 2*Real.cos t*Real.sin ((x+1)*t) := by
    rw [show (x+2)*t = (x+1)*t+t by ring, show x*t = (x+1)*t-t by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have id : (∑ i ∈ Finset.range (r+1), Real.sin (((r:ℝ)+2-i)*t)*f i)
      + (∑ i ∈ Finset.range r, Real.sin (((r:ℝ)-i)*t)*f i) =
      2 * Real.cos t * ∑ i ∈ Finset.range (r+1), Real.sin (((r:ℝ)+1-i)*t)*f i := by
    have last : (∑ i ∈ Finset.range r, Real.sin (((r:ℝ)-i)*t)*f i) =
        ∑ i ∈ Finset.range (r+1), Real.sin (((r:ℝ)-i)*t)*f i := by
      rw [Finset.sum_range_succ]
      simp
    rw [last, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, show (r:ℝ)+2-i = ((r:ℝ)-i)+2 by ring, eq, mul_assoc,
      show (r:ℝ)-i+1 = (r:ℝ)+1-i by ring]
  unfold response
  rw [Finset.sum_range_succ (n := r+1)]
  push_cast
  rw [show (r:ℝ)+2-((r:ℝ)+1) = 1 by ring, one_mul, ← mul_add, add_right_comm, id]
  generalize (∑ i ∈ Finset.range (r+1), Real.sin (((r:ℝ)+1-i)*t)*f i) = W
  field_simp

theorem dirichlet_mode {t : ℝ} (p : 0 < Real.sin t) (M : ℕ) (m : 1 < M)
    (endpt : Real.sin ((M:ℝ)*t) = 0) (w : ℝ) (q e : ℕ → ℝ)
    (he : ∀ r < M, e r = response t
      (fun i => q i * (Real.sin (i*t)+e i)) r)
    (balance : 2 * Real.cos t *
      (∑ i ∈ Finset.range M, Real.sin (i*t) * (q i * (Real.sin (i*t)+e i))) = 0)
    (b : ℕ → ℝ) (hb : ∀ r, 2 * Real.cos t * (1 + q r) = w * b r) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ 0 < x 1 ∧ x M = 0 ∧
      ∀ r : ℕ, r+2 ≤ M → x (r+2) + x r = w * b (r+1) * x (r+1) := by
  let f := fun i : ℕ => q i * (Real.sin (i*t) + e i)
  let x := fun r : ℕ => Real.sin (r*t) + response t f r
  have hz : e 0 = 0 := by
    rw [he 0 (by omega)]
    simp [response]
  refine ⟨x,by simp [x,response],?_,?_,?_⟩
  · simpa [x,response,f,hz] using p
  · change Real.sin ((M:ℝ)*t) + response t f M = 0
    rw [endpt, zero_add, response]
    have eq : (∑ i ∈ Finset.range M, Real.sin (((M:ℝ)-i)*t) * f i) =
        -Real.cos ((M:ℝ)*t) * ∑ i ∈ Finset.range M, Real.sin (i*t) * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_mul,Real.sin_sub,endpt]
      ring
    change 2 * Real.cos t * (∑ i ∈ Finset.range M, Real.sin (i*t) * f i) = 0 at balance
    rw [eq]
    generalize (∑ i ∈ Finset.range M, Real.sin (i*t) * f i) = W at balance ⊢
    field_simp
    linear_combination -Real.cos ((M:ℝ)*t) * balance
  · intro r hr
    have h := response_recurrence t p.ne' f r
    have hr' : f (r+1) = q (r+1) * (Real.sin (((r:ℝ)+1)*t) + response t f (r+1)) := by
      change q (r+1) * (Real.sin (((r+1:ℕ):ℝ)*t)+ e (r+1)) = _
      rw [he (r+1) (by omega)]
      push_cast
      rfl
    have eq : Real.sin (((r:ℝ)+2)*t) + Real.sin ((r:ℝ)*t) =
        2*Real.cos t*Real.sin (((r:ℝ)+1)*t) := by
      rw [show ((r:ℝ)+2)*t = (r+1)*t+t by ring, show (r:ℝ)*t = (r+1)*t-t by ring,
        Real.sin_add,Real.sin_sub]
      ring
    rw [hr'] at h
    unfold x
    rw [← hb]
    push_cast
    linear_combination h + eq

end CradleInverse

namespace CradleInverse

variable {N : ℕ}

theorem Controlled.divide {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {K z : ℝ}
    (c : Controlled f K) (p : 0 < z) (h : K ≤ z/2) :
    Controlled (fun x => z⁻¹ * f x) (1/2) := by
  apply (c.scale z⁻¹ (abs_of_pos (inv_pos.mpr p)).le).weaken
  rw [← div_eq_inv_mul, div_le_iff₀ p]
  linarith

theorem solve {H : ℝ} (hn : 1 ≤ N) (ph : 0 < H) (small : 10^9*H*(N:ℝ)^3 ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ j, |d j| ≤ H) (hw : ∀ r < 2*N, |wave d r| ≤ 512*H) :
    ∃ z : Fin N → ℝ, (∀ r < 2*N, |wave z r| ≤ 514*H) ∧ ∀ j,
      let A := fun r => d j + (1+d j)*wave z r
      ∃ e : ℕ → ℝ,
        (∀ r < 2*N, e r = response (angle j) (fun i => A i * (Real.sin (i*angle j) + e i)) r) ∧
        z j = d j + (-(d j)*z j +
          (1/(N:ℝ)) * ∑ i ∈ Finset.range (2*N), Real.sin (i*angle j) * (A i * e i)) := by
  let Z := H / N
  let X := 100000 * H * (N:ℝ)^2
  have pn : (1:ℝ) ≤ N := by exact_mod_cast hn
  have pn' : (0:ℝ) < N := by linarith
  have h3 : H ≤ H * (N:ℝ)^3 := le_mul_of_one_le_right ph.le (one_le_pow₀ pn)
  have h2 : H * (N:ℝ)^2 ≤ H * (N:ℝ)^3 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pn (by decide)) ph.le
  have sh : H ≤ 1 := by linarith
  have pz : 0 < Z := by unfold Z; positivity
  have px : 0 < X := by unfold X; positivity
  have sx : X ≤ 1 := by unfold X; linarith
  have sz : Z ≤ H := div_le_self ph.le pn
  let S := fun (j : Fin N) (i : ℕ) => Real.sin (i*angle j)
  let A := mismatch d Z
  let E := err (N := N) X
  have ca (j : Fin N) (i : ℕ) (hi : i < 2*N) :
      Controlled (fun x => A x j i) (1100*H) := bounds hn ph sh d hd hw j i hi
  have ce (j : Fin N) (i : ℕ) (hi : i < 2*N) :
      Controlled (fun x => E x j i) X := by
    simp only [E,err,dif_pos hi]
    simpa using ((coord (ι := Idx N) (.inr (j,⟨i,hi⟩))).scale X (abs_of_pos px).le)
  let T := fun (j : Fin N) (x : Idx N → ℝ) =>
    -(d j) * offset d Z x j +
      (1/(N:ℝ)) * ∑ i ∈ Finset.range (2*N), S j i * (A x j i * E x j i)
  let U := fun (j : Fin N) (r : Fin (2*N)) (x : Idx N → ℝ) =>
    response (angle j) (fun i => A x j i * (S j i + E x j i)) r.val
  have ct (j : Fin N) : Controlled (fun x => Z⁻¹ * T j x) (1/2) := by
    have cz : Controlled (fun x => offset d Z x j) (2*H) := by
      apply ((constant _ (hd j)).add
        ((coord (ι := Idx N) (.inl j)).scale Z (abs_of_pos pz).le)).weaken
      linarith
    have cs := controlled_sum (Finset.range (2*N)) (by positivity : 0 ≤ 1 * (2*(1100*H)*X))
      (fun i x => S j i * (A x j i * E x j i)) (by
        intro i hi
        have m := Finset.mem_range.mp hi
        exact ((ca j i m).prod (ce j i m)).scale _ (Real.abs_sin_le_one _))
    apply ((cz.scale (-(d j)) (by rw [abs_neg]; exact hd j : |-(d j)| ≤ H)).add
      (cs.scale _ (abs_of_pos (by positivity : 0 < 1/(N:ℝ))).le)).divide pz
    rw [Finset.card_range]
    unfold Z X
    push_cast
    field_simp
    have t : H * N ≤ H * (N:ℝ)^3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ pn (by decide)) ph.le
    linarith
  have cu (j : Fin N) (r : Fin (2*N)) :
      Controlled (fun x => X⁻¹ * U j r x) (1/2) := by
    have c (i : ℕ) (hi : i < r.val) :
        Controlled (fun x => S j i + E x j i) 2 :=
      ((constant _ (Real.abs_sin_le_one _)).add (ce j i (hi.trans r.isLt))).weaken (by linarith)
    have cs := controlled_sum (Finset.range r.val) (by positivity : 0 ≤ 1 * (2*(1100*H)*2))
      (fun i x => Real.sin (((r.val:ℝ)-i)*angle j)*(A x j i*(S j i+E x j i))) (by
        intro i hi
        have m := Finset.mem_range.mp hi
        exact ((ca j i (m.trans r.isLt)).prod (c i m)).scale _ (Real.abs_sin_le_one _))
    have s := (ang j).1
    have pa : 0 < Real.sin (angle j) := lt_of_lt_of_le (by positivity) s
    have coeff : |2*Real.cos (angle j)/Real.sin (angle j)| ≤ 2*N := by
      rw [abs_div,abs_of_pos pa,div_le_iff₀ pa,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [div_le_iff₀ pn'] at s
      nlinarith [Real.abs_cos_le_one (angle j)]
    apply (cs.scale _ coeff).divide px
    rw [Finset.card_range]
    have rt : (r.val:ℝ) < 2*N := by exact_mod_cast r.isLt
    unfold X
    field_simp
    linarith
  let F : (Idx N → ℝ) → Idx N → ℝ := fun x =>
    Sum.elim (fun j => Z⁻¹ * T j x) (fun p => X⁻¹ * U p.1 p.2 x)
  obtain ⟨x,hx,hf⟩ := fixed F (by
    rintro (j|⟨j,r⟩)
    · exact ct j
    · exact cu j r)
  refine ⟨offset d Z x, ?_, fun j => ⟨E x j, ?_,?_⟩⟩
  · intro r hr
    let s := Finset.univ.filter (fun i : Fin N => 0 < i.val)
    have hcard : (s.card:ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
    have eq : wave (offset d Z x) r = wave d r +
        2 * ∑ i ∈ s, Z * x (.inl i) * Real.cos (2*r*angle i) := by
      unfold wave offset s
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    apply (abs_add_le _ _).trans
    have hb : |∑ i ∈ s, Z * x (.inl i) * Real.cos (2*r*angle i)| ≤ H := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ s, Z := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos pz]
          exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
            (mul_le_of_le_one_right pz.le ((coord _).2.1 _ hx))
        _ ≤ H := by
          rw [Finset.sum_const,nsmul_eq_mul]
          unfold Z
          field_simp
          linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hw r hr]
  · intro r hr
    have e : X⁻¹ * U j ⟨r,hr⟩ x = x (.inr (j,⟨r,hr⟩)) := congrFun hf (.inr (j,⟨r,hr⟩))
    simp only [E,err,dif_pos hr,← e,mul_inv_cancel_left₀ px.ne']
    rfl
  · have e : Z⁻¹ * T j x = x (.inl j) := congrFun hf (.inl j)
    change d j + Z * x (.inl j) = d j + T j x
    rw [← e, mul_inv_cancel_left₀ pz.ne']

end CradleInverse

theorem cradle_inverse_sine_perturbation {N : ℕ} (hn : 1 ≤ N) {H : ℝ} (ph : 0 < H)
    (small : 10^9*H*(N:ℝ)^3 ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ j, |d j| ≤ H)
    (hw : ∀ t : ℝ, 0 ≤ t → t ≤ 8 →
      |∑ j ∈ Finset.univ.filter (fun i : Fin N => 0 < i.val), d j * Real.cos (j.val*t)| ≤ 256*H) :
    ∃ b : ℕ → ℝ, (∀ r < 2*N, |b r-1| ≤ 514*H) ∧
      (∀ r s : ℕ, r+s = 2*N → b r = b s) ∧
      ∀ j : Fin N, ∃ x : ℕ → ℝ, x 0 = 0 ∧ 0 < x 1 ∧ x (2*N) = 0 ∧
        ∀ r : ℕ, r+2 ≤ 2*N → x (r+2) + x r =
          (2*Real.sin (j.val*Real.pi/(2*N))*(1+d j))*b (r+1)*x (r+1) := by
  have pn : 0 < (N:ℝ) := by positivity
  have w (r : ℕ) (hr : r < 2*N) : |CradleInverse.wave d r| ≤ 512*H := by
    rw [CradleInverse.wave_eval,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have u : (r:ℝ)*Real.pi/N ≤ 8 := by
      rw [div_le_iff₀ pn]
      nlinarith [show (r:ℝ) < 2*N by exact_mod_cast hr, Real.pi_lt_four,
        Nat.cast_nonneg (α := ℝ) r]
    linarith [hw _ (by positivity) u]
  obtain ⟨z,hz,he⟩ := CradleInverse.solve hn ph small d hd w
  refine ⟨fun r => 1+CradleInverse.wave z r, fun r hr => ?_, fun r s h => ?_, fun j => ?_⟩
  · simpa using hz r hr
  · exact congrArg (fun v => 1+v) (CradleInverse.wave_rev z r s h)
  let t := CradleInverse.angle j
  let A := fun i => d j + (1+d j)*CradleInverse.wave z i
  obtain ⟨e,hrec,heq⟩ := he j
  obtain ⟨p,ep,ang⟩ := CradleInverse.ang j
  refine CradleInverse.dirichlet_mode (lt_of_lt_of_le (by positivity) p) (2*N) (by omega)
    ep (2*Real.sin (j.val*Real.pi/(2*N))*(1+d j)) A e hrec ?_ (fun i => 1+CradleInverse.wave z i) ?_
  · by_cases hj : 0 < j.val
    · let S := fun i : ℕ => Real.sin (i*t)
      obtain ⟨s1,s2⟩ := CradleInverse.project j hj z
      have key : (∑ i ∈ Finset.range (2*N), S i * (A i * (S i+e i))) =
          d j * (N:ℝ) + (1+d j) * (-(N:ℝ)*z j) +
            ∑ i ∈ Finset.range (2*N), S i * (A i * e i) := by
        calc
          _ = d j * (∑ i ∈ Finset.range (2*N), S i ^ 2) +
              (1+d j) * (∑ i ∈ Finset.range (2*N), CradleInverse.wave z i * S i ^ 2) +
              ∑ i ∈ Finset.range (2*N), S i * (A i * e i) := by
            rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold A
            ring
          _ = _ := by rw [show _ = (N:ℝ) from s1, show _ = -(N:ℝ)*z j from s2]
      apply mul_eq_zero_of_right
      change (∑ i ∈ Finset.range (2*N), S i * (A i * (S i+e i))) = 0
      rw [key]
      change z j = d j + (-(d j)*z j + (1/(N:ℝ)) *
        ∑ i ∈ Finset.range (2*N), S i * (A i * e i)) at heq
      generalize (∑ i ∈ Finset.range (2*N), S i * (A i * e i)) = a at heq ⊢
      field_simp at heq
      linarith
    · rw [ang,show j.val = 0 by omega]
      simp
  · intro r
    rw [ang]
    unfold A
    ring
