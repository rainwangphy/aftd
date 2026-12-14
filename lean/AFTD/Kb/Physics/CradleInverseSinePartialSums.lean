import AFTD.Prelude
import AFTD.Kb.Physics.CradleInverseSinePerturbation

/-!
# cradle_inverse_sine_partial_sums

Topic: classical_mechanics   Node: f43281b1ff3b

Provenance: helper lemma. AFTD argument for OP-3551, proposed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper describes inverse spectral construction from odd frequency gaps. The earlier AFTD theorem perfect_cradle_cubic_gap_budget obtains the 20000/D contrast excess for D≥10¹⁰N³. Quantitative inverse estimate using a stronger pointwise hypothesis and an improved length dependence.

For natural N≥1 and real H>0 with 10¹²HN(1+log N)²≤1, suppose d : Fin N → ℝ satisfies |d_j|≤H for all j and |d_j|≤H/j for positive j, and |∑_{0<j<N}d_j cos(jt)|≤256H for every real t in [0,8]. There exists b : ℕ → ℝ with |b_r−1|≤514H for every r<2N and b_r=b_s when r+s=2N. For each j in Fin N there is x : ℕ → ℝ with x_0=x_{2N}=0, x_1>0, and x_{r+2}+x_r=2 sin(jπ/(2N))(1+d_j)b_{r+1}x_{r+1} for every natural r with r+2≤2N.
-/

namespace CradleFast

open CradleInverse

variable {N : ℕ}

def band (N : ℕ) := Finset.univ.filter (fun i : Fin N => 0 < i.val)

theorem pos {i : Fin N} (h : i ∈ band N) : 0 < (i.val:ℝ) :=
  Nat.cast_pos.mpr (Finset.mem_filter.mp h).2

theorem rem (i : Fin N) : 1 ≤ (N:ℝ)-i.val := by
  have h : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  linarith

theorem mixed (i : Fin N) (h : i ∈ band N) :
    (N:ℝ) ≤ 2 * i.val * ((N:ℝ)-i.val) := by
  have one : (1:ℝ) ≤ i.val := by exact_mod_cast (Finset.mem_filter.mp h).2
  nlinarith [mul_le_mul_of_nonneg_left (rem i) (pos h).le,
    mul_le_mul_of_nonneg_right one (show (0:ℝ) ≤ (N:ℝ)-i.val by linarith [rem i])]

theorem invSum (s : Finset (Fin N)) (f : Fin N → ℕ)
    (hs : ∀ i ∈ s, 0 < f i ∧ f i ≤ N) (inj : Set.InjOn f s) :
    ∑ i ∈ s, (1:ℝ) / f i ≤ 1 + Real.log N := by
  have sub : s.image f ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr (hs i h)
  have e := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at e
  rw [← Finset.sum_image (f := fun i : ℕ => (1:ℝ)/i) inj]
  apply le_trans _ e
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

noncomputable def sep (i j : Fin N) := 1 + |(i.val:ℝ)-j.val|

theorem sep_pos (i j : Fin N) : 0 < sep i j := by unfold sep; positivity

theorem harmonicBounds (j : Fin N) (L : ℝ) (hl : 1 + Real.log N ≤ L) :
    (∑ i ∈ band N, (1:ℝ)/i.val) ≤ L ∧
    (∑ i ∈ band N, (1:ℝ)/((N:ℝ)-i.val)) ≤ L ∧
    (∑ i ∈ band N, (1:ℝ)/sep i j) ≤ 2*L := by
  refine ⟨(invSum _ Fin.val (fun i h => ⟨(Finset.mem_filter.mp h).2,i.isLt.le⟩)
    Fin.val_injective.injOn).trans hl, ?_, ?_⟩
  · have h := invSum (band N) (fun i => N-i.val)
      (fun i _ => by omega) (by intro a _ b _ h; apply Fin.ext; dsimp at h; omega)
    have eq (i : Fin N) : ((N-i.val:ℕ):ℝ) = N-(i.val:ℝ) := Nat.cast_sub i.isLt.le
    simp_rw [eq] at h
    exact h.trans hl
  · rw [← Finset.sum_filter_add_sum_filter_not (band N) (fun i => i.val ≤ j.val), two_mul]
    apply add_le_add
    · let s := (band N).filter (fun i => i.val ≤ j.val)
      let f := fun i : Fin N => 1+(j.val-i.val)
      have u (i) (h : i ∈ s) := (Finset.mem_filter.mp h).2
      refine le_trans (le_of_eq ?_) ((invSum s f (fun _ _ => by unfold f; omega) ?_).trans hl)
      · refine Finset.sum_congr rfl fun i hi => ?_
        have he := u i hi
        unfold f sep
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast he)),Nat.cast_add,Nat.cast_one,
          Nat.cast_sub he, neg_sub]
      · intro a ha b hb he
        have h1 := u a ha
        have h2 := u b hb
        unfold f at he
        apply Fin.ext
        omega
    · let s := (band N).filter (fun i => ¬ i.val ≤ j.val)
      let f := fun i : Fin N => 1+(i.val-j.val)
      have u (i) (h : i ∈ s) : j.val ≤ i.val := le_of_not_ge (Finset.mem_filter.mp h).2
      refine le_trans (le_of_eq ?_) ((invSum s f (fun _ _ => by unfold f; omega) ?_).trans hl)
      · refine Finset.sum_congr rfl fun i hi => ?_
        have he := u i hi
        unfold f sep
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he)),Nat.cast_add,Nat.cast_one,
          Nat.cast_sub he]
      · intro a ha b hb he
        have h1 := u a ha
        have h2 := u b hb
        unfold f at he
        apply Fin.ext
        omega

end CradleFast

namespace CradleFast

open CradleInverse

variable {N : ℕ}

theorem raw (x b : ℝ) (r : ℕ) :
    |∑ i ∈ Finset.range r, Real.cos (2*i*x+b)| * |Real.sin x| ≤ 1 := by
  let f := fun i : ℕ => Real.sin (2*i*x+b-x)
  have e : 2*((∑ i ∈ Finset.range r, Real.cos (2*i*x+b))*Real.sin x) = f r - f 0 := by
    rw [← Finset.sum_range_sub f r,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    push_cast
    rw [show 2*((i:ℝ)+1)*x+b-x = 2*i*x+b+x by ring,Real.sin_add,Real.sin_sub]
    ring
  have h := congrArg abs e
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have k : |f r - f 0| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans (by norm_num))
  linarith

theorem middle (j : Fin N) (hj : j ∈ band N) :
    |angle j| ≤ 2*((N:ℝ)-j.val)/N ∧
    |2*Real.cos (angle j)| ≤ 4*j.val/N ∧ 0 < Real.sin (angle j) := by
  have pj := pos hj
  have pn : 0 < (N:ℝ) := by linarith [rem j]
  have pk : 0 < (N:ℝ)-j.val := by linarith [rem j]
  refine ⟨?_,?_,lt_of_lt_of_le (by positivity) (ang j).1⟩
  · unfold angle
    rw [abs_of_pos (by positivity)]
    field_simp
    linarith [Real.pi_lt_four]
  · rw [(ang j).2.2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have u : |Real.sin (j.val*Real.pi/(2*N))| ≤ j.val*Real.pi/(2*N) := by
      simpa [abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)*Real.pi/(2*N))] using
        Real.abs_sin_sub_sin_le (j.val*Real.pi/(2*N)) 0
    apply (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans
    field_simp
    linarith [Real.pi_lt_four]

theorem lowerSin {x a : ℝ} (p : 0 ≤ a) (p' : a ≤ x) (u : x ≤ Real.pi - a) :
    (2/Real.pi)*a ≤ Real.sin x := by
  by_cases h : x ≤ Real.pi/2
  · exact (mul_le_mul_of_nonneg_left p' (by positivity)).trans (Real.mul_le_sin (p.trans p') h)
  · rw [← Real.sin_pi_sub x]
    apply le_trans _ (Real.mul_le_sin (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem side (l j : Fin N) (x : ℝ)
    (hx : x = angle j+angle l ∨ x = angle j-angle l) :
    |(l.val:ℝ)-j.val| / N ≤ |Real.sin x| := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  let a := |(l.val:ℝ)-j.val| * Real.pi/(2*N)
  have pa : 0 ≤ a := by unfold a; positivity
  have u : |(l.val:ℝ)-j.val| ≤ N := by
    have h1 := Nat.cast_nonneg (α := ℝ) j.val
    have h2 := Nat.cast_nonneg (α := ℝ) l.val
    rw [abs_le]
    constructor <;> linarith [rem l,rem j]
  have v : a ≤ Real.pi/2 := by
    unfold a; field_simp; linarith
  have eq : 2 / Real.pi * a = |(l.val:ℝ)-j.val| / N := by
    unfold a; field_simp
  rw [←eq]
  rcases hx with rfl|rfl
  · apply le_trans _ (le_abs_self _)
    apply lowerSin pa
    · unfold a angle
      field_simp
      rw [abs_le]
      constructor <;> linarith [rem j,rem l,Nat.cast_nonneg (α := ℝ) j.val,Nat.cast_nonneg (α := ℝ) l.val]
    · have cmp : |(l.val:ℝ)-j.val| ≤ l.val+(j.val:ℝ) :=
        (abs_sub _ _).trans_eq (by simp)
      unfold a angle
      field_simp
      linarith
  · have e : |angle j-angle l| = a := by
      rw [show angle j-angle l = ((l.val:ℝ)-j.val)*Real.pi/(2*N) by unfold angle; ring]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2*(N:ℝ))]
    have h : |Real.sin (angle j-angle l)| = |Real.sin a| := by
      rw [← e]
      rcases le_total 0 (angle j - angle l) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
    rw [h]
    exact (Real.mul_le_sin pa v).trans (le_abs_self _)

theorem shift (l j : Fin N) (x b : ℝ) (r : ℕ) (hr : r ≤ 2*N)
    (hx : x = angle j+angle l ∨ x = angle j-angle l) :
    |∑ i ∈ Finset.range r, Real.cos (2*i*x+b)| ≤ 4*N/sep l j := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have a := (mul_le_mul_of_nonneg_left (side l j x hx)
    (abs_nonneg (∑ i ∈ Finset.range r, Real.cos (2*i*x+b)))).trans (raw x b r)
  rw [← mul_div_assoc, div_le_iff₀ pn] at a
  have t : |∑ i ∈ Finset.range r, Real.cos (2*i*x+b)| ≤ 2*N := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun _ _ => Real.abs_cos_le_one _)).trans
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast hr
  rw [le_div_iff₀ (sep_pos _ _)]
  unfold sep
  linarith

end CradleFast

namespace CradleFast

open CradleInverse
variable {N : ℕ}

theorem plain (l : Fin N) (r : ℕ) :
    |∑ i ∈ Finset.range r, Real.cos (2*i*angle l)| ≤ (N:ℝ)/(N-l.val : ℝ) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt l.isLt
  have lb : ((N:ℝ)-l.val)/N ≤ |Real.sin (angle l)| := by
    apply le_trans _ (le_abs_self _)
    have pu : 0 < (N:ℝ)-l.val := by linarith [rem l]
    unfold angle
    have u : ((N:ℝ)-l.val)*Real.pi/(2*N) ≤ Real.pi/2 := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) l.val]
    apply le_trans _ (Real.mul_le_sin (by positivity) u)
    field_simp
    exact le_rfl
  have h := (mul_le_mul_of_nonneg_left lb
    (abs_nonneg (∑ i ∈ Finset.range r, Real.cos (2*i*angle l)))).trans (by simpa using raw (angle l) 0 r)
  rw [← mul_div_assoc, div_le_iff₀ pn, one_mul] at h
  exact (le_div_iff₀ (by linarith [rem l])).mpr h

theorem pair (l j : Fin N) (b : ℝ) (r : ℕ) (hr : r ≤ 2*N) :
    |∑ i ∈ Finset.range r, Real.cos (2*i*angle l) * Real.cos (2*i*angle j+b)| ≤
      4*(N:ℝ)/sep l j := by
  have e : 2 * (∑ i ∈ Finset.range r, Real.cos (2*i*angle l) * Real.cos (2*i*angle j+b)) =
      (∑ i ∈ Finset.range r, Real.cos (2*i*(angle j+angle l)+b)) +
      ∑ i ∈ Finset.range r, Real.cos (2*i*(angle j-angle l)+b) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2*i*(angle j+angle l)+b = (2*i*angle j+b)+2*i*angle l by ring,
        show 2*i*(angle j-angle l)+b = (2*i*angle j+b)-2*i*angle l by ring,
        Real.cos_add (2*i*angle j+b) (2*i*angle l),Real.cos_sub]
    ring
  have k := (abs_add_le _ _).trans (add_le_add (shift l j _ b r hr (Or.inl rfl))
    (shift l j _ b r hr (Or.inr rfl)))
  rw [←e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at k
  linarith

theorem varied {ι κ : Type} [Fintype ι] (s : Finset κ) (u : κ → ℝ)
    (F : κ → (ι → ℝ) → ℝ) (h : ∀ i ∈ s, Controlled (F i) (u i)) :
    Controlled (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, u i) := by
  refine ⟨Finset.sum_nonneg (fun i hi => (h i hi).1),fun x hx => ?_,fun x y hx hy => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).2.1 x hx)
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).2.2 x y hx hy)

theorem sum_wave (z : (Idx N → ℝ) → Fin N → ℝ) {H : ℝ} (_ph : 0 < H)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (r : ℕ) (f : ℕ → ℝ) (c : Fin N → ℝ)
    (hc : ∀ l ∈ band N, |∑ i ∈ Finset.range r, Real.cos (2*i*angle l) * f i| ≤ c l) :
    Controlled (fun x => ∑ i ∈ Finset.range r, wave (z x) i * f i)
      (2 * ∑ l ∈ band N, c l * (2*H/l.val)) := by
  let F := fun (l : Fin N) (x : Idx N → ℝ) =>
    (∑ i ∈ Finset.range r, Real.cos (2*i*angle l) * f i) * z x l
  have eq : (fun x => ∑ i ∈ Finset.range r, wave (z x) i * f i) =
      (fun x => 2 * ∑ l ∈ band N, F l x) := by
    funext x
    unfold wave F band
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact (varied _ _ F (fun l h => (cz l h).scale _ (hc l h))).scale 2 (by norm_num)

theorem primitive (z : (Idx N → ℝ) → Fin N → ℝ) {H L : ℝ} (ph : 0 < H)
    (hl : 1 + Real.log N ≤ L) (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (j : Fin N) (r : ℕ) :
    Controlled (fun x => ∑ i ∈ Finset.range r, wave (z x) i) (8*H*L) := by
  have u := sum_wave z ph cz r (fun _ => 1) (fun l => (N:ℝ)/((N:ℝ)-l.val))
    (fun l _ => by simpa using plain l r)
  simp only [mul_one] at u
  apply u.weaken
  have eq (i : Fin N) (hi : i ∈ band N) :
      (N:ℝ)/((N:ℝ)-i.val)*(2*H/i.val) = 2*H*(1/i.val + 1/((N:ℝ)-i.val)) := by
    have pi := pos hi
    have pk : 0 < (N:ℝ)-i.val := by linarith [rem i]
    field_simp
    ring
  rw [Finset.sum_congr rfl eq, ← Finset.mul_sum, Finset.sum_add_distrib]
  obtain ⟨a,b,_⟩ := harmonicBounds j L hl
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a b) ph.le]

theorem oscillating (z : (Idx N → ℝ) → Fin N → ℝ) {H L : ℝ} (ph : 0 < H)
    (hl : 1 + Real.log N ≤ L) (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (j : Fin N) (hj : j ∈ band N) (r : ℕ) (hr : r ≤ 2*N) (b : ℝ) :
    Controlled (fun x => ∑ i ∈ Finset.range r, wave (z x) i * Real.cos (2*i*angle j+b))
      (48*H*N*L/j.val) := by
  have u := sum_wave z ph cz r (fun i => Real.cos (2*i*angle j+b)) (fun l => 4*N/sep l j)
    (fun l _ => pair l j b r hr)
  apply u.weaken
  have pj := pos hj
  have ineq (i : Fin N) (hi : i ∈ band N) :
      4*N/sep i j * (2*H/i.val) ≤ (8*N*H/j.val)*(1/i.val + 1/sep i j) := by
    have pi := pos hi
    have ps := sep_pos i j
    have pn : 0 < (N:ℝ) := by linarith [rem j]
    have h : (j.val:ℝ) ≤ sep i j + i.val := by
      unfold sep
      linarith [(abs_le.mp (le_refl |(i.val:ℝ)-j.val|)).1]
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ineq) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  obtain ⟨a,_,b'⟩ := harmonicBounds j L hl
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add a b') (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end CradleFast

namespace CradleFast

open CradleInverse
variable {N : ℕ}

theorem lin (z : (Idx N → ℝ) → Fin N → ℝ) {H L : ℝ} (ph : 0 < H)
    (hl : 1 + Real.log N ≤ L) (lp : 1 ≤ L)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (j : Fin N) (hj : j ∈ band N) (r : ℕ) (hr : r ≤ 2*N) (b v : ℝ)
    (hv : |v| ≤ H/j.val) (av : |1+v| ≤ 2) :
    Controlled (fun x => ∑ i ∈ Finset.range r, Real.sin (b-i*angle j) *
      ((v + (1+v)*wave (z x) i)*Real.sin (i*angle j))) (100*H*N*L/j.val) := by
  have pj := pos hj
  have pn : 0 < (N:ℝ) := by linarith [rem j]
  let S := fun i : ℕ => Real.sin (b-i*angle j)*Real.sin (i*angle j)
  have base : Controlled (ι := Idx N) (fun _ => ∑ i ∈ Finset.range r, v*S i)
      (2*N*(H/j.val)) := by
    apply constant
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range r, H/j.val := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hs : |S i| ≤ 1 := by
          unfold S
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
            (Real.abs_sin_le_one _)
        exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hv
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  have main : Controlled (fun x => ∑ i ∈ Finset.range r, wave (z x) i*S i)
      ((1/2)*(48*H*N*L/j.val+1*(8*H*L))) := by
    have h := ((oscillating z ph hl cz j hj r hr (-b)).add
      ((primitive z ph hl cz j r).scale (-Real.cos b) (by rw [abs_neg]; exact Real.abs_cos_le_one _ :
        |-Real.cos b| ≤ 1))).scale (1/2) (abs_of_pos (by norm_num : (0:ℝ)<1/2)).le
    convert h using 1
    funext x
    rw [Finset.mul_sum _ _ (-Real.cos b),←Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq : 2*S i = Real.cos (2*i*angle j + -b) - Real.cos b := by
      unfold S
      rw [show 2*i*angle j + -b = i*angle j - (b-i*angle j) by ring,
          Real.cos_sub, Real.sin_sub, Real.cos_sub]
      linear_combination -Real.cos b * (Real.sin_sq_add_cos_sq (i*angle j))
    linear_combination (wave (z x) i / 2) * eq
  have eq : (fun x => ∑ i ∈ Finset.range r, Real.sin (b-i*angle j) *
      ((v + (1+v)*wave (z x) i)*Real.sin (i*angle j))) =
      fun x => (∑ i ∈ Finset.range r, v*S i) + (1+v)*(∑ i ∈ Finset.range r, wave (z x) i*S i) := by
    funext x
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    unfold S
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply (base.add (main.scale _ av)).weaken
  have pl : 0 < L := by linarith
  field_simp
  nlinarith [rem j]

noncomputable def accum (G : ℝ) (x : Idx N → ℝ) (j : Fin N) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((j.val:ℝ)/N) * accum G x j i + err G x j i

theorem acc_bound {G : ℝ} (p : 0 < G) (j : Fin N) (i : ℕ) :
    Controlled (fun x => accum G x j i) (G*N/((N:ℝ)-j.val)) ∧
      Controlled (fun x => accum G x j i - accum G x j (i+1)) (2*G) := by
  have pn : 0 < (N:ℝ) := by linarith [rem j, Nat.cast_nonneg (α := ℝ) j.val]
  have pk : 0 < (N:ℝ)-j.val := by linarith [rem j]
  have ce (r : ℕ) : Controlled (fun x => err G x j r) G := by
    by_cases h : r < 2*N
    · simp only [err,dif_pos h]
      simpa using ((coord (ι := Idx N) (.inr (j,⟨r,h⟩))).scale G (abs_of_pos p).le)
    · simp only [err,dif_neg h]
      exact constant _ (by simpa using p.le)
  have bd : Controlled (fun x => accum G x j i) (G*N/((N:ℝ)-j.val)) := by
    induction i with
    | zero =>
      simp only [accum]
      exact constant _ (by rw [abs_zero]; positivity)
    | succ i h =>
      simp only [accum]
      apply ((h.scale _ (abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)/N)).le).add (ce i)).weaken
      field_simp
      nlinarith
  refine ⟨bd,?_⟩
  have eq : (fun x => accum G x j i - accum G x j (i+1)) =
      fun x => (((N:ℝ)-j.val)/N)*accum G x j i + (-1)*err G x j i := by
    funext x
    rw [accum]
    field_simp
    ring
  rw [eq]
  apply ((bd.scale _ (abs_of_pos (by positivity : 0 < ((N:ℝ)-j.val)/N)).le).add
    ((ce i).scale (-1) (by norm_num : |(-1:ℝ)| ≤ 1))).weaken
  field_simp
  norm_num

end CradleFast

namespace CradleFast

open CradleInverse
variable {N : ℕ}

theorem partial_sum (a f : ℕ → ℝ) (r : ℕ) :
    (∑ i ∈ Finset.range r, a i * f i) =
      (∑ i ∈ Finset.range r, a i) * f r +
        ∑ i ∈ Finset.range r, (∑ l ∈ Finset.range (i+1), a l) * (f i - f (i+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

theorem nonlinear (z : (Idx N → ℝ) → Fin N → ℝ) {H L G : ℝ} (ph : 0 < H)
    (hl : 1 + Real.log N ≤ L) (lp : 1 ≤ L) (pg : 0 < G)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (j : Fin N) (hj : j ∈ band N) (r : ℕ) (hr : r ≤ 2*N) (b v : ℝ)
    (hv : |v| ≤ H/j.val) (av : |1+v| ≤ 2) :
    Controlled (fun x => ∑ i ∈ Finset.range r, Real.sin (b-i*angle j) *
      ((v + (1+v)*wave (z x) i)*accum G x j i)) (400*H*L*G*N) := by
  have pj := pos hj
  have pk : 0 < (N:ℝ)-j.val := by linarith [rem j]
  have pn : 0 < (N:ℝ) := by linarith
  have pl : 0 < L := by linarith
  have rl : (r:ℝ) ≤ 2*N := by exact_mod_cast hr
  let S := fun i : ℕ => Real.sin (b-i*angle j)
  let f := fun (i : ℕ) (x : Idx N → ℝ) => S i*accum G x j i
  have b1 (i) : Controlled (f i) (G*N/((N:ℝ)-j.val)) := by
    simpa [f,S] using (acc_bound pg j i).1.scale _ (Real.abs_sin_le_one (b-i*angle j))
  have b2 (i) : Controlled (fun x => f i x - f (i+1) x) (4*G) := by
    have ds : |S i - S (i+1)| ≤ 2*((N:ℝ)-j.val)/N := by
      apply (Real.abs_sin_sub_sin_le _ _).trans
      push_cast
      rw [show b-i*angle j-(b-((i:ℝ)+1)*angle j) = angle j by ring]
      exact (middle j hj).1
    have eq : (fun x => f i x - f (i+1) x) = fun x =>
        S i * (accum G x j i-accum G x j (i+1)) + (S i-S (i+1)) * accum G x j (i+1) := by
      funext x; unfold f; ring
    rw [eq]
    apply (((acc_bound pg j i).2.scale (S i) (Real.abs_sin_le_one _)).add
      ((acc_bound pg j (i+1)).1.scale _ ds)).weaken
    field_simp
    norm_num
  have cw : Controlled (fun x => ∑ i ∈ Finset.range r, wave (z x) i * f i x) (160*H*L*G*N) := by
    have eq : (fun x => ∑ i ∈ Finset.range r, wave (z x) i * f i x) =
        fun x => (∑ i ∈ Finset.range r, wave (z x) i) * f r x +
          ∑ i ∈ Finset.range r, (∑ l ∈ Finset.range (i+1), wave (z x) l) * (f i x - f (i+1) x) :=
      funext fun x => partial_sum (wave (z x)) (fun i => f i x) r
    rw [eq]
    have h := controlled_sum (Finset.range r) (by positivity : 0 ≤ 2*(8*H*L)*(4*G))
      (fun i x => (∑ l ∈ Finset.range (i+1), wave (z x) l) * (f i x - f (i+1) x))
      (fun i _ => (primitive z ph hl cz j _).prod (b2 i))
    apply (((primitive z ph hl cz j r).prod (b1 r)).add h).weaken
    rw [Finset.card_range]
    have hx : G*N/((N:ℝ)-j.val) ≤ G*N := div_le_self (by positivity) (rem j)
    calc
      _ ≤ 2*(8*H*L)*(G*N) + (2*N)*(2*(8*H*L)*(4*G)) := by gcongr
      _ ≤ _ := by field_simp; norm_num
  have cd : Controlled (fun x => v * ∑ i ∈ Finset.range r, f i x) (4*H*G*N) := by
    apply ((controlled_sum _ (by positivity : 0 ≤ G*N/((N:ℝ)-j.val)) f
      (fun i _ => b1 i)).scale v hv).weaken
    rw [Finset.card_range]
    field_simp
    nlinarith [mixed j hj]
  have eq : (fun x => ∑ i ∈ Finset.range r, Real.sin (b-i*angle j) *
      ((v + (1+v)*wave (z x) i)*accum G x j i)) =
      fun x => v*(∑ i ∈ Finset.range r, f i x) + (1+v)*(∑ i ∈ Finset.range r, wave (z x) i * f i x) := by
    funext x
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    unfold f S
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply (cd.add (cw.scale _ av)).weaken
  field_simp
  linarith

end CradleFast

namespace CradleFast

open CradleInverse
variable {N : ℕ}

theorem advance (j : Fin N) (hj : j ∈ band N) (r : ℕ) (f : ℕ → ℝ) :
    let β := (Real.cos (angle j)-(j.val:ℝ)/N)/Real.sin (angle j)
    |β| ≤ 3 ∧
      response (angle j) f (r+1) - (j.val:ℝ)/N * response (angle j) f r =
       2*Real.cos (angle j) *
        ((∑ i ∈ Finset.range (r+1), Real.sin (r*angle j+Real.pi/2-i*angle j) * f i) +
         β*(∑ i ∈ Finset.range (r+1), Real.sin (r*angle j-i*angle j)*f i)) := by
  let t := angle j
  have pj := pos hj
  have pn : 0 < (N:ℝ) := by linarith [rem j]
  have pk : 0 < (N:ℝ)-j.val := by linarith [rem j]
  have pt : 0 < Real.sin t := (middle j hj).2.2
  let ρ := (j.val:ℝ)/N
  have h : 1-ρ ≤ Real.sin t := by
    have u : t ≤ Real.pi/2 := by unfold t angle; field_simp; linarith
    have p : 0 < t := by unfold t angle; positivity
    apply le_trans _ (Real.mul_le_sin p.le u)
    unfold ρ t angle
    field_simp
    linarith
  have d : |Real.cos t-1| ≤ 2*((N:ℝ)-j.val)/N := by
    have z := Real.abs_cos_sub_cos_le t 0
    rw [Real.cos_zero,sub_zero] at z
    exact z.trans (middle j hj).1
  let β := (Real.cos t-ρ)/Real.sin t
  constructor
  · change |β| ≤ 3
    unfold β
    rw [abs_div,abs_of_pos pt,div_le_iff₀ pt]
    have e : 1-ρ = ((N:ℝ)-j.val)/N := by unfold ρ; field_simp
    have q : 0 ≤ 1-ρ := e.symm ▸ (by positivity : 0 ≤ ((N:ℝ)-j.val)/N)
    rw [show 2*((N:ℝ)-j.val)/N = 2*(1-ρ) by rw [e]; ring] at d
    rw [abs_le]
    constructor <;> linarith [abs_le.mp d |>.1,abs_le.mp d |>.2]
  · let S := fun m i : ℕ => Real.sin (((m:ℝ)-i)*t)*f i
    have er : (∑ i ∈ Finset.range r, S r i) = ∑ i ∈ Finset.range (r+1), S r i := by
      rw [Finset.sum_range_succ]
      simp [S]
    change 2*Real.cos t/Real.sin t * (∑ i ∈ Finset.range (r+1), S (r+1) i) -
        ρ * (2*Real.cos t/Real.sin t * ∑ i ∈ Finset.range r, S r i) = _
    rw [er]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change 2*Real.cos t/Real.sin t * S (r+1) i - ρ * (2*Real.cos t/Real.sin t * S r i) =
      2*Real.cos t*(Real.sin (r*t+Real.pi/2-i*t)*f i + β*(Real.sin (r*t-i*t)*f i))
    unfold S β
    push_cast
    rw [show ((r:ℝ)+1-i)*t = (r*t-i*t)+t by ring,
      show (r:ℝ)*t+Real.pi/2-i*t = (r*t-i*t)+Real.pi/2 by ring,
      Real.sin_add_pi_div_two, Real.sin_add,sub_mul]
    field_simp
    ring

theorem force (z : (Idx N → ℝ) → Fin N → ℝ) {H L G : ℝ} (ph : 0 < H)
    (hl : 1 + Real.log N ≤ L) (lp : 1 ≤ L) (pg : 0 < G)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (j : Fin N) (hj : j ∈ band N) (r : ℕ) (hr : r < 2*N) (v : ℝ)
    (hv : |v| ≤ H/j.val) (av : |1+v| ≤ 2) :
    let f := fun x (i : ℕ) => (v+(1+v)*wave (z x) i) *
      (Real.sin (i*angle j) + accum G x j i)
    Controlled (fun x => response (angle j) (f x) (r+1) -
      (j.val:ℝ)/N * response (angle j) (f x) r) (1600*H*L + 6400*H*L*G*N) := by
  intro f
  let P := fun b x => ∑ i ∈ Finset.range (r+1), Real.sin (b-i*angle j)*f x i
  have c (b : ℝ) : Controlled (P b) (100*H*N*L/j.val + 400*H*L*G*N) := by
    have h := (lin z ph hl lp cz j hj (r+1) hr b v hv av).add
      (nonlinear z ph hl lp pg cz j hj (r+1) hr b v hv av)
    convert h using 1
    funext x
    unfold P f
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have pj := pos hj
  have pn : 0 < (N:ℝ) := by linarith [rem j]
  have pl : 0 < L := by linarith
  let β := (Real.cos (angle j)-(j.val:ℝ)/N)/Real.sin (angle j)
  have e : (fun x => response (angle j) (f x) (r+1) -
      (j.val:ℝ)/N * response (angle j) (f x) r) =
      fun x => 2*Real.cos (angle j) * (P (r*angle j+Real.pi/2) x + β * P (r*angle j) x) := by
    funext x
    exact (advance j hj r (f x)).2
  rw [e]
  apply (((c _).add ((c _).scale _ (advance j hj r (fun _ => 0)).1)).scale _
    (middle j hj).2.1).weaken
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show (j.val:ℝ) ≤ N by linarith [rem j]) pg.le]

end CradleFast

namespace CradleFast

open CradleInverse

variable {N : ℕ}

theorem solve {H L : ℝ} (hn : 1 ≤ N) (ph : 0 < H) (lp : 1 ≤ L)
    (hl : 1 + Real.log N ≤ L) (sm : 10^12*H*N*L^2 ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ j, |d j| ≤ H) (hd' : ∀ j ∈ band N, |d j| ≤ H/j.val)
    (hw : ∀ r < 2*N, |wave d r| ≤ 512*H) :
    ∃ z : Fin N → ℝ, (∀ r < 2*N, |wave z r| ≤ 514*H) ∧ ∀ j,
      let A := fun r => d j + (1+d j)*wave z r
      ∃ e : ℕ → ℝ,
        (∀ r < 2*N, e r = response (angle j) (fun i => A i * (Real.sin (i*angle j) + e i)) r) ∧
        (0 < j.val → z j = d j + (-(d j)*z j +
          (1/(N:ℝ)) * ∑ i ∈ Finset.range (2*N), Real.sin (i*angle j) * (A i * e i))) := by
  let Z := H / N
  let G := 100000 * H * L
  have pn : (1:ℝ) ≤ N := by exact_mod_cast hn
  have pn' : (0:ℝ) < N := by linarith
  have pl : 0 < L := by linarith
  have pz : 0 < Z := by unfold Z; positivity
  have pg : 0 < G := by unfold G; positivity
  have sz : Z ≤ H := div_le_self ph.le pn
  have h2 : H*N*L ≤ H*N*L^2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ lp (by decide)) (by positivity)
  have h1 : H*N ≤ H*N*L := le_mul_of_one_le_right (by positivity) lp
  have sh : H ≤ 1 := by linarith [le_mul_of_one_le_right ph.le pn]
  let S := fun (j : Fin N) (i : ℕ) => Real.sin (i*angle j)
  let A := mismatch d Z
  let E := accum (N := N) G
  let z := offset d Z
  have cz (j) (hj : j ∈ band N) : Controlled (fun x => z x j) (2*H/j.val) := by
    have pj := pos hj
    apply ((constant _ (hd' j hj)).add
      ((coord (ι := Idx N) (.inl j)).scale Z (abs_of_pos pz).le)).weaken
    unfold Z
    field_simp
    linarith [rem j]
  have av (j) : |1+d j| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hd j])
  let T := fun (j : Fin N) (x : Idx N → ℝ) =>
    -(d j) * z x j +
      (1/(N:ℝ)) * ∑ i ∈ Finset.range (2*N), S j i * (A x j i * E x j i)
  let U := fun (j : Fin N) (x : Idx N → ℝ) (r : ℕ) =>
    response (angle j) (fun i => A x j i * (S j i + E x j i)) r
  have ct (j : Fin N) (hj : j ∈ band N) : Controlled (fun x => Z⁻¹ * T j x) (1/2) := by
    have cj : Controlled (fun x => z x j) (2*H) := by
      apply ((constant _ (hd j)).add
        ((coord (ι := Idx N) (.inl j)).scale Z (abs_of_pos pz).le)).weaken
      linarith
    have a := nonlinear z ph hl lp pg cz j hj (2*N) le_rfl Real.pi _ (hd' j hj) (av j)
    simp only [Real.sin_pi_sub] at a
    apply ((cj.scale (-(d j)) (by rw [abs_neg]; exact hd j : |-(d j)| ≤ H)).add
      (a.scale _ (abs_of_pos (by positivity : 0 < 1/(N:ℝ))).le)).divide pz
    unfold Z G
    field_simp
    linarith
  have cu (j : Fin N) (hj : j ∈ band N) (r : Fin (2*N)) :
      Controlled (fun x => G⁻¹ * (U j x (r.val+1) - (j.val:ℝ)/N * U j x r.val)) (1/2) := by
    apply (force z ph hl lp pg cz j hj r.val r.isLt _ (hd' j hj) (av j)).divide pg
    unfold G
    field_simp
    linarith
  let F : (Idx N → ℝ) → Idx N → ℝ := fun x =>
    Sum.elim (fun j => if j ∈ band N then Z⁻¹ * T j x else 0)
      (fun p => if p.1 ∈ band N then G⁻¹ * (U p.1 x (p.2.val+1) - (p.1.val:ℝ)/N * U p.1 x p.2.val) else 0)
  obtain ⟨x,hx,hf⟩ := fixed F (by
    rintro (j|⟨j,r⟩)
    · by_cases h : j ∈ band N
      · simpa only [F,Sum.elim_inl,if_pos h] using ct j h
      · simp only [F,Sum.elim_inl,if_neg h]; exact constant _ (by norm_num)
    · by_cases h : j ∈ band N
      · simpa only [F,Sum.elim_inr,if_pos h] using cu j h r
      · simp only [F,Sum.elim_inr,if_neg h]; exact constant _ (by norm_num))
  refine ⟨z x, ?_, ?_⟩
  · intro r hr
    let s := Finset.univ.filter (fun i : Fin N => 0 < i.val)
    have hcard : (s.card:ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
    have eq : wave (z x) r = wave d r +
        2 * ∑ i ∈ s, Z * x (.inl i) * Real.cos (2*r*angle i) := by
      unfold z wave offset s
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
  · intro j
    by_cases hj : j ∈ band N
    · refine ⟨E x j, ?_, fun _ => ?_⟩
      · intro r hr
        change E x j r = U j x r
        induction r with
        | zero => simp [E,accum,U,response]
        | succ r ih =>
          have hr' : r < 2*N := by omega
          have he := congrFun hf (.inr (j,⟨r,hr'⟩))
          simp only [F,Sum.elim_inr,if_pos hj] at he
          change ((j.val:ℝ)/N)*E x j r + err G x j r = U j x (r+1)
          rw [ih hr',err,dif_pos hr',←he,mul_inv_cancel_left₀ pg.ne']
          ring
      · have he := congrFun hf (.inl j)
        simp only [F,Sum.elim_inl,if_pos hj] at he
        change d j + Z * x (.inl j) = d j + T j x
        rw [← he, mul_inv_cancel_left₀ pz.ne']
    · have zero : j.val = 0 := by simpa [band] using hj
      refine ⟨fun _ => 0,?_, fun h => by omega⟩
      intro r hr
      rw [response,(ang j).2.2,zero]
      simp

end CradleFast

theorem cradle_inverse_sine_partial_sums {N : ℕ} (hn : 1 ≤ N) {H : ℝ} (ph : 0 < H)
    (small : 10^12*H*N*(1+Real.log N)^2 ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ j, |d j| ≤ H)
    (hd' : ∀ j, 0 < j.val → |d j| ≤ H/j.val)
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
  have lp : 1 ≤ 1 + Real.log N := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))
  obtain ⟨z,hz,he⟩ := CradleFast.solve hn ph lp le_rfl small d hd
    (fun i hi => hd' i (Finset.mem_filter.mp hi).2) w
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
      specialize heq hj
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
