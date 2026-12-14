import AFTD.Prelude
import AFTD.Kb.Physics.CradleInverseSinePerturbation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# cradle_inverse_sine_resolvent

Topic: classical_mechanics   Node: b9a5874ac3c9

Provenance: helper lemma. AFTD argument for OP-3551, proposed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper constructs perfect spring chains for prescribed odd gaps without a uniform bound on the component ratios. Related weakly varying quantum spin chains appear in arXiv:quant-ph/0501007. The earlier AFTD theorem perfect_cradle_near_linear_gap_budget needs a budget at least 10¹³N(1+log N)². An inverse estimate for the doubled Dirichlet recurrence with a length-independent threshold on HN.

Let N≥1 be natural, H>0, 10¹²HN≤1. Let d on Fin N satisfy |d_j|≤H/j for j>0 and |∑_{0<j<N} d_j cos(jt)|≤256H for every real 0≤t≤8. Then there exists a real sequence b with |b_r−1|≤514H for r<2N and b_r=b_s for r+s=2N. For every j in Fin N there exists a sequence x with x₀=x_{2N}=0, x₁>0 and x_{r+2}+x_r=2 sin(jπ/(2N))(1+d_j)b_{r+1}x_{r+1} for r+2≤2N.
-/

namespace CradleLinear

open Finset

noncomputable def T (N : ℕ) : Finset ℤ := Ioo (-(N:ℤ)) (N:ℤ)
noncomputable def w (s t : ℤ) : ℝ := 1 + |(t:ℝ)+s|
noncomputable def J (j : ℤ) : ℝ := 1 + |(j:ℝ)|
noncomputable def G (j t : ℤ) : ℝ := 1 + J j / w (-j) t
noncomputable def E (j t : ℤ) : ℝ := G j t ^ 2 / w j t

theorem wp (s t) : 0 < w s t := by unfold w; positivity
theorem gp (s t) : 0 < G s t := by unfold G J w; positivity
theorem ep (s t) : 0 < E s t := div_pos (sq_pos_of_pos (gp s t)) (wp s t)

theorem unit_square (B : Finset ℕ) : ∑ t ∈ B, (1/((t:ℝ)+1))^2 ≤ 2 := by
  let b := B.sup id + 1
  have sub : B ⊆ range b := fun i hi => mem_range.mpr (Nat.lt_succ_of_le
    (show i ≤ B.sup id from le_sup (f := id) hi))
  let f (i : ℕ) := 2/((i:ℝ)+1)
  calc
    _ ≤ ∑ t ∈ range b, (1/((t:ℝ)+1))^2 := sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => sq_nonneg _)
    _ ≤ ∑ t ∈ range b, (f t - f (t+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold f
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      unfold f
      norm_num
      positivity

theorem square (S : Finset ℤ) (s : ℤ) : ∑ t ∈ S, (1/w s t)^2 ≤ 4 := by
  let f (t : ℤ) := (t+s).natAbs
  have half (A : Finset ℤ) (hi : Set.InjOn f A) :
      ∑ t ∈ A, (1/w s t)^2 ≤ 2 := by
    have h := unit_square (A.image f)
    rw [sum_image hi] at h
    simpa [f,w,add_comm (1:ℝ)] using h
  rw [←sum_filter_add_sum_filter_not S (fun t => 0 ≤ t+s)]
  apply le_trans _ (show (2:ℝ)+2 ≤ 4 by norm_num)
  apply add_le_add <;> apply half <;> intro a ha b hb h <;>
    simp only [mem_coe,mem_filter,f] at ha hb h <;> omega

variable {N : ℕ} {j t : ℤ}

theorem span (ht : t ∈ T N) : |(t:ℝ)|+1 ≤ N := by
  rw [T,mem_Ioo] at ht
  exact_mod_cast (show |t|+1 ≤ (N:ℤ) by rw [abs_eq_max_neg]; omega)

theorem size (hj : j ∈ T N) (ht : t ∈ T N) :
    w (-j) t * G j t ≤ 3*N ∧ G j t ^ 2 ≤ 4*N*J j := by
  have a := span hj
  have b := span ht
  have c := abs_add_le (t:ℝ) (-(j:ℝ))
  rw [abs_neg] at c
  have r : w (-j) t ≤ 2*N := by unfold w; push_cast; linarith
  have l : 1 ≤ w (-j) t := le_add_of_nonneg_right (abs_nonneg _)
  have p : 1 ≤ J j := le_add_of_nonneg_right (abs_nonneg _)
  have q : J j ≤ N := by unfold J; linarith
  constructor
  · unfold G
    rw [mul_add,mul_one,mul_div_cancel₀ _ (wp _ _).ne']
    linarith
  · have u : G j t ≤ 2*J j := by
      unfold G
      linarith [div_le_self (show 0 ≤ J j by linarith) l]
    nlinarith [sq_le_sq₀ (gp j t).le (by linarith : 0 ≤ 2*J j) |>.mpr u,
      mul_le_mul_of_nonneg_right q (show 0 ≤ J j by linarith)]

theorem row_square (S : Finset ℤ) (j : ℤ) : ∑ t ∈ S, (G j t / w j t)^2 ≤ 50 := by
  have u (t : ℤ) : G j t / w j t ≤ 1/w (-j) t + 2*(1/w j t) := by
    have a : J j ≤ w (-j) t + w j t := by
      have e := abs_sub_le ((t:ℝ)+j) 0 ((t:ℝ)+ -(j:ℝ))
      rw [sub_zero,zero_sub,abs_neg,show (t:ℝ)+j-(t+ -j) = 2*j by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
      unfold J w
      push_cast
      linarith [abs_nonneg (j:ℝ)]
    have p := wp (-j) t
    have q := wp j t
    unfold G
    field_simp
    linarith
  calc
    _ ≤ ∑ t ∈ S, (2*(1/w (-j) t)^2 + 8*(1/w j t)^2) := by
      refine sum_le_sum fun t _ => ?_
      have a := pow_le_pow_left₀ (div_nonneg (gp _ _).le (wp _ _).le) (u t) 2
      nlinarith [sq_nonneg (1/w (-j) t - 2*(1/w j t))]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith [square S (-j),square S j]

end CradleLinear

namespace CradleLinear

open Finset
variable {N : ℕ} {j t : ℤ}

theorem E_total (hj : j ∈ T N) : ∑ t ∈ T N, E j t ≤ 300*N := by
  have p := (show (0:ℝ) < N by linarith [span hj,abs_nonneg (j:ℝ)])
  calc
    _ ≤ ∑ t ∈ T N, 3*(N:ℝ)*((1/w (-j) t)^2 + (G j t / w j t)^2) := by
      refine sum_le_sum fun t ht => ?_
      have a : G j t ≤ 3*(N:ℝ)*(1/w (-j) t) := by
        rw [←mul_div_assoc,mul_one,le_div_iff₀ (wp _ _),mul_comm]
        exact (size hj ht).1
      have u := mul_le_mul_of_nonneg_right a (div_nonneg (gp j t).le (wp j t).le)
      unfold E
      have v := mul_nonneg p.le (sq_nonneg (1/w (-j) t-G j t/w j t))
      have b := mul_nonneg p.le (sq_nonneg (1/w (-j) t+G j t/w j t))
      simp only [div_eq_mul_inv] at u v b ⊢
      linarith only [u,v,b]
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (square (T N) (-j)) (row_square (T N) j)) p.le]

theorem shifted (hj : j ∈ T N) (s : ℤ) :
    ∑ t ∈ T N, E j t / w s t ≤ 1000*N/w s j := by
  rw [le_div_iff₀ (wp _ _),sum_mul]
  calc
    _ ≤ ∑ t ∈ T N, (E j t + 3*(N:ℝ)*((G j t/w j t)^2+(1/w s t)^2)) := by
      refine sum_le_sum fun t ht => ?_
      have a : w s j ≤ w s t + w (-j) t := by
        unfold w
        push_cast
        have c := abs_add_le ((t:ℝ)+s) ((j:ℝ)-t)
        rw [show (t:ℝ)+s+(j-t)=j+s by ring,abs_sub_comm,sub_eq_add_neg] at c
        linarith
      have h := mul_le_mul_of_nonneg_left a (div_nonneg (ep j t).le (wp s t).le)
      have u := mul_le_mul_of_nonneg_right (size hj ht).1
        (mul_nonneg (div_nonneg (gp j t).le (wp j t).le) (div_nonneg zero_le_one (wp s t).le))
      have b : E j t/w s t*w s t=E j t := div_mul_cancel₀ _ (wp _ _).ne'
      rw [mul_add,b] at h
      apply h.trans
      apply add_le_add le_rfl
      unfold E
      have p : (0:ℝ) ≤ N := by positivity
      have v := mul_nonneg p (sq_nonneg (G j t/w j t - 1/w s t))
      have b := mul_nonneg p (sq_nonneg (G j t/w j t + 1/w s t))
      simp only [div_eq_mul_inv] at u v b ⊢
      linarith only [u,v,b]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_add_distrib]
      nlinarith [E_total hj, mul_le_mul_of_nonneg_left
        (add_le_add (row_square (T N) j) (square (T N) s)) (Nat.cast_nonneg (α := ℝ) N)]

theorem diag (S : Finset ℤ) (j : ℤ) : ∑ t ∈ S, E j t / w j t ≤ 50 := by
  convert row_square S j using 1
  refine sum_congr rfl fun t _ => ?_
  unfold E
  ring

end CradleLinear

namespace CradleLinear

open Finset
variable {N : ℕ} {j t : ℤ}
noncomputable def θ (N : ℕ) (j : ℤ) := ((N:ℝ) - j) * Real.pi / (2*N)
noncomputable def L (N : ℕ) (j : ℤ) := 2 * Real.cos (θ N j)
noncomputable def S (N : ℕ) (j : ℤ) (r : ℕ) := Real.sin (r * θ N j)

theorem wave_rate (pn : 0 < (N:ℝ)) (j : ℤ) :
    L N j = 2 * Real.sin ((j:ℝ) * Real.pi / (2*N)) := by
  unfold L θ
  rw [show ((N:ℝ)-j)*Real.pi/(2*N) = Real.pi/2-j*Real.pi/(2*N) by field_simp,
    Real.cos_pi_div_two_sub]

theorem half_sin (pn : 0 < (N:ℝ)) (u : ℝ) (p : |u| ≤ 2*N) :
    |u|/(2*N) ≤ |Real.sin (u*Real.pi/(4*N))| := by
  have a : |u| *Real.pi/(4*N) ≤ Real.pi/2 := by
    field_simp
    linarith
  have b := Real.mul_le_sin (by positivity) a
  have c : Real.sin (|u| *Real.pi/(4*N)) ≤ |Real.sin (u*Real.pi/(4*N))| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    rw [abs_of_nonpos h,neg_mul,neg_div,Real.sin_neg]
    exact neg_le_abs _
  apply le_trans _ (b.trans c)
  have pp := Real.pi_pos
  field_simp
  linarith

theorem rate_diff (hj : j ∈ T N) (ht : t ∈ T N) :
    |(t:ℝ)-j| * (2*N-|(t:ℝ)+j|) / (N:ℝ)^2 ≤ |L N t - L N j| := by
  have pj := span hj
  have pt := span ht
  have pn : 0 < (N:ℝ) := by linarith [abs_nonneg (j:ℝ)]
  have a : |(t:ℝ)-j| ≤ 2*N := by linarith [abs_sub (t:ℝ) (j:ℝ)]
  have b : |(t:ℝ)+j| ≤ 2*N := by linarith [abs_add_le (t:ℝ) (j:ℝ)]
  have c := half_sin pn _ a
  have d : (2*N-|(t:ℝ)+j|)/(2*N) ≤ |Real.cos (((t:ℝ)+j)*Real.pi/(4*N))| := by
    have v := half_sin pn (2*N-|(t:ℝ)+j|)
      (by rw [abs_of_nonneg (sub_nonneg.mpr b)]; linarith [abs_nonneg ((t:ℝ)+j)])
    rw [abs_of_nonneg (sub_nonneg.mpr b),
      show (2*N-|(t:ℝ)+j|)*Real.pi/(4*N) = Real.pi/2 - |(t:ℝ)+j| *Real.pi/(4*N)
        by field_simp; ring,Real.sin_pi_div_two_sub] at v
    rcases le_total 0 ((t:ℝ)+j) with h|h
    · rw [abs_of_nonneg h]; rwa [abs_of_nonneg h] at v
    rw [abs_of_nonpos h]; rwa [abs_of_nonpos h,neg_mul,neg_div,Real.cos_neg] at v
  have e : L N t - L N j = 4 * (Real.sin (((t:ℝ)-j)*Real.pi/(4*N)) *
      Real.cos (((t:ℝ)+j)*Real.pi/(4*N))) := by
    rw [wave_rate pn, wave_rate pn, ←mul_sub,Real.sin_sub_sin]
    rw [show ((t:ℝ)*Real.pi/(2*N)+j*Real.pi/(2*N))/2 = (t+j)*Real.pi/(4*N) by ring,
        show ((t:ℝ)*Real.pi/(2*N)-j*Real.pi/(2*N))/2 = (t-j)*Real.pi/(4*N) by ring]
    ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul c d
    (div_nonneg (sub_nonneg.mpr b) (by positivity)) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 4))
  field_simp
  linarith

theorem resolvent (hj : j ∈ T N) (ht : t ∈ T N) (ne : t ≠ j) :
    L N t - L N j ≠ 0 ∧ |L N j / (L N t - L N j)| ≤ 32*G j t ^ 2 := by
  have a := span hj
  have b := span ht
  have pn : 0 < (N:ℝ) := by linarith [abs_nonneg (j:ℝ)]
  let u := |(t:ℝ)-j|
  let v := 2*N-|(t:ℝ)+j|
  have pu : 1 ≤ u := by
    unfold u; exact_mod_cast (show 1 ≤ |t-j| by rw [abs_eq_max_neg]; omega)
  have du : u ≤ v := by
    unfold u v
    have x := le_abs_self (j:ℝ)
    have y := le_abs_self (t:ℝ)
    have l := neg_le_abs (j:ℝ)
    have r := neg_le_abs (t:ℝ)
    rw [abs_eq_max_neg,abs_eq_max_neg,le_sub_iff_add_le] 
    simp only [max_le_iff,add_max,max_add]
    constructor <;> constructor <;> linarith
  have pv : (N:ℝ) ≤ v+|(j:ℝ)| := by
    unfold v; linarith [abs_add_le (t:ℝ) (j:ℝ)]
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have ll : |L N j| ≤ 4*|(j:ℝ)|/N := by
    rw [wave_rate pn,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
      (by norm_num : (0:ℝ) ≤ 2))
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (show 0 < 2*(N:ℝ) by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg (j:ℝ))]
  have e : u*v/(N:ℝ)^2 ≤ |L N t-L N j| := rate_diff hj ht
  have p : 0 < |L N t-L N j| := lt_of_lt_of_le (by positivity) e
  refine ⟨abs_pos.mp p,?_⟩
  have b1 : |(j:ℝ)|/u ≤ 2*G j t := by
    have eq : w (-j) t = 1+u := by unfold w u; push_cast; rw [sub_eq_add_neg]
    unfold G J
    rw [eq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right pu (abs_nonneg (j:ℝ))]
  have b2 : (N:ℝ)/v ≤ 3*G j t := by
    have s := div_le_div_of_nonneg_left (abs_nonneg (j:ℝ)) u0 du
    have q : (1:ℝ) ≤ G j t := le_add_of_nonneg_right
      (div_nonneg (by unfold J; positivity) (wp _ _).le)
    have l : (N:ℝ)/v ≤ 1+|(j:ℝ)|/v := by field_simp; linarith
    linarith
  rw [abs_div]
  calc
    _ ≤ (4*|(j:ℝ)|/N)/(u*v/N^2) := by gcongr
    _ = 4*(|(j:ℝ)|/u)*((N:ℝ)/v) := by field_simp
    _ ≤ 4*(2*G j t)*(3*G j t) := by have := gp j t; gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (G j t)]

end CradleLinear

namespace CradleLinear

open Finset CradleInverse

variable {N : ℕ}

def band (N : ℕ) := univ.filter (fun i : Fin N => 0 < i.val)

noncomputable def δ (a b : ℤ) : ℝ := if b=a then 1 else 0

noncomputable def part (z : Fin N → ℝ) (f : Fin N → ℤ) (s : ℤ) :=
  ∑ l ∈ band N, z l * δ s (f l)

noncomputable def M (z : Fin N → ℝ) (s t : ℤ) :=
  part z (fun l => t+2*((N:ℤ)-l.val)) s + part z (fun l => t-2*((N:ℤ)-l.val)) s -
    (part z (fun l => 2*(l.val:ℤ)-t) s + part z (fun l => -2*(l.val:ℤ)-t) s)

theorem delta_sum (S : Finset ℤ) (f : ℤ → ℝ) (u : ℤ) :
    ∑ i ∈ S, δ i u * f i = if u ∈ S then f u else 0 := by
  simp [δ,ite_mul]

theorem part_sum (z : Fin N → ℝ) (f : Fin N → ℤ) (v : ℤ → ℝ) :
    ∑ i ∈ T N, part z f i * v i =
      ∑ l ∈ band N, z l * (if f l ∈ T N then v (f l) else 0) := by
  unfold part
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,delta_sum]

theorem main_diagonal (z : Fin N → ℝ) (j : Fin N) (hj : 0 < j.val) :
    M z j.val j.val = -z j := by
  have a : part z (fun l => j.val+2*((N:ℤ)-l.val)) j.val = 0 := by
    refine sum_eq_zero fun l _ => ?_
    rw [δ,if_neg (by dsimp; omega),mul_zero]
  have b : part z (fun l => j.val-2*((N:ℤ)-l.val)) j.val = 0 := by
    refine sum_eq_zero fun l _ => ?_
    rw [δ,if_neg (by dsimp; omega),mul_zero]
  have c : part z (fun l => 2*(l.val:ℤ)-j.val) j.val = z j := by
    unfold part
    rw [sum_eq_single j]
    · rw [δ,if_pos (by dsimp; omega),mul_one]
    · intro l _ h
      rw [δ,if_neg (by dsimp; omega),mul_zero]
    · simp [band,hj]
  have d : part z (fun l => -2*(l.val:ℤ)-j.val) j.val = 0 := by
    refine sum_eq_zero fun l _ => ?_
    rw [δ,if_neg (by dsimp; omega),mul_zero]
  rw [M,a,b,c,d]; ring

variable {ι : Type} [Fintype ι] {H : ℝ}

theorem part_bound (ph : 0 < H) (z : (ι → ℝ) → Fin N → ℝ)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val))
    (f : Fin N → ℤ) (inj : Function.Injective f) (s t : ℤ)
    (small : ∀ i ∈ band N, f i = s → |t+s| ≤ 2*(i.val:ℤ)) :
    Controlled (fun x => part (z x) f s) (6*H/w s t) := by
  have p := wp s t
  by_cases h : ∃ l ∈ band N, f l = s
  · obtain ⟨l,hl,e⟩ := h
    have a : (fun x => part (z x) f s) = fun x => z x l := by
      funext x
      unfold part
      rw [sum_eq_single_of_mem _ hl]
      · simp [δ,e]
      · intro i _ ne; simp [δ,←e,inj.ne ne]
    rw [a]
    apply (cz l hl).weaken
    have u : 1 ≤ (l.val:ℝ) := by exact_mod_cast (mem_filter.mp hl).2
    have d : |(t:ℝ)+s| ≤ 2*(l.val:ℝ) := by exact_mod_cast small l hl e
    have c : w s t ≤ 3*l.val := by unfold w; linarith
    have pl : 0 < (l.val:ℝ) := by linarith
    field_simp
    linarith
  · push Not at h
    have a : (fun x => part (z x) f s) = fun _ => 0 := by
      funext x
      exact sum_eq_zero fun l hl => by simp [δ,h l hl]
    rw [a]
    exact constant _ (by rw [abs_zero]; positivity)

theorem matrix_bound (ph : 0 < H) (z : (ι → ℝ) → Fin N → ℝ)
    (cz : ∀ l ∈ band N, Controlled (fun x => z x l) (2*H/l.val)) (s t : ℤ)
    (hs : s ∈ T N) (ht : t ∈ T N) :
    Controlled (fun x => M (z x) s t) (24*H/w s t) := by
  simp only [T,mem_Ioo] at hs ht
  have a := part_bound ph z cz (fun l => t+2*((N:ℤ)-l.val))
    (fun i j h => Fin.ext (by dsimp at h; omega)) s t (fun i _ e => by rw [abs_eq_max_neg]; omega)
  have b := part_bound ph z cz (fun l => t-2*((N:ℤ)-l.val))
    (fun i j h => Fin.ext (by dsimp at h; omega)) s t (fun i _ e => by rw [abs_eq_max_neg]; omega)
  have c := part_bound ph z cz (fun l => 2*(l.val:ℤ)-t)
    (fun i j h => Fin.ext (by dsimp at h; omega)) s t (fun i _ e => by rw [abs_eq_max_neg]; omega)
  have d := part_bound ph z cz (fun l => -2*(l.val:ℤ)-t)
    (fun i j h => Fin.ext (by dsimp at h; omega)) s t (fun i _ e => by rw [abs_eq_max_neg]; omega)
  have h := (a.add b).add ((c.add d).scale (-1) (by norm_num : |(-1:ℝ)| ≤ 1))
  convert h using 1
  · funext x; unfold M; ring
  · ring

end CradleLinear

namespace CradleLinear
open Finset CradleInverse

variable {N : ℕ}

theorem fold_plus (u : ℤ) (lo : -(N:ℤ)<u) (hi : u < 3*(N:ℤ)) (r : ℕ) :
    S N u r = (if u ∈ T N then S N u r else 0) -
      (if 2*(N:ℤ)-u ∈ T N then S N (2*N-u) r else 0) := by
  have a : S N (2*N-u) r = -S N u r := by
    unfold S θ
    push_cast
    rw [show (N:ℝ)-(2*N-u) = -((N:ℝ)-u) by ring,neg_mul,neg_div,mul_neg,Real.sin_neg]
  rw [a]
  rcases lt_trichotomy u (N:ℤ) with h|h|h
  · rw [if_pos (show u ∈ T N by simp only [T,mem_Ioo]; omega),
        if_neg (show 2*(N:ℤ)-u ∉ T N by simp only [T,mem_Ioo]; omega),sub_zero]
  · subst u; simp [S,θ,T]
  · rw [if_neg (show u ∉ T N by simp only [T,mem_Ioo]; omega),
        if_pos (show 2*(N:ℤ)-u ∈ T N by simp only [T,mem_Ioo]; omega)]
    ring

theorem fold_minus (pn : (0:ℝ) < N) (u : ℤ) (lo : -3*(N:ℤ)<u) (hi : u < (N:ℤ)) (r : ℕ) :
    S N u r = (if u ∈ T N then S N u r else 0) -
      (if -2*(N:ℤ)-u ∈ T N then S N (-2*N-u) r else 0) := by
  have a : S N (-2*N-u) r = -S N u r := by
    unfold S θ
    push_cast
    rw [show (r:ℝ)*(((N:ℝ)-(-2*N-u))*Real.pi/(2*N)) =
         -(r*(((N:ℝ)-u)*Real.pi/(2*N))) + r*(2*Real.pi) by field_simp; ring,
        Real.sin_add_nat_mul_two_pi,Real.sin_neg]
  rw [a]
  rcases lt_trichotomy u (-(N:ℤ)) with h|h|h
  · rw [if_neg (show u ∉ T N by simp only [T,mem_Ioo]; omega),
        if_pos (show -2*(N:ℤ)-u ∈ T N by simp only [T,mem_Ioo]; omega)]
    ring
  · subst u
    have h0 : S N (-(N:ℤ)) r = 0 := by
      unfold S θ; push_cast
      rw [show ((N:ℝ)- -N)*Real.pi/(2*N) = Real.pi by field_simp; ring,Real.sin_nat_mul_pi]
    simp [h0]
  · rw [if_pos (show u ∈ T N by simp only [T,mem_Ioo]; omega),
        if_neg (show -2*(N:ℤ)-u ∉ T N by simp only [T,mem_Ioo]; omega),sub_zero]

theorem action (z : Fin N → ℝ) (t : ℤ) (ht : t ∈ T N) (r : ℕ) :
    wave z r * S N t r = ∑ s ∈ T N, M z s t * S N s r := by
  simp only [T,mem_Ioo] at ht
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold wave M
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [part_sum,part_sum,part_sum,part_sum]
  simp only [mul_assoc,Finset.sum_mul,Finset.mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr (show _ = band N from rfl) fun l _ => ?_
  have h : S N (t+2*((N:ℤ)-l.val)) r + S N (t-2*((N:ℤ)-l.val)) r =
      2*Real.cos (2*r*angle l) * S N t r := by
    have a : θ N (t+2*((N:ℤ)-l.val)) = θ N t - 2*angle l := by
      unfold θ angle; push_cast; ring
    have b : θ N (t-2*((N:ℤ)-l.val)) = θ N t + 2*angle l := by
      unfold θ angle; push_cast; ring
    unfold S
    rw [a,b,mul_sub,mul_add,Real.sin_add,Real.sin_sub,show (r:ℝ)*(2*angle l) = 2*r*angle l by ring]
    ring
  rw [fold_plus (t+2*((N:ℤ)-l.val)) (by omega) (by omega),
    fold_minus pn (t-2*((N:ℤ)-l.val)) (by omega) (by omega),
    show 2*(N:ℤ)-(t+2*(N-l.val))=2*l.val-t by ring,
    show -2*(N:ℤ)-(t-2*(N-l.val))= -2*l.val-t by ring] at h
  rw [←mul_assoc 2 (r:ℝ) (angle l)]
  linear_combination -z l*h

end CradleLinear

namespace CradleLinear
open Finset CradleInverse

variable {N : ℕ}
abbrev Box (N : ℕ) := Fin N ⊕ (Fin N × ↥(T N))
noncomputable def err (H : ℝ) (x : Box N → ℝ) (j : Fin N) (s : ℤ) :=
  if h : s ∈ T N then (10000 * H * E j.val s) * x (.inr (j,⟨s,h⟩)) else 0

noncomputable def spec (H : ℝ) (d : Fin N → ℝ) (x : Box N → ℝ) (l : Fin N) :=
  d l + H/N*x (.inl l)

noncomputable def conv (H : ℝ) (d : Fin N → ℝ) (j : Fin N) (s : ℤ) (x : Box N → ℝ) :=
  ∑ t ∈ T N, M (spec H d x) s t * err H x j t

theorem inside (j : Fin N) : (j.val:ℤ) ∈ T N := by
  simp only [T,mem_Ioo]
  omega

variable {H : ℝ} {d : Fin N → ℝ}

theorem bound_err (ph : 0 < H) (j : Fin N) (s : ℤ) (hs : s ∈ T N) :
    Controlled (fun x => err H x j s) (10000 * H * E j.val s) := by
  have p := ep (j.val:ℤ) s
  simpa [err,hs] using (coord (ι := Box N) (.inr (j,⟨s,hs⟩))).scale (10000*H*E j.val s)
    (abs_of_pos (by positivity : 0 < 10000*H*E j.val s)).le

theorem bound_spec (ph : 0 < H) (hd : ∀ l ∈ band N, |d l| ≤ H/l.val)
    (l : Fin N) (hl : l ∈ band N) :
    Controlled (fun x => spec H d x l) (2*H/l.val) := by
  have a : 0 < (l.val:ℝ) := by exact_mod_cast (mem_filter.mp hl).2
  have b : (l.val:ℝ) < N := by exact_mod_cast l.isLt
  have p := a.trans b
  apply ((constant _ (hd l hl)).add
    ((coord (ι := Box N) (.inl l)).scale (H/N) (abs_of_pos (by positivity : 0 < H/N)).le)).weaken
  field_simp
  linarith

theorem csum {ι κ : Type} [Fintype ι] (S : Finset κ) (f : κ → (ι → ℝ) → ℝ)
    (K : κ → ℝ) (h : ∀ i ∈ S, Controlled (f i) (K i)) :
    Controlled (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, K i) := by
  refine ⟨sum_nonneg (fun i hi => (h i hi).1),fun x hx => ?_,fun x y hx hy => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i hi => (h i hi).2.1 x hx)
  · rw [←sum_sub_distrib,sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i hi => (h i hi).2.2 _ _ hx hy)

theorem bound_conv (ph : 0 < H) (hd : ∀ l ∈ band N, |d l| ≤ H/l.val)
    (j : Fin N) (s : ℤ) (hs : s ∈ T N) :
    Controlled (conv H d j s) (480000 * H^2 * (∑ t ∈ T N, E j.val t / w s t)) := by
  unfold conv
  rw [Finset.mul_sum]
  apply csum
  intro t ht
  apply ((matrix_bound ph _ (bound_spec ph hd) s t hs ht).prod (bound_err ph j t ht)).weaken
  exact le_of_eq (by ring)

theorem bound_source (ph : 0 < H) (hd : ∀ l ∈ band N, |d l| ≤ H/l.val)
    (small : 10^12*H*N ≤ 1) (j : Fin N) (s : ℤ) (hs : s ∈ T N) :
    Controlled (fun x => M (spec H d x) s j.val + conv H d j s x) (25*H / w s j.val) := by
  apply ((matrix_bound ph _ (bound_spec ph hd) s j.val hs (inside j)).add
    (bound_conv ph hd j s hs)).weaken
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (shifted (inside j) s) (by positivity)))
  have p := wp s j.val
  field_simp
  linarith

theorem bound_update (ph : 0 < H) (hd : ∀ l ∈ band N, |d l| ≤ H/l.val)
    (small : 10^12*H*N ≤ 1) (j : Fin N) (hj : j ∈ band N) (s : ℤ) (hs : s ∈ T N)
    (ne : s ≠ j.val) :
    Controlled (fun x => (10000*H*E j.val s)⁻¹ *
      (L N j.val / (L N s-L N j.val) *
       (d j * err H x j s + (1+d j) * (M (spec H d x) s j.val + conv H d j s x)))) (1/2) := by
  have a : 1 ≤ (j.val:ℝ) := by exact_mod_cast (mem_filter.mp hj).2
  have b : (j.val:ℝ) < N := by exact_mod_cast j.isLt
  have pn : 0 < (N:ℝ) := by linarith
  have pj : 0 < (j.val:ℝ) := by linarith
  have l : H ≤ 1 := by nlinarith [le_mul_of_one_le_right ph.le (a.trans b.le)]
  have u : |1+d j| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_one]
    linarith [(hd j hj).trans (div_le_self ph.le a)]
  have g := gp (j.val:ℤ) s
  have e := ep (j.val:ℤ) s
  have p := wp s (j.val:ℤ)
  have t : w s (j.val:ℤ) = w j.val s := by unfold w; rw [add_comm ((j.val:ℤ):ℝ)]
  have r := (resolvent (inside j) hs ne).2
  have q : G j.val s ^ 2 ≤ 8*N*(j.val:ℝ) := by
    have h := (size (inside j) hs).2
    simp only [J,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.val)] at h
    nlinarith
  apply ((((bound_err ph j s hs).scale (d j) (hd j hj)).add
    ((bound_source ph hd small j s hs).scale (1+d j) u)).scale _ r).divide (by positivity)
  unfold E
  rw [← t]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left q ph.le,
    mul_le_mul_of_nonneg_right small pj.le]

end CradleLinear

namespace CradleLinear
open Finset CradleInverse
variable {N : ℕ} {H : ℝ}

theorem solve (ph : 0 < H) (small : 10^12*H*N ≤ 1)
    (d : Fin N → ℝ) (hd : ∀ l ∈ band N, |d l| ≤ H/l.val)
    (hw : ∀ r < 2*N, |wave d r| ≤ 512*H) :
    ∃ z : Fin N → ℝ, (∀ r < 2*N, |wave z r| ≤ 514*H) ∧
      ∀ j ∈ band N, ∃ e : ℤ → ℝ, (∀ s ∈ T N, |e s| ≤ 10000*H*E j.val s) ∧
        ∀ s ∈ T N, (L N s-L N j.val) * e s = L N j.val *
          (d j * (δ s j.val + e s) + (1+d j) *
          (M z s j.val + ∑ t ∈ T N, M z s t * e t)) := by
  let Z := H / N
  let z := spec H d
  let f := fun (x : Box N → ℝ) (j : Fin N) =>
    -(d j) * z x j + (1+d j) * conv H d j j.val x
  let g := fun (x : Box N → ℝ) (j : Fin N) (s : ℤ) =>
    L N j.val / (L N s-L N j.val) *
       (d j * err H x j s + (1+d j) * (M (z x) s j.val + conv H d j s x))
  let F (x : Box N → ℝ) : Box N → ℝ :=
    Sum.elim (fun j => if j ∈ band N then Z⁻¹ * f x j else 0)
      (fun p => if p.1 ∈ band N ∧ p.2.val ≠ p.1.val then
        (10000*H*E p.1.val p.2.val)⁻¹ * g x p.1 p.2.val else 0)
  have cf (j) (hj : j ∈ band N) : Controlled (fun x => Z⁻¹ * f x j) (1/2) := by
    have a : 1 ≤ (j.val:ℝ) := by exact_mod_cast (mem_filter.mp hj).2
    have b : (j.val:ℝ) < N := by exact_mod_cast j.isLt
    have pn : 0 < (N:ℝ) := by linarith
    have l : H ≤ 1 := by nlinarith [le_mul_of_one_le_right ph.le (a.trans b.le)]
    have r : |d j| ≤ H := (hd j hj).trans (div_le_self ph.le a)
    have u : |1+d j| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have cz := (bound_spec ph hd j hj).weaken (div_le_self (by positivity) a)
    have cc := (bound_conv ph hd j j.val (inside j)).weaken
      (mul_le_mul_of_nonneg_left (diag (T N) j.val) (by positivity))
    apply ((cz.scale (-(d j)) (by rwa [abs_neg] : |-(d j)| ≤ H)).add
      (cc.scale _ u)).divide (by unfold Z; positivity)
    unfold Z
    field_simp
    linarith
  obtain ⟨x,hx,hf⟩ := fixed F (by
    rintro (j|⟨j,s⟩)
    · by_cases hj : j ∈ band N
      · simpa only [F,Sum.elim_inl,if_pos hj] using cf j hj
      · simp only [F,Sum.elim_inl,if_neg hj]; exact constant _ (by norm_num)
    · by_cases hs : j ∈ band N ∧ s.val ≠ (j.val:ℤ)
      · simpa only [F,Sum.elim_inr,if_pos hs] using bound_update ph hd small j hs.1 s.val s.property hs.2
      · simp only [F,Sum.elim_inr,if_neg hs]; exact constant _ (by norm_num))
  refine ⟨z x, ?_, ?_⟩
  · intro r hr
    have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have pz : 0 < Z := by unfold Z; positivity
    let s := univ.filter (fun i : Fin N => 0 < i.val)
    have card : (s.card:ℝ) ≤ N := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin N)
    have eq : wave (z x) r = wave d r +
        2 * ∑ i ∈ s, Z * x (.inl i) * Real.cos (2*r*angle i) := by
      unfold z wave spec s Z
      rw [←mul_add,←sum_add_distrib]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    apply (abs_add_le _ _).trans
    have hb : |∑ i ∈ s, Z * x (.inl i) * Real.cos (2*r*angle i)| ≤ H := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ s, Z := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul,abs_mul,abs_of_pos pz]
          exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
            (mul_le_of_le_one_right pz.le ((coord _).2.1 _ hx))
        _ ≤ H := by
          rw [sum_const,nsmul_eq_mul]
          unfold Z
          field_simp
          linarith
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hw r hr]
  intro j hj
  have pn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have pz : 0 < Z := by unfold Z; positivity
  refine ⟨err H x j, fun s hs => (bound_err ph j s hs).2.1 _ hx, fun s hs => ?_⟩
  have h := congrFun hf (.inr (j,⟨s,hs⟩))
  have p := ep (j.val:ℤ) s
  by_cases ne : s = j.val
  · subst s
    have h0 : err H x j j.val = 0 := by
      simp only [F,Sum.elim_inr,ne_eq,not_true_eq_false,and_false,if_false] at h
      rw [err,dif_pos hs,←h,mul_zero]
    have a := congrFun hf (.inl j)
    simp only [F,Sum.elim_inl,if_pos hj] at a
    have u : z x j = d j + f x j := by
      change d j + Z*x (.inl j) = _
      rw [←a,mul_inv_cancel_left₀ pz.ne']
    unfold f conv at u
    rw [main_diagonal _ _ (mem_filter.mp hj).2,δ,if_pos rfl,h0]
    unfold z at *
    linear_combination L N j.val * u
  · simp only [F,Sum.elim_inr,if_pos (And.intro hj ne)] at h
    have u : err H x j s = g x j s := by
      rw [err,dif_pos hs,←h,mul_inv_cancel_left₀ (by positivity)]
    unfold g conv at u
    rw [δ,if_neg (Ne.symm ne),zero_add]
    nth_rw 1 [u]
    rw [←mul_assoc,mul_div_cancel₀ _ (resolvent (inside j) hs ne).1]

end CradleLinear

namespace CradleLinear
open Finset CradleInverse
variable {N : ℕ}

theorem mode (j : ℤ) (r : ℕ) :
    S N j (r+2) + S N j r = L N j * S N j (r+1) := by
  unfold S L
  push_cast
  rw [show ((r:ℝ)+2)*θ N j = (r+1)*θ N j + θ N j by ring,
    show (r:ℝ)*θ N j = (r+1)*θ N j - θ N j by ring,Real.sin_add,Real.sin_sub]
  ring

theorem boundary (pn : 0 < (N:ℝ)) (t : ℤ) : S N t (2*N) = 0 := by
  unfold S θ
  push_cast
  rw [show 2*(N:ℝ)*((N-t)*Real.pi/(2*N)) = (((N:ℤ)-t:ℤ):ℝ)*Real.pi by push_cast; field_simp,
    Real.sin_int_mul_pi]

theorem manufacture (j : Fin N) (a : ℝ) (e : ℤ → ℝ) (z : Fin N → ℝ)
    (he : ∀ s ∈ T N, (L N s-L N j.val)*e s = L N j.val *
          (a*(δ s j.val+e s)+(1+a)*(M z s j.val + ∑ t ∈ T N, M z s t * e t))) :
    let x := fun r => S N j.val r + ∑ t ∈ T N, e t * S N t r
    ∀ r : ℕ, x (r+2) + x r = (L N j.val*(1+a))*(1+wave z (r+1))*x (r+1) := by
  intro x r
  let v (t) := S N t (r+1)
  have p : ∑ s ∈ T N, δ s j.val * v s = v j.val := by rw [delta_sum,if_pos (inside j)]
  have q : ∑ s ∈ T N, (∑ t ∈ T N, M z s t * e t) * v s =
      wave z (r+1) * ∑ t ∈ T N, e t * v t := by
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [mul_left_comm,show wave z (r+1) * v t = _ from action z t ht (r+1),mul_sum]
    exact sum_congr rfl fun _ _ => by unfold v; ring
  have d := action z _ (inside j) (r+1)
  change wave z (r+1)*v j.val = ∑ s ∈ T N, M z s j.val*v s at d
  have u : ∑ s ∈ T N, (L N s-L N j.val)*e s*v s =
      L N j.val * (a*(v j.val + ∑ t ∈ T N, e t*v t) +
      (1+a)*(wave z (r+1)*v j.val + wave z (r+1)*(∑ t ∈ T N, e t*v t))) := by
    rw [←q,d]
    nth_rw 1 [← p]
    simp only [Finset.mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [he s hs]; ring
  calc
    _ = L N j.val*x (r+1) + ∑ s ∈ T N, (L N s-L N j.val)*e s*v s := by
      unfold x
      rw [add_add_add_comm, mode,mul_add,add_assoc]
      congr 1
      rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      unfold v
      rw [←mul_add,mode]
      ring
    _ = _ := by
      rw [u]
      change _*(v j.val + ∑ t ∈ T N, e t*v t) + _ =
        _*(v j.val + ∑ t ∈ T N, e t*v t)
      ring

theorem orient (b x : ℕ → ℝ) (v : ℝ) (h0 : x 0 = 0) (hb : x (2*N) = 0)
    (nz : ¬ ∀ r, x r = 0) (h : ∀ r, x (r+2)+x r=v*b (r+1)*x (r+1)) :
    ∃ y : ℕ → ℝ, y 0 = 0 ∧ 0 < y 1 ∧ y (2*N)=0 ∧
      ∀ r : ℕ, r+2 ≤ 2*N → y (r+2)+y r = v*b (r+1)*y (r+1) := by
  have p : x 1 ≠ 0 := by
    intro eq
    apply nz
    intro i
    suffices x i = 0 ∧ x (i+1) = 0 from this.1
    induction i with
    | zero => exact ⟨h0,eq⟩
    | succ i ih =>
      have e := h i
      rw [ih.1,ih.2,mul_zero,add_zero] at e
      exact ⟨ih.2,e⟩
  rcases lt_or_gt_of_ne p with h1|h1
  · exact ⟨fun i => -x i,by simp [h0],neg_pos.mpr h1,by simp [hb],fun r _ => by
      simpa only [←neg_add,mul_neg] using congrArg Neg.neg (h r)⟩
  exact ⟨x,h0,h1,hb,fun r _ => h r⟩

theorem not_zero {H : ℝ} (ph : 0 < H) (small : 10^12*H*N ≤ 1)
    (j : Fin N) (hj : 0 < j.val) (e : ℤ → ℝ)
    (he : ∀ t ∈ T N, |e t| ≤ 10000*H*E j.val t) :
    ¬ ∀ r, S N j.val r + ∑ t ∈ T N, e t * S N t r = 0 := by
  intro h
  have p : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have u (r : ℕ) : |Real.sin (r*angle j)| ≤ 1/2 := by
    have t : Real.sin (r*angle j) = S N j.val r := by simp [S,θ,angle]
    rw [t, eq_neg_of_add_eq_zero_left (h r), abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ t ∈ T N, 10000*H*E j.val t := by
        refine sum_le_sum fun s hs => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (he s hs)
      _ ≤ _ := by
        rw [←mul_sum]
        linarith [mul_le_mul_of_nonneg_left (E_total (inside j)) ph.le]
  have a := (project j hj (fun _ => 0)).1
  have q : (∑ i ∈ range (2*N), Real.sin (i*angle j)^2) ≤
      ∑ _i ∈ range (2*N), (1/2:ℝ)^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (u i) 2
  rw [a,sum_const,card_range,nsmul_eq_mul] at q
  push_cast at q
  linarith

end CradleLinear

theorem cradle_inverse_sine_resolvent {N : ℕ} (hn : 1 ≤ N) {H : ℝ} (ph : 0 < H)
    (small : 10^12*H*N ≤ 1)
    (d : Fin N → ℝ)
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
  obtain ⟨z,hz,he⟩ := CradleLinear.solve ph small d
    (fun i hi => hd' i (Finset.mem_filter.mp hi).2) w
  refine ⟨fun r => 1+CradleInverse.wave z r, fun r hr => ?_, fun r s h => ?_, fun j => ?_⟩
  · simpa using hz r hr
  · exact congrArg (fun v => 1+v) (CradleInverse.wave_rev z r s h)
  have rate : 2*Real.sin (j.val*Real.pi/(2*N)) = CradleLinear.L N j.val := by
    simp [CradleLinear.wave_rate pn]
  rw [rate]
  by_cases h : 0 < j.val
  · obtain ⟨e,bd,u⟩ := he j (by simp [CradleLinear.band,h])
    exact CradleLinear.orient (N := N) (fun r => 1+CradleInverse.wave z r)
      (fun r => CradleLinear.S N j.val r +
        ∑ t ∈ CradleLinear.T N, e t * CradleLinear.S N t r) _
      (by simp [CradleLinear.S]) (by simp [CradleLinear.boundary pn])
      (CradleLinear.not_zero ph small j h e bd) (CradleLinear.manufacture j (d j) e z u)
  · have zero : CradleLinear.L N j.val = 0 := by rw [←rate,show j.val=0 by omega]; simp
    refine ⟨CradleLinear.S N j.val, by simp [CradleLinear.S], ?_, CradleLinear.boundary pn _,
      fun r _ => ?_⟩
    · have a := (CradleInverse.ang j).1
      simpa [CradleLinear.S,CradleLinear.θ,CradleInverse.angle] using
        (lt_of_lt_of_le (by positivity) a)
    · rw [CradleLinear.mode,zero]
      ring
