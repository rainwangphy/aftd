import AFTD.Prelude
import AFTD.Kb.Physics.CosineRoundingBoundedDiscrepancy
import AFTD.Kb.Tcs.C

/-!
# cradle_rounded_uniform_frequencies

Topic: classical_mechanics   Node: 8164f08acab0

Provenance: helper lemma. AFTD construction for OP-3551, proposed here from arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. That paper recovers perfect free chains from prescribed odd frequency gaps. OP-3551 asks for control of both mass and spring contrast in terms of the maximum permitted gap. Odd-gap approximation to the uniform spectrum.

For natural n,D with D≥40(n+1), set N=n+1 and y_j=(DN/8)·2 sin(jπ/(2N)) for j in Fin (n+1). There are real d_j with |d_j|≤8/D, with |∑_{0<j<N} d_j cos(jt)|≤256·8/D for every t in [0,8], and with every successive difference y_{i+1}(1+d_{i+1})−y_i(1+d_i) equal to an odd natural number at most D.
-/

namespace CradleRounding

theorem gaps {n D : ℕ} (hd : (8:ℝ) ≤ D) (y : Fin (n+1) → ℝ) (y0 : y 0 = 0)
    (yl : ∀ j, (D:ℝ)*j.val/4 ≤ y j)
    (yg : ∀ i : Fin n, 5 ≤ y i.succ - y i.castSucc ∧ y i.succ - y i.castSucc ≤ (D:ℝ)/2) :
    ∃ d : Fin (n+1) → ℝ, (∀ j, |d j| ≤ 8/(D:ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 8 →
       |∑ j ∈ Finset.univ.filter (fun i : Fin (n+1) => 0 < i.val), d j * Real.cos (j.val*t)| ≤ 256*(8/(D:ℝ))) ∧
      ∀ i : Fin n, ∃ g : ℕ, Odd g ∧ g ≤ D ∧
        y i.succ * (1 + d i.succ) - y i.castSucc * (1+d i.castSucc) = (g:ℝ) := by
  let I := Fin (n+1)
  let s := Finset.univ.filter (fun i : Fin (n+1) => 0 < i.val)
  let H := 8/(D:ℝ)
  have dp : (0:ℝ) < D := by linarith
  have hp : 0 < H := by unfold H; positivity
  let k := fun j : I => ⌊(y j-j.val)/2⌋₊
  let w := fun j : I => j.val + 2*k j
  have near (j : I) : (w j:ℝ) ≤ y j ∧ y j < (w j:ℝ)+2 := by
    have nn : 0 ≤ (y j-j.val)/2 := by
      nlinarith [yl j,Nat.cast_nonneg (α := ℝ) j.val]
    unfold w k
    push_cast
    constructor <;> linarith [Nat.floor_le nn,Nat.lt_floor_add_one ((y j-j.val)/2)]
  let a := fun j : I => ((w j:ℝ)-y j)/(y j*H)
  let b := fun j : I => ((w j:ℝ)+2-y j)/(y j*H)
  have pj (j : I) (hj : j ∈ s) : 0 < y j := by
    have j0 : 0 < j.val := (Finset.mem_filter.mp hj).2
    exact lt_of_lt_of_le (by positivity) (yl j)
  have key (j : I) (hj : j ∈ s) (v : ℝ) (hv : |v| ≤ 2) :
      |v/(y j*H)| * j.val ≤ 1 := by
    have p := pj j hj
    rw [abs_div,abs_of_pos (mul_pos p hp),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)).trans
    unfold H
    field_simp
    linarith [yl j]
  obtain ⟨c,hc,cc⟩ := cosine_rounding_bounded_discrepancy s
    (fun _ h => (Finset.mem_filter.mp h).2) a b
    (fun j h => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (near j).1) (mul_pos (pj j h) hp).le)
    (fun j h => div_nonneg (sub_nonneg.mpr (near j).2.le) (mul_pos (pj j h) hp).le)
    (fun j h => key j h _ (by rw [abs_le]; constructor <;> linarith [(near j).1,(near j).2]))
    (fun j h => key j h _ (by rw [abs_le]; constructor <;> linarith [(near j).1,(near j).2]))
  let d := fun j : I => if j ∈ s then H*c j else 0
  have close (j : I) :
      ∃ u : ℕ, (j.val+2*u:ℕ) = y j * (1+d j) ∧ |y j*d j| ≤ 2 := by
    by_cases h : j ∈ s
    · have e := pj j h
      have alt : ∃ u : ℕ, c j = (((j.val+2*u:ℕ):ℝ)-y j)/(y j*H) ∧
          |((j.val+2*u:ℕ):ℝ)-y j| ≤ 2 := by
        rcases hc j h with h'|h'
        · refine ⟨k j,h',?_⟩
          change |(w j:ℝ)-y j| ≤ 2
          rw [abs_le]; constructor <;> linarith [(near j).1,(near j).2]
        · refine ⟨k j+1,?_⟩
          rw [show j.val+2*(k j+1) = w j + 2 by unfold w; ring,Nat.cast_add,Nat.cast_ofNat]
          exact ⟨h',by rw [abs_le]; constructor <;> linarith [(near j).1,(near j).2]⟩
      obtain ⟨u,hu,bu⟩ := alt
      have eq : y j*d j = ((j.val+2*u:ℕ):ℝ)-y j := by
        unfold d
        rw [if_pos h,hu]
        field_simp
      exact ⟨u,by linarith,by rwa [eq]⟩
    · have eq : j = 0 := Fin.ext (by simp [s] at h; simpa using h)
      subst j
      exact ⟨0,by simp [y0]⟩
  refine ⟨d,?_,?_,fun i => ?_⟩
  · intro j
    by_cases h : j ∈ s
    · have p := pj j h
      have j1 : (1:ℝ) ≤ j.val := by exact_mod_cast (Finset.mem_filter.mp h).2
      obtain ⟨_,_,e⟩ := close j
      rw [abs_mul,abs_of_pos p] at e
      apply (mul_le_mul_iff_right₀ p).mp
      apply e.trans
      field_simp
      nlinarith [yl j]
    · simpa [d,h] using hp.le
  · intro t ht ht'
    have e : (∑ j ∈ s, d j * Real.cos (j.val*t)) =
        H * ∑ j ∈ s, c j * Real.cos (j.val*t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j h => ?_
      unfold d
      rw [if_pos h,mul_assoc]
    rw [e,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (cc t ht ht') hp.le
  · obtain ⟨u,h1,e1⟩ := close i.castSucc
    obtain ⟨v,h2,e2⟩ := close i.succ
    rw [← h2,← h1]
    let A := i.castSucc.val+2*u
    let B := i.succ.val+2*v
    have left : (A:ℝ) < B := by
      unfold A B
      rw [h1,h2]
      linarith [(abs_le.mp e1).2,(abs_le.mp e2).1,(yg i).1]
    have right : (B:ℝ) ≤ A+D := by
      unfold A B
      rw [h1,h2]
      linarith [(abs_le.mp e1).1,(abs_le.mp e2).2,(yg i).2]
    have hle : A ≤ B := by exact_mod_cast left.le
    have hbd : B ≤ A+D := by exact_mod_cast right
    refine ⟨B-A,?_,by omega,(Nat.cast_sub hle).symm⟩
    rw [Nat.odd_iff]
    unfold A B at *
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega

end CradleRounding

namespace CradleRounding

theorem spacing (N D i : ℝ) (hn : 1 ≤ N) (hi : 0 ≤ i) (hl : i+1 ≤ N)
    (hd : 40*N ≤ D) :
    let y := fun x : ℝ => (D*N/8) * (2*Real.sin (x*Real.pi/(2*N)))
    5 ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ D/2 := by
  have pn : 0 < N := by linarith
  have pd : 0 < D := by linarith
  have pp := Real.pi_pos
  let t := Real.pi/(4*N)
  let u := (2*i+1)*t
  have pt : 0 < t := by unfold t; positivity
  have lt : t ≤ Real.pi/2 := by
    unfold t
    field_simp
    linarith
  have pu : 0 < u := by unfold u; positivity
  have lu : u+t ≤ Real.pi/2 := by
    unfold u t
    field_simp
    linarith
  have st : 1 / (2*N) ≤ Real.sin t := by
    apply le_trans _ (Real.mul_le_sin pt.le lt)
    unfold t
    field_simp; norm_num
  have cu : 1 / (2*N) ≤ Real.cos u := by
    rw [← Real.sin_pi_div_two_sub]
    apply le_trans _ (Real.mul_le_sin (by linarith) (by linarith))
    calc
      _ = 2 / Real.pi * t := by unfold t; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have eq : Real.sin ((i+1)*Real.pi/(2*N)) - Real.sin (i*Real.pi/(2*N)) =
      2 * Real.sin t * Real.cos u := by
    rw [Real.sin_sub_sin]
    have e : ((i+1)*Real.pi/(2*N) - i*Real.pi/(2*N))/2 = t := by
      unfold t; field_simp; ring
    have f : ((i+1)*Real.pi/(2*N) + i*Real.pi/(2*N))/2 = u := by
      unfold u t; field_simp; ring
    rw [e,f]
  dsimp only
  rw [← mul_sub, ← mul_sub, eq]
  constructor
  · calc
      _ ≤ (D*N/8) * (2 * (2*(1/(2*N))*(1/(2*N)))) := by
        field_simp
        linarith
      _ ≤ _ := by
        have a : 0 ≤ Real.sin t := le_trans (by positivity) st
        gcongr
  · calc
      _ ≤ (D*N/8) * (2 * (2*t*1)) := by
        have a : 0 ≤ Real.sin t := le_trans (by positivity) st
        have b : 0 ≤ Real.cos u := le_trans (by positivity) cu
        gcongr
        · exact Real.sin_le pt.le
        · exact Real.cos_le_one _
      _ ≤ _ := by
        unfold t
        field_simp
        linarith [Real.pi_lt_four]

end CradleRounding

theorem cradle_rounded_uniform_frequencies (n D : ℕ)
    (hd : 40 * ((n:ℝ)+1) ≤ D) :
    let N := (n:ℝ)+1
    let y := fun j : Fin (n+1) => ((D:ℝ)*N/8) * (2*Real.sin (j.val*Real.pi/(2*N)))
    ∃ d : Fin (n+1) → ℝ, (∀ j, |d j| ≤ 8/(D:ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 8 →
        |∑ j ∈ Finset.univ.filter (fun i : Fin (n+1) => 0 < i.val), d j * Real.cos (j.val*t)| ≤ 256*(8/(D:ℝ))) ∧
      ∀ i : Fin n, ∃ g : ℕ, Odd g ∧ g ≤ D ∧
        y i.succ * (1+d i.succ) - y i.castSucc * (1+d i.castSucc) = (g:ℝ) := by
  have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have pd : 0 < (D:ℝ) := by linarith
  dsimp only
  refine CradleRounding.gaps (n:=n) (D:=D) (by linarith)
    (fun j => ((D:ℝ)*((n:ℝ)+1)/8) * (2*Real.sin (j.val*Real.pi/(2*((n:ℝ)+1))))) (by simp) ?_ ?_
  · intro j
    have pp := Real.pi_pos
    have bound : j.val*Real.pi/(2*((n:ℝ)+1)) ≤ Real.pi/2 := by
      field_simp
      exact_mod_cast j.isLt.le
    have st := Real.mul_le_sin (by positivity) bound
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left st
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (D:ℝ)*(n+1)/8))
    field_simp
    linarith
  · intro i
    have h : (i.val:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ i.isLt.le
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    exact CradleRounding.spacing _ _ _ hn (Nat.cast_nonneg _) h hd
