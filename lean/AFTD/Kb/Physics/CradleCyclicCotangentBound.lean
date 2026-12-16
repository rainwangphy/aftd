import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.Physics.CradleIntervalPoleBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cradle_cyclic_cotangent_bound

Topic: classical_mechanics   Node: febea2b426e1

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Pair opposite distances around the circle so the common displacement cancels. The positive cotangent magnitudes are decreasing and bounded by two over distance. Apply the finite layer estimate to the signed differences on initial intervals.

On the cyclic integer grid I from −M through M write W for wrapping to I, K=2M+1 and S(x)=sin(πx/K). Let C≥0 and m∈I. Suppose the sum of d(W(m+l))−d(W(m−l)) on any interval of length h of positive distances 1 through M has magnitude at most C√h. For any t the sum over j≠m in I of (t−d(j))(π/K)cos(πW(m−j)/K)/S(W(m−j)) then has magnitude at most 8C.
-/

open Finset CradleCard Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300
namespace CradleCircle
noncomputable section
variable {M : ℕ} {C : ℝ} {m : ℤ}

def slope (M : ℕ) (d : ℤ) :=
  (π / K M)*Real.cos (π*(d:ℝ)/K M)/S M d

lemma neg (M : ℕ) (d : ℤ) : slope M (-d)= -slope M d := by
  simp only [slope,S,Int.cast_neg,mul_neg,neg_div,cos_neg,sin_neg,div_neg]

lemma radial (M : ℕ) (f : ℤ → ℝ) :
    ∑ d ∈ (I M).erase 0, f d = ∑ i : Fin M, (f ((i.val:ℤ)+1)+f (-((i.val:ℤ)+1))) := by
  have eq : (I M).erase 0 = Icc 1 (M:ℤ) ∪ Icc (-(M:ℤ)) (-1) := by
    ext j;simp only [mem_erase,I,mem_Icc,mem_union];omega
  have dis : Disjoint (Icc 1 (M:ℤ)) (Icc (-(M:ℤ)) (-1)) := by
    rw [disjoint_left];intro a h g;rw [mem_Icc] at h g;omega
  rw [eq,sum_union dis,sum_add_distrib]
  congr 1
  · symm
    refine sum_bij' (fun i _ => (i.val:ℤ)+1)
      (fun d h => ⟨d.toNat-1,by rw [mem_Icc] at h;omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i _;rw [mem_Icc];omega
    · intro _ _;apply mem_univ
    · intro i _;ext;dsimp
    · intro j h;dsimp;rw [mem_Icc] at h;omega
    intro i _;rfl
  symm
  refine sum_bij' (fun i _ => -((i.val:ℤ)+1))
    (fun d h => ⟨(-d).toNat-1,by rw [mem_Icc] at h;omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i _;rw [mem_Icc];omega
  · intro _ _;apply mem_univ
  · intro i _;ext;dsimp;omega
  · intro j h;dsimp;rw [mem_Icc] at h;omega
  intro i _;rfl

lemma reduce (hm : m ∈ I M) (d : ℤ → ℝ) (t : ℝ) :
    ∑ j ∈ (I M).erase m, (t-d j)*slope M (W M (m-j)) =
      ∑ i : Fin M, (d (W M (m+((i.val:ℤ)+1)))-d (W M (m-((i.val:ℤ)+1))))*
        slope M ((i.val:ℤ)+1) := by
  let f := fun j => (t-d (W M (m-j)))*slope M j
  rw [show (∑ j ∈ (I M).erase m, (t-d j)*slope M (W M (m-j))) =
      ∑ j ∈ (I M).erase m, f (W M (m-j)) from sum_congr rfl fun j hj => by
        unfold f;rw [(wrap hm (mem_erase.mp hj).2).2.1],
    CradleCard.cancel hm f,radial]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [neg,sub_neg_eq_add]
  ring

def angle (i : Fin M) := π*((i.val:ℝ)+1)/K M
lemma theta (i : Fin M) : 0 < angle i ∧ angle i ≤ π/2 := by
  have h : (i.val:ℝ)+1 ≤ M := by exact_mod_cast (show i.val+1 ≤ M from i.isLt)
  have k := kp M
  unfold angle
  constructor
  · positivity
  rw [div_le_iff₀ k]
  unfold K
  nlinarith [Real.pi_pos]

def rho (i : Fin M) := slope M ((i.val:ℤ)+1)
lemma rh (i : Fin M) : rho i=(π/K M)*cos (angle i)/sin (angle i) := by
  unfold rho slope S angle
  push_cast;rfl

lemma field (i : Fin M) :
    0 ≤ rho i ∧ rho i*((i.val:ℝ)+1) ≤ 2 ∧ 0 < sin (angle i) := by
  have a := theta i
  have s := Real.sin_pos_of_pos_of_lt_pi a.1 (by linarith [Real.pi_pos])
  have c := Real.cos_nonneg_of_mem_Icc (show angle i ∈ Set.Icc (-(π/2)) (π/2) by
    exact ⟨by linarith [Real.pi_pos],a.2⟩)
  rw [rh]
  have k := kp M
  refine ⟨by positivity,?_,s⟩
  have p := Real.mul_abs_le_abs_sin (by rw [abs_of_pos a.1];exact a.2 : |angle i| ≤ π/2)
  rw [abs_of_pos a.1,abs_of_pos s,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at p
  rw [div_mul_eq_mul_div,div_le_iff₀ s,
    show π/K M*cos (angle i)*((i.val:ℝ)+1)=angle i*cos (angle i) by unfold angle;ring]
  linarith only [p,mul_le_mul_of_nonneg_left (cos_le_one (angle i)) a.1.le,
    mul_le_mul_of_nonneg_left Real.pi_lt_four.le s.le]

lemma down : Antitone (rho (M:=M)) := by
  intro i j h
  have k := kp M
  have t : angle i ≤ angle j := by
    unfold angle
    gcongr;exact h
  have fi := (field i).2.2
  have fj := (field j).2.2
  have s : 0 ≤ sin (angle j-angle i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr t) (by linarith [(theta i).1,(theta j).2,pi_pos])
  rw [Real.sin_sub] at s
  rw [rh,rh,div_le_div_iff₀ fj fi]
  linarith only [mul_nonneg (by positivity : 0 ≤ π/K M) s]
end
end CradleCircle

theorem cradle_cyclic_cotangent_bound {M : ℕ} {C : ℝ} (pc : 0 ≤ C)
    {m : ℤ} (hm : m ∈ CradleCard.I M) (d : ℤ → ℝ) (t : ℝ)
    (cost : ∀ i j : Fin M, i ≤ j →
      |∑ l ∈ Finset.Icc i j, (d (CradleCard.W M (m+((l.val:ℤ)+1)))-
        d (CradleCard.W M (m-((l.val:ℤ)+1))))| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    |∑ j ∈ (CradleCard.I M).erase m,
      (t-d j)*((Real.pi/CradleCard.K M)*
        Real.cos (Real.pi*(CradleCard.W M (m-j):ℝ)/CradleCard.K M)/
        CradleCard.S M (CradleCard.W M (m-j)))| ≤ 8*C := by
  let w := fun l : Fin M => d (W M (m+((l.val:ℤ)+1)))-d (W M (m-((l.val:ℤ)+1)))
  change |∑ j ∈ (I M).erase m, (t-d j)*CradleCircle.slope M (W M (m-j))| ≤ _
  rw [CradleCircle.reduce hm d t]
  have pf := fun i : Fin M => (CradleCircle.field i).1
  have sf (i : Fin M) : CradleCircle.rho i ≤ 2 := by
    linarith only [(CradleCircle.field i).2.1,mul_nonneg (pf i) (Nat.cast_nonneg (α:=ℝ) i.val)]
  refine le_trans (CradleLevel.layer _ w pf (by norm_num : (0:ℝ)≤2) sf
    (show 0≤2*C by positivity) ?_) ?_
  · intro r pr
    let T := univ.filter (fun i : Fin M => r ≤ CradleCircle.rho i)
    change |∑ i ∈ T,w i| *√r ≤ _
    by_cases h : T.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp h];positivity
    let i := T.min' h
    let j := T.max' h
    have hi : i ∈ T := min'_mem _ _
    have hj : j ∈ T := max'_mem _ _
    have ij : i ≤ j := le_max' _ _ hi
    have e : T=Icc i j := by
      ext k;rw [mem_Icc]
      exact ⟨fun a => ⟨min'_le _ _ a,le_max' _ _ a⟩,fun h => mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hj).2.trans (CradleCircle.down h.2)⟩⟩
    have l : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
    have top : ((j.val:ℝ)+1-i.val)*r ≤ 4 := by
      linarith only [(CradleCircle.field j).2.1,
        mul_le_mul_of_nonneg_right (mem_filter.mp hj).2 (by positivity : 0≤(j.val:ℝ)+1),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) pr.le]
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_right (cost i j ij) (sqrt_nonneg r))
    rw [mul_assoc,←sqrt_mul (by linarith),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by rw [Real.sqrt_le_iff];exact ⟨by norm_num,by linarith only [top]⟩) pc
  have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  linarith only [mul_le_mul_of_nonneg_left this pc]
