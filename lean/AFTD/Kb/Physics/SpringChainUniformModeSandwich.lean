import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# spring_chain_uniform_mode_sandwich

Topic: classical_mechanics   Node: 459837012288

Provenance: helper lemma. AFTD argument for OP-3551, a question posed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper gives the odd-gap inverse construction. OP-3551 asks for contrast control in terms of the largest allowed gap D, uniformly in length. Generalized eigenvalue comparison for the lower direction.

Let n ≥ 1. For positive masses m indexed by Fin (n+1) and positive springs k indexed by Fin n, suppose the strictly increasing real frequencies ω on Fin (n+1) start at zero and det(L−ω_j² diag(m)) vanishes for each j, with L the free-chain stiffness. Write R for spring_chain_contrast m k. There is a common real q>0 such that q a_j ≤ R ω_j² and ω_j² ≤ R q a_j for every j, where a_j=2−2 cos(jπ/(n+1)).
-/

namespace CradleModes

variable {n : ℕ}
noncomputable def M (m x y : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, m i * x i * y i
noncomputable def E (k : Fin n → ℝ) (x y : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, k i * (x i.succ - x i.castSucc) * (y i.succ - y i.castSucc)
def Mode (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (r : ℝ) (x : Fin (n+1) → ℝ) :=
  x ≠ 0 ∧ ∀ y, E k x y = r * M m x y

variable {m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {x y : Fin (n+1) → ℝ}

theorem Mpos (hm : ∀ i, 0 < m i) (hx : x ≠ 0) : 0 < M m x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  unfold M
  simp_rw [mul_assoc]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hm i) (mul_self_pos.mpr hi)⟩

theorem fromDet {r : ℝ} (h : (spring_chain_stiffness k - r • Matrix.diagonal m).det = 0) :
    ∃ x, Mode m k r x := by
  obtain ⟨u, hu, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec] at e
  refine ⟨u, hu, fun v => ?_⟩
  have hdiff (w : Fin (n+1) → ℝ) (i : Fin n) :
      ∑ a : Fin (n+1), w a * (((if a = i.succ then 1 else 0) : ℝ) -
      (if a = i.castSucc then 1 else 0)) = w i.succ - w i.castSucc := by
    simp [mul_sub, Finset.sum_sub_distrib]
  calc
    E k u v = dotProduct v (Matrix.mulVec (spring_chain_stiffness k) u) := by
      simp only [dotProduct, Matrix.mulVec, spring_chain_stiffness, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul, E]
      symm
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdiff v i, ← hdiff u i, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = r * M m u v := by
      rw [e]
      simp only [M, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem orth {a b : ℝ} (ha : Mode m k a x) (hb : Mode m k b y) (hne : a ≠ b) :
    M m x y = 0 := by
  have me : M m x y = M m y x := Finset.sum_congr rfl fun _ _ => by ring
  have ee : E k x y = E k y x := Finset.sum_congr rfl fun _ _ => by ring
  rw [ha.2, hb.2, ← me] at ee
  exact (mul_eq_zero.mp (show (a-b)*M m x y = 0 by rw [sub_mul,ee,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

end CradleModes

namespace CradleModes

variable {n : ℕ} {m : Fin (n+1) → ℝ} {k : Fin n → ℝ}

theorem expand {ι : Type} [Fintype ι] {a : ι → ℝ} {X : ι → Fin (n+1) → ℝ}
    (hm : ∀ i, 0 < m i) (inj : Function.Injective a) (hx : ∀ i, Mode m k (a i) (X i))
    (c : ι → ℝ) {z : Fin (n+1) → ℝ} (hz : z = ∑ i, c i • X i) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ M m z z = ∑ i, d i ∧
      E k z z = ∑ i, a i * d i ∧ (z = 0 → ∀ i, c i = 0) := by
  classical
  have ml (y : Fin (n+1) → ℝ) : M m z y = ∑ i, c i * M m (X i) y := by
    simp only [hz, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have el (y : Fin (n+1) → ℝ) : E k z y = ∑ i, c i * E k (X i) y := by
    simp only [hz, E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have row (i : ι) : M m (X i) z = c i * M m (X i) (X i) := by
    have eq : M m (X i) z = M m z (X i) := Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, ml, Finset.sum_eq_single i]
    · intro j _ hji
      rw [orth (hx j) (hx i) (inj.ne hji), mul_zero]
    · simp
  refine ⟨fun i => c i ^ 2 * M m (X i) (X i),
    fun i => mul_nonneg (sq_nonneg _) (Mpos hm (hx i).1).le, ?_, ?_, ?_⟩
  · rw [ml]
    exact Finset.sum_congr rfl fun i _ => by rw [row]; ring
  · rw [el]
    exact Finset.sum_congr rfl fun i _ => by rw [(hx i).2, row]; ring
  · intro h i
    have eq := row i
    rw [h] at eq
    have e : c i * M m (X i) (X i) = 0 := by rw [← eq]; simp [M]
    exact (mul_eq_zero.mp e).resolve_right (Mpos hm (hx i).1).ne'

theorem intersect {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : ι → Fin (n+1) → ℝ) (Y : κ → Fin (n+1) → ℝ)
    (h : n+1 < Fintype.card ι + Fintype.card κ) :
    ∃ c : ι → ℝ, ∃ d : κ → ℝ, (∑ i, c i • X i) = ∑ i, d i • Y i ∧
      ¬ ((∀ i, c i = 0) ∧ (∀ i, d i = 0)) := by
  let Z : ι ⊕ κ → Fin (n+1) → ℝ := Sum.elim X (fun j => -Y j)
  have dep : ¬ LinearIndependent ℝ Z := by
    intro li
    have hle := li.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_sum] at hle
    exact (not_le.mpr h) hle
  obtain ⟨w, hw, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨fun i => w (.inl i), fun j => w (.inr j), ?_, ?_⟩
  · rw [Fintype.sum_sum_type] at hw
    simpa [Z, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using hw
  · intro ⟨l,r⟩
    cases i with
    | inl j => exact hi (l j)
    | inr j => exact hi (r j)

end CradleModes

namespace CradleModes

theorem compareModes {n : ℕ} {m p : Fin (n+1) → ℝ} {k l : Fin n → ℝ}
    {a b : Fin (n+1) → ℝ} (hm : ∀ i, 0 < m i) (hp : ∀ i, 0 < p i)
    (ha : StrictMono a) (hb : StrictMono b)
    (ax : ∀ i, ∃ x, Mode m k (a i) x) (by' : ∀ i, ∃ y, Mode p l (b i) y)
    {U V : ℝ} (hu : 0 ≤ U) (hu' : ∀ i, k i ≤ U * l i) (hv' : ∀ i, p i ≤ V * m i)
    (j : Fin (n+1)) (bj : 0 ≤ b j) : a j ≤ U * b j * V := by
  choose X hx using ax
  choose Y hy using by'
  let A := ↥(Finset.Ici j)
  let B := ↥(Finset.Iic j)
  have size : n + 1 < Fintype.card A + Fintype.card B := by
    simp only [A, B, Fintype.card_coe, Fin.card_Ici, Fin.card_Iic]
    omega
  obtain ⟨c, d, hcd, hn⟩ := intersect (fun i : A => X i) (fun i : B => Y i) size
  let z := ∑ i : A, c i • X i
  obtain ⟨f, pf, mf, ef, cf⟩ := expand (a := fun i : A => a i) (X := fun i => X i)
    hm (ha.injective.comp Subtype.val_injective) (fun i => hx _) c (z := z) rfl
  obtain ⟨g, pg, mg, eg, dg⟩ := expand (a := fun i : B => b i) (X := fun i => Y i)
    hp (hb.injective.comp Subtype.val_injective) (fun i => hy _) d (z := z) hcd
  have pos := Mpos hm (show z ≠ 0 from fun e => hn ⟨cf e, dg e⟩)
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    a j * M m z z ≤ E k z z := by
      rw [mf, ef, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (ha.monotone (Finset.mem_Ici.mp i.property)) (pf i)
    _ ≤ U * E l z z := by
      unfold E
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc, mul_assoc (l i), ← mul_assoc U]
      exact mul_le_mul_of_nonneg_right (hu' i) (mul_self_nonneg _)
    _ ≤ U * (b j * M p z z) := by
      apply mul_le_mul_of_nonneg_left _ hu
      rw [mg, eg, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hb.monotone (Finset.mem_Iic.mp i.property)) (pg i)
    _ ≤ U * (b j * (V * M m z z)) := by
      apply mul_le_mul_of_nonneg_left _ hu
      apply mul_le_mul_of_nonneg_left _ bj
      unfold M
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc, mul_assoc (m i), ← mul_assoc V]
      exact mul_le_mul_of_nonneg_right (hv' i) (mul_self_nonneg _)
    _ = U * b j * V * M m z z := by ring

end CradleModes

namespace CradleModes

theorem freeModes (n : ℕ) :
    let a := fun j : Fin (n+1) => 2 - 2 * Real.cos (j.val * Real.pi / ((n:ℝ)+1))
    StrictMono a ∧ (∀ j, 0 ≤ a j) ∧
      ∀ j, ∃ x, Mode (fun _ => 1) (fun _ : Fin n => 1) (a j) x := by
  let N := (n:ℝ) + 1
  have hn : 0 < N := by unfold N; positivity
  have pp := Real.pi_pos
  have bound (j : Fin (n+1)) : (j.val:ℝ) * Real.pi / N < Real.pi := by
    apply (div_lt_iff₀ hn).mpr
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast j.isLt : (j.val:ℝ) < (n:ℝ)+1) pp
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have hh : (i.val:ℝ) * Real.pi / N < (j.val:ℝ) * Real.pi / N :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h : (i.val:ℝ) < j.val) pp) hn
    have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (bound j).le hh
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left lt (by norm_num : (0:ℝ) < 2)) 2
  · intro j
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by norm_num) (Real.cos_le_one _))
  intro j
  let t := (j.val:ℝ) * Real.pi / N
  let F := fun a : ℝ => Real.cos ((a + 1/2) * t)
  let X := fun i : Fin (n+1) => F i.val
  have hleft : F (-1) = F 0 := by
    unfold F
    rw [show (-1 + 1/2) * t = -((0+1/2)*t) by ring, Real.cos_neg]
  have hright : F ((n:ℝ)+1) = F n := by
    have ht : N * t = j.val * Real.pi := by unfold t; field_simp
    have hsin : Real.sin (N * t) = 0 := by rw [ht, Real.sin_nat_mul_pi]
    unfold F
    rw [show ((n:ℝ)+1+1/2)*t = N*t+t/2 by unfold N; ring,
      show ((n:ℝ)+1/2)*t = N*t-t/2 by unfold N; ring, Real.cos_add, Real.cos_sub, hsin]
    ring
  have middle (a : ℝ) : (F a - F (a+1)) + (F a - F (a-1)) =
      (2 - 2 * Real.cos t) * F a := by
    unfold F
    rw [show (a+1+1/2)*t = (a+1/2)*t+t by ring,
        show (a-1+1/2)*t = (a+1/2)*t-t by ring, Real.cos_add, Real.cos_sub]
    ring
  refine ⟨X, ?_, fun y => ?_⟩
  · have ht : 0 ≤ t := by unfold t; positivity
    have hlt : t < Real.pi := bound j
    have pos : 0 < X 0 := by
      simp only [X, F, Fin.val_zero, Nat.cast_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact fun e => pos.ne' (congrFun e 0)
  · change E _ X y = (2 - 2 * Real.cos t) * M _ X y
    have splitF : (2 - 2 * Real.cos t) * M (fun _ => 1) X y =
        (∑ i : Fin (n+1), (F i.val - F (i.val+1)) * y i) +
        ∑ i : Fin (n+1), (F i.val - F ((i.val:ℝ)-1)) * y i := by
      rw [M, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul, middle, one_mul, mul_assoc]
    rw [splitF, Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i =>
      (F i.val - F ((i.val:ℝ)-1)) * y i)]
    simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ, Nat.cast_add,
      Nat.cast_zero, Nat.cast_one, zero_sub, hleft, hright, sub_self, zero_mul, zero_add, add_zero,
      add_sub_cancel_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

end CradleModes

theorem spring_chain_uniform_mode_sandwich {n : ℕ} (hn : 1 ≤ n)
    (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i)
    (ω : Fin (n+1) → ℝ) (h0 : ω 0 = 0) (hw : StrictMono ω)
    (hd : ∀ j, (spring_chain_stiffness k - (ω j)^2 • Matrix.diagonal m).det = 0) :
    ∃ q : ℝ, 0 < q ∧ ∀ j : Fin (n+1),
      let a := 2 - 2 * Real.cos (j.val * Real.pi / ((n:ℝ)+1))
      q * a ≤ spring_chain_contrast m k * (ω j)^2 ∧
      (ω j)^2 ≤ spring_chain_contrast m k * q * a := by
  let R := spring_chain_contrast m k
  obtain ⟨hm',hk'⟩ := (spring_chain_contrast_le_iff m k hm hk R).mp le_rfl
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨s,_,ks⟩ := Finset.exists_min_image Finset.univ k ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have pi := hm i
  have ps := hk s
  have pr : 0 < R := pos_of_mul_pos_left (pi.trans_le (hm' i i)) pi.le
  have nn (j) : 0 ≤ ω j := h0 ▸ hw.monotone (Fin.zero_le j)
  have inc : StrictMono (fun j => (ω j)^2) :=
    fun a b h => (sq_lt_sq₀ (nn a) (nn b)).mpr (hw h)
  have he := fun j => CradleModes.fromDet (hd j)
  obtain ⟨ha,na,he'⟩ := CradleModes.freeModes n
  have ones : ∀ _ : Fin (n+1), (0:ℝ) < 1 := fun _ => zero_lt_one
  refine ⟨k s / m i, div_pos ps pi, fun j => ?_⟩
  constructor
  · have cmp := CradleModes.compareModes ones hm ha inc he' he (U := 1 / k s) (V := R * m i)
      (by positivity) (fun u => by
        rw [one_div, ← div_eq_inv_mul]
        exact (one_le_div ps).mpr (ks _ (Finset.mem_univ _)))
      (fun u => by rw [mul_one]; exact hm' u i) j (sq_nonneg _)
    change _ ≤ R * _
    field_simp at cmp ⊢
    linarith only [cmp]
  · have cmp := CradleModes.compareModes hm ones inc ha he he' (U := R * k s) (V := 1 / m i)
      (by positivity) (fun u => by rw [mul_one]; exact hk' u s)
      (fun u => by
        rw [one_div, ← div_eq_inv_mul]
        exact (one_le_div pi).mpr (mi _ (Finset.mem_univ _))) j (na j)
    change _ ≤ R * _ * _
    field_simp at cmp ⊢
    linarith only [cmp]
