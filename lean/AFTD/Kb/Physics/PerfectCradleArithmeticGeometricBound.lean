import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# perfect_cradle_arithmetic_geometric_bound

Topic: classical_mechanics   Node: 5b0783934093

Provenance: original. Related work: AFTD argument for OP-3551, proposed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper gives the odd-gap inverse construction. Endpoint weights for persymmetric Jacobi matrices appear in arXiv:1110.6474 and arXiv:1605.00708. The comparison and the arithmetic/geometric criterion are used here to allow arbitrary lengths. This aggregate measure permits exceptional masses or springs. The full maximum-ratio question for arbitrary lengths remains open.

For every n≥1 and every odd D≥3 there is a positive reflection-symmetric free chain with n+1 masses, n springs, and successive frequency gaps odd integers at most D, satisfying the following bound. Write c_i=1/k_i and denote arithmetic means by bars. Then (bar m)^(n+1) (bar c)^n ≤ (1+(4+8 log(1+D))/D)^(2n) (∏m_i)(∏c_i), with natural log.
-/

namespace CradleMean

variable {D N : ℕ}

theorem next_odd (odd : Odd D) (q : ℝ) (h : 0 < q) (u : q ≤ D) :
    ∃ r : ℕ, Odd r ∧ r ≤ D ∧ q ≤ r ∧ (r:ℝ) ≤ q+2 := by
  classical
  have e : ∃ r : ℕ, Odd r ∧ q ≤ r := ⟨D,odd,u⟩
  obtain ⟨p,v⟩ := Nat.find_spec e
  refine ⟨_,p,Nat.find_min' e ⟨odd,u⟩,v,?_⟩
  by_contra! b
  have r : 2 ≤ Nat.find e := by exact_mod_cast (show (2:ℝ) ≤ Nat.find e by linarith)
  have l : Odd (Nat.find e-2) := by
    obtain ⟨t,ht⟩ := p
    exact ⟨t-1,by omega⟩
  exact Nat.find_min e (show Nat.find e-2 < Nat.find e by omega)
    ⟨l,by rw [Nat.cast_sub r]; push_cast; linarith⟩

noncomputable def y (N : ℕ) (i : ℕ) :=
  Real.sin ((i:ℝ)*(Real.pi/(2*N))) / (Real.pi/(2*N))

theorem y_bounds {i : ℕ} (hi : i < N) :
    (i:ℝ)/2 ≤ y N i ∧ y N i ≤ i := by
  let t := Real.pi/(2*N)
  have p : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pt : 0 < t := by unfold t; positivity
  have a : (i:ℝ)*t ≤ Real.pi/2 := by
    unfold t
    field_simp
    exact_mod_cast hi.le
  change _ ≤ Real.sin (i*t)/t ∧ Real.sin (i*t)/t ≤ _
  rw [le_div_iff₀ pt,div_le_iff₀ pt]
  refine ⟨le_trans ?_ (Real.mul_le_sin (by positivity) a),Real.sin_le (by positivity)⟩
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 2/Real.pi by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four])
    (show 0 ≤ (i:ℝ)*t by positivity)]

theorem y_up {i : ℕ} (hi : i+1 < N) :
    y N i < y N (i+1) ∧ (i:ℝ)*(y N (i+1)-y N i) ≤ y N i := by
  let t := Real.pi/(2*N)
  have p : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pt : 0 < t := by unfold t; positivity
  let u := (i:ℝ)*t
  have iu : 0 ≤ u := by unfold u; positivity
  have a : u+t < Real.pi/2 := by
    unfold u
    rw [←add_one_mul]
    unfold t
    field_simp
    linarith [show (i:ℝ)+1 < N by exact_mod_cast hi]
  have uπ : u < Real.pi/2 := by linarith
  have pc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],uπ⟩
  have f : u * Real.cos u ≤ Real.sin u := by
    rcases eq_or_lt_of_le iu with h|h
    · simp [←h]
    have d := Real.lt_tan h uπ
    rw [Real.tan_eq_sin_div_cos] at d
    exact ((lt_div_iff₀ pc).mp d).le
  have e : y N (i+1) = Real.sin (u+t)/t := by simp [y,t,u,add_mul]
  rw [e]
  change Real.sin u/t < _ ∧ (i:ℝ)*(_ - Real.sin u/t) ≤ Real.sin u/t
  constructor
  · exact div_lt_div_of_pos_right
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) a.le (by linarith)) pt
  rw [←sub_div,←mul_div_assoc,div_le_div_iff_of_pos_right pt]
  have b : Real.sin (u+t) - Real.sin u ≤ Real.cos u * t := by
    rw [Real.sin_add]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t)
      (Real.sin_nonneg_of_nonneg_of_le_pi iu (by linarith [Real.pi_pos])),
      mul_le_mul_of_nonneg_left (Real.sin_le pt.le) pc.le]
  apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
  exact (show i*(Real.cos u*t) = u*Real.cos u by unfold u; ring).trans_le f

theorem early {i : ℕ} (hi : i < N) (hd : (3:ℝ) ≤ D) (a : (D:ℝ)*i ≤ N) :
    (D:ℝ)*i ≤ (D+4:ℝ)*y N i := by
  let t := Real.pi/(2*N)
  let u := (i:ℝ)*t
  have p : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pt : 0 < t := by unfold t; positivity
  have pu : 0 ≤ u := by unfold u; positivity
  have b : D*u ≤ 2 := by
    unfold u t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left a Real.pi_pos.le,
      mul_lt_mul_of_pos_right Real.pi_lt_four p]
  have c : u ≤ 1 := by nlinarith
  have d : ((D:ℝ)+4)*u^2 ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right b pu]
  have f := Real.sin_ge_sub_cube pu
  change _ ≤ _*(Real.sin u/t)
  rw [←mul_div_assoc,le_div_iff₀ pt,mul_assoc]
  change D*u ≤ _
  linarith [mul_le_mul_of_nonneg_left f (by positivity : (0:ℝ) ≤ D+4),
    mul_le_mul_of_nonneg_right d pu]

end CradleMean

namespace CradleMean

variable {N D : ℕ}

noncomputable def cap (N D i : ℕ) := (D:ℝ)+4+8*Real.log (1+D*(i:ℝ)/N)

theorem cap_inc {i : ℕ} (pn : 0 < (N:ℝ)) (h : (N:ℝ) < D*((i:ℝ)+1)) :
    cap N D i + 4/((i:ℝ)+1) ≤ cap N D (i+1) := by
  let a := 1+D*(i:ℝ)/N
  let b := 1+D*((i:ℝ)+1)/N
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have l := Real.one_sub_inv_le_log_of_pos (div_pos pb pa)
  rw [inv_div, Real.log_div pb.ne' pa.ne'] at l
  have u : 4/((i:ℝ)+1) ≤ 8*(1-a/b) := by
    rw [show 1-a/b=(b-a)/b by field_simp]
    unfold a b
    field_simp
    linarith
  unfold cap
  push_cast
  change _ ≤ (D:ℝ)+4+8*Real.log b
  change (D:ℝ)+4+8*Real.log a + _ ≤ _
  linarith

theorem grow (pn : 0 < N) (odd : Odd D) (hd : 3 ≤ D) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧
      (∀ i, i+1 < N → ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f (i+1)-f i = r) ∧
      (∀ i, i < N → D*y N i ≤ f i ∧ f i ≤ cap N D i*y N i) ∧
      ∀ i j, i < j → j < N → f i*y N j ≤ f j*y N i := by
  classical
  have pd : (3:ℝ) ≤ D := by exact_mod_cast hd
  have pp : 0 < (D:ℝ) := by linarith
  have nn : 0 < (N:ℝ) := by exact_mod_cast pn
  let Q := fun (i : ℕ) (v : ℝ) => v/y N i*(y N (i+1)-y N i)
  let P := fun i v (r : ℕ) => Odd r ∧ r ≤ D ∧ Q i v ≤ r ∧ (r:ℝ) ≤ Q i v+2
  have first : ∃ r : ℕ, Odd r ∧ r ≤ D ∧ D*y N 1 ≤ r ∧ (r:ℝ) ≤ D*y N 1+2 := by
    by_cases h : 1 < N
    · apply next_odd odd _
      · have b := (y_bounds h).1
        push_cast at b
        exact mul_pos pp (by linarith)
      exact mul_le_of_le_one_right pp.le (by simpa using (y_bounds h).2)
    · have q : N=1 := by omega
      subst N
      have a : 0 < y 1 1 := by simp [y]; positivity
      apply next_odd odd _ (mul_pos pp a)
      apply mul_le_of_le_one_right pp.le
      unfold y
      push_cast
      rw [div_le_iff₀ (by positivity),one_mul]
      exact Real.sin_le (by positivity)
  let inc := fun i v => if i=0 then first.choose else if h : ∃ r, P i v r then h.choose else D
  let f := fun i => Nat.rec (motive := fun _ => ℝ) 0 (fun i v => v+inc i v) i
  have step (i : ℕ) : f (i+1) = f i + inc i (f i) := by rfl
  have law (i v) : Odd (inc i v) ∧ inc i v ≤ D := by
    unfold inc
    split
    · exact ⟨first.choose_spec.1,first.choose_spec.2.1⟩
    split
    · rename_i h; exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
    exact ⟨odd,le_rfl⟩
  have init : f 0 = 0 := rfl
  have fm (i) : 0 ≤ f i ∧ f i ≤ (D:ℝ)*i := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [step]; push_cast
      have a : (inc i (f i):ℝ) ≤ D := by exact_mod_cast (law i (f i)).2
      exact ⟨add_nonneg ih.1 (Nat.cast_nonneg _),by linarith [ih.2]⟩
  have fpos (i) (p : 0 < i) : 0 < f i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [step]
    exact add_pos_of_nonneg_of_pos (fm i).1 (Nat.cast_pos.mpr (law _ _).1.pos)
  have yp (i) (p : 0 < i) (h : i < N) : 0 < y N i :=
    lt_of_lt_of_le (by positivity) (y_bounds h).1
  have rel (i) (p : 0 < i) (h : i+1 < N) :
      f i / y N i ≤ f (i+1) / y N (i+1) ∧
        f (i+1) / y N (i+1) ≤ f i/y N i + 4/((i:ℝ)+1) := by
    have a := yp i p (by omega)
    have b := yp (i+1) (by omega) h
    have q : 0 < Q i (f i) := mul_pos (div_pos (fpos i p) a) (sub_pos.mpr (y_up h).1)
    have u : Q i (f i) ≤ D := by
      unfold Q
      rw [div_mul_eq_mul_div,div_le_iff₀ a]
      apply (mul_le_mul_of_nonneg_right (fm i).2 (sub_nonneg.mpr (y_up h).1.le)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (y_up h).2 pp.le
    have e : ∃ r, P i (f i) r := next_odd odd _ q u
    have g : P i (f i) (inc i (f i)) := by
      rw [show inc i (f i) = e.choose by simp [inc,p.ne',e]]
      exact e.choose_spec
    obtain ⟨_,_,l,r⟩ := g
    have eq : f i/y N i*y N (i+1) = f i + Q i (f i) := by
      unfold Q; rw [mul_sub,div_mul_cancel₀ _ a.ne']; ring
    have g1 : 2 ≤ 4/((i:ℝ)+1)*y N (i+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have lo := (y_bounds h).1
      push_cast at lo
      linarith
    rw [step,le_div_iff₀ b,div_le_iff₀ b,add_mul]
    constructor <;> linarith
  have bounds (i) (hi : i < N) : D*y N i ≤ f i ∧ f i ≤ cap N D i*y N i := by
    induction i with
    | zero => simp [y,init]
    | succ i ih =>
      have p := yp (i+1) (by omega) hi
      have r : f (i+1) ≤ (D:ℝ)*((i:ℝ)+1) := by simpa using (fm (i+1)).2
      have e1 : f (0+1) = (first.choose:ℝ) := by rw [step 0]; simp [inc,init]
      have t : 0 ≤ Real.log (1+D*((i+1:ℕ):ℝ)/N) := Real.log_nonneg (by
        exact le_add_of_nonneg_right (by positivity))
      constructor
      · by_cases q : i=0
        · subst i; rw [e1]
          exact first.choose_spec.2.2.1
        have h := yp i (by omega) (by omega)
        exact (le_div_iff₀ p).mp (((le_div_iff₀ h).mpr (ih (by omega)).1).trans
          (rel i (by omega) hi).1)
      · by_cases q : D*((i:ℝ)+1) ≤ N
        · apply (fm (i+1)).2.trans
          apply (early hi pd (by push_cast; exact q)).trans
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p.le
        by_cases v : i=0
        · subst i
          rw [e1]
          have l := (y_bounds hi).1
          push_cast at l
          unfold cap
          linarith [first.choose_spec.2.2.2,mul_nonneg t p.le]
        have h := yp i (by omega) (by omega)
        apply (div_le_iff₀ p).mp
        exact (rel i (by omega) hi).2.trans ((add_le_add_left
          ((div_le_iff₀ h).mpr (ih (by omega)).2) _).trans (cap_inc nn (lt_of_not_ge q)))
  refine ⟨f,init,fun i _ => ⟨inc i (f i),(law _ _).1,(law _ _).2,by rw [step]; ring⟩,bounds,?_⟩
  intro i j hij hj
  by_cases h : i=0
  · subst i; simp [init,y]
  apply (div_le_div_iff₀ (yp i (by omega) (by omega)) (yp j (by omega) hj)).mp
  induction j, hij using Nat.le_induction with
  | base => exact (rel i (by omega) hj).1
  | succ j _ ih => exact (ih (by omega)).trans (rel j (by omega) hj).1

end CradleMean

namespace CradleMean
open CradleCuts CradleModes Finset
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem uniform (n : ℕ) :
    let t := Real.pi/(2*((n:ℝ)+1))
    let a := fun j : Fin (n+1) => (2*t*y (n+1) j.val)^2
    StrictMono a ∧ ∀ j, (spring_chain_stiffness (fun _ : Fin n => 1) -
      a j • Matrix.diagonal (fun _ : Fin (n+1) => (1:ℝ))).det = 0 := by
  intro t a
  let u := fun j : Fin (n+1) => 2-2*Real.cos (j.val*Real.pi/((n:ℝ)+1))
  obtain ⟨h,_,modes⟩ := CradleModes.freeModes n
  have p : 0 < t := by unfold t; positivity
  have e : a = u := by
    funext j
    have r : y (n+1) j.val = Real.sin (j.val*t)/t := by simp [t,y]
    have d : j.val*Real.pi/((n:ℝ)+1) = 2*(j.val*t) := by unfold t; field_simp
    unfold a u
    rw [r,d,Real.cos_two_mul_eq_one_sub]
    field_simp
    ring
  rw [e]
  refine ⟨h,fun j => ?_⟩
  obtain ⟨v,hv,m⟩ := modes j
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero,Matrix.smul_mulVec]
  ext i
  have r := m (fun l => if l=i then 1 else 0)
  rw [energy] at r
  simpa [dotProduct,CradleModes.M,Matrix.mulVec_diagonal,u] using r

theorem increase {n : ℕ} (d : ℕ → ℝ) (d0 : d 0 = 0)
    (hg : ∀ i, i+1 < n+1 → ∃ r : ℕ, Odd r ∧ d (i+1) - d i = r) :
    StrictMono (fun i : Fin (n+1) => (d i.val)^2) := by
  have h : StrictMono (fun i : Fin (n+1) => d i.val) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨s,p,e⟩ := hg i.val (by omega)
    change d i.val < d (i.val+1)
    apply sub_pos.mp
    rw [e]
    exact_mod_cast p.pos
  have a (i : Fin (n+1)) : 0 ≤ d i.val := by
    have l : d 0 ≤ d i.val := h.monotone (Fin.zero_le i)
    exact d0 ▸ l
  exact fun i j e => (sq_lt_sq₀ (a i) (a j)).mpr (h e)

end CradleMean

theorem perfect_cradle_arithmetic_geometric_bound (n D : ℕ) (hn : 1 ≤ n)
    (odd : Odd D) (hd : 3 ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        (1+(4+8*Real.log (1+D))/D)^(2*n) * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  let N := (n:ℝ)+1
  let t := Real.pi/(2*N)
  let B := (D:ℝ)+4+8*Real.log (1+D)
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  have pn : 0 < N := by unfold N; positivity
  have pt : 0 < t := by unfold t; positivity
  have pb : 0 < B := by
    unfold B
    have g := Real.log_nonneg (show 1 ≤ (1:ℝ)+D by linarith)
    linarith
  obtain ⟨f,h0,g,hb,rel⟩ := CradleMean.grow (show 0 < n+1 by omega) odd hd
  let ω := fun i : Fin (n+1) => f i.val
  let x := fun i : Fin (n+1) => (ω i)^2
  let u := fun i : Fin (n+1) => CradleMean.y (n+1) i.val
  let y := fun i : Fin (n+1) => (2*t*u i)^2
  have x0 : x 0 = 0 := by simp [x,ω,h0]
  have y0 : y 0 = 0 := by simp [y,u,CradleMean.y]
  have hx : StrictMono x := CradleMean.increase f h0 (fun i h => by
    obtain ⟨r,p,_,e⟩ := g i h; exact ⟨r,p,e⟩)
  obtain ⟨hy,ref⟩ := CradleMean.uniform n
  have gap (i : Fin n) : ∃ r : ℕ, Odd r ∧ r ≤ D ∧ ω i.succ - ω i.castSucc = r := g i.val (by omega)
  obtain ⟨m,k,a,b,c,d,e⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum x x0 hx⟩
  refine ⟨m,k,⟨a,b,c,d,ω,h0,e,gap⟩,?_⟩
  have pu (i) : 0 ≤ u i := le_trans (by positivity) (CradleMean.y_bounds i.isLt).1
  have l (i) : (D:ℝ)*u i ≤ ω i := (hb i.val i.isLt).1
  have pw (i) : 0 ≤ ω i := le_trans (mul_nonneg pd.le (pu i)) (l i)
  have top (i) : ω i ≤ B*u i := by
    apply (hb i.val i.isLt).2.trans
    apply mul_le_mul_of_nonneg_right _ (pu i)
    have v : (i.val:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
    have C : 1 + D*(i.val:ℝ)/((n+1:ℕ):ℝ) ≤ 1+D := by
      apply add_le_add le_rfl
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left v pd.le
    unfold CradleMean.cap B
    linarith [Real.log_le_log (by positivity) C]
  have eq : (1+(4+8*Real.log (1+D))/D)^(2*n) =
      ((B/(2*t))^2 / ((D:ℝ)/(2*t))^2)^n := by
    rw [pow_mul,←div_pow]
    congr 2
    unfold B
    field_simp
    ring
  rw [eq]
  apply spring_chain_arithmetic_geometric_comparison hn x y m k x0 hx y0 hy a b c d e ref _
    (((D:ℝ)/(2*t))^2) ((B/(2*t))^2) (by positivity) (by positivity)
  · intro i
    unfold y x
    rw [←mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact pow_le_pow_left₀ (mul_nonneg pd.le (pu i)) (l i) 2
  · intro i
    unfold y x
    rw [←mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact pow_le_pow_left₀ (pw i) (top i) 2
  · intro i j q
    unfold x y
    rw [←mul_pow,←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (pw i) (mul_nonneg (by positivity) (pu j)))
    rw [mul_left_comm,mul_left_comm (ω j)]
    exact mul_le_mul_of_nonneg_left (rel _ _ q j.isLt) (by positivity)
