import AFTD.Prelude
import AFTD.Kb.Physics.CradleComponentFactor
import AFTD.Kb.Physics.CradleUpperEdgeSpacingWeight
import AFTD.Kb.Physics.SpringChainLocalDiscrepancyStability
import AFTD.Kb.Physics.SpringChainComponentFirstVariations
import AFTD.Kb.Physics.SpringChainUpperEdgeDualEstimates
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleSignedReproducingPolynomialStability
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Tcs.F

/-!
# spring_chain_upper_band_discrepancy_stability

Topic: classical_mechanics   Node: 3a1874628e61

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let n≥1, s≥6400, 16≤B≤n and write Q=nsB. Consider two free reflection-symmetric chains with spectral data V,W, respective components m,k and M,K, and squared frequencies u²,v² starting at zero with increasing frequency lists separated by at least s. Both lists lie within four of a list f with fᵢ≤2Q and 4Q²−fᵢ²≤32n²(fⱼ−fᵢ)² for i≠j. They agree on one parity and every differing pair uᵢ,vᵢ lies in [Q/2,∞). Assume the sum of v−u on any interval is at most two in absolute value. Suppose 0≤R≤1+64/B², the old contrast is at most R and kᵢ≤R Q² mⱼ for all i,j. Put r=7·8192/(sB)+48·32768/s²+96(8192/(sB))² and assume r≤1/2. Then the new contrast is at most (1+2r)² R and Kᵢ≤(1+2r)² R Q² Mⱼ for all i,j.
-/

namespace CradleRemote
open CradleCompare CradleScale Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x y m M z d : Vec n} {k K : Fin n → ℝ} {e c T a : ℝ}
    {V : Spectral x m k} {W : Spectral y M K}

theorem avg (V : Spectral x m k) (x0 : x 0 = 0) (i : Fin n)
    {g : ℝ} (mm : ∀ l, m l ≤ g) :
    E V.p (F V i) ≤ (n+1:ℝ)*g := by
  obtain ⟨p,dp,evp,zp⟩ := prefix_poly V i x0
  have h := CradleEdge.represents V i p dp
  simp only [evp,zp,mul_assoc,←sq] at h
  change (∑ j, V.p j*(F V i j)^2) ≤ _
  rw [h]
  calc
    _ ≤ ∑ j, m j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (V.hm j).le)
    _ ≤ ∑ _j : Fin (n+1), g := sum_le_sum fun j _ => mm j
    _ = _ := by simp

theorem unit (V : Spectral x m k) (j) :
    E V.p (V.v j) = 1/m j := by
  simpa [E,pow_two,mul_assoc] using V.orth j j

theorem small_part (V : Spectral x m k) (pe : 0 ≤ e)
    (small : ∀ j, d j^2*((n:ℝ)+1) ≤ e^2*V.p j^2)
    (q : Vec n) (l : Fin (n+1)) (avg : E V.p q ≤ ((n:ℝ)+1)*(2*m l)) :
    |∑ j, d j*q j*V.v l j| ≤ 2*e := by
  let h := fun j => e^2*V.p j/((n:ℝ)+1)
  let b := fun j => V.p j-d j
  have pm := V.hm l
  have pp (j) := V.pp j
  have ph (j) : 0 ≤ h j := by unfold h; have := pp j; positivity
  have sq (j) : (V.p j-b j)^2 ≤ V.p j*h j := by
    unfold b h
    rw [sub_sub_cancel,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [small j]
  have eh : E h q = e^2*E V.p q/((n:ℝ)+1) := by
    rw [E,E,mul_sum,sum_div]
    exact sum_congr rfl fun j _ => by unfold h;ring
  have t := CradleEdge.mixed (fun j => (pp j).le) ph sq q (V.v l)
  simp only [b,sub_sub_cancel,eh,unit] at t
  have v : e^2*E V.p q/((n:ℝ)+1)*(1/m l) ≤ 2*e^2 := by
    calc
      _ ≤ e^2*(((n:ℝ)+1)*(2*m l))/((n:ℝ)+1)*(1/m l) := by gcongr
      _ = _ := by field_simp
  nlinarith only [pe,t.trans v,sq_nonneg e]

theorem split_test (V : Spectral x m k) (x0 : x 0 = 0)
    (mm : ∀ i j, m i ≤ 2*m j) (pe : 0 ≤ e)
    (edge : ∀ j, 0 ≤ x j ∧ x j < 4*T) (cross : ∀ i j, k i ≤ T*m j)
    (small : ∀ j, d j^2*((n:ℝ)+1) ≤ e^2*V.p j^2)
    (big : ∀ j, (z j-d j-V.p j)^2*(4*T-x j) ≤ e^2*V.p j^2*x j)
    (i : Fin n) :
    |∑ j, (z j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)| ≤ 7*e ∧
    |∑ j, (z j-V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j)| ≤ 5*e := by
  obtain ⟨left,right⟩ := CradleCompare.test (z:=fun j => z j-d j) V pe edge cross big i
  have flux (l) := small_part V pe small (F V i) l (avg V x0 i (fun j => mm j l))
  have pm := V.hm i.castSucc
  have norm : E V.p (fun j => m i.castSucc * V.v i.castSucc j) ≤
        ((n:ℝ)+1)*(2*m i.castSucc) := by
    calc
      _ = (m i.castSucc)^2*E V.p (V.v i.castSucc) := by
        rw [E,E,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = m i.castSucc := by rw [unit];field_simp
      _ ≤ _ := by nlinarith only [pm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pm.le]
  have term := small_part V pe small _ _ norm
  constructor
  · have eq : (∑ j, (z j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)) =
        (∑ j, (z j-d j-V.p j)*V.v i.castSucc j*(2*F V i j-m i.castSucc*V.v i.castSucc j)) +
        2*(∑ j, d j*F V i j*V.v i.castSucc j) -
        (∑ j, d j*(m i.castSucc*V.v i.castSucc j)*V.v i.castSucc j) := by
      rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [eq,abs_le]
    rw [abs_le] at term left
    have h := abs_le.mp (flux i.castSucc)
    constructor <;> linarith only [h.1,h.2,term.1,term.2,left.1,left.2]
  have eq : (∑ j, (z j-V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j)) =
      (∑ j, (z j-d j-V.p j)*F V i j*(V.v i.castSucc j+V.v i.succ j)) +
      (∑ j, d j*F V i j*V.v i.castSucc j) + (∑ j, d j*F V i j*V.v i.succ j) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [eq,abs_le]
  rw [abs_le] at right
  have h := abs_le.mp (flux i.castSucc)
  have r := abs_le.mp (flux i.succ)
  constructor <;> linarith only [h.1,h.2,r.1,r.2,right.1,right.2]

theorem components (V : Spectral x m k) (W : Spectral y M K)
    (x0 : x 0 = 0) (y0 : y 0 = 0) (pc : 0 < c)
    (mom : moments n x z y (wf W c))
    (pt : 0 < T) (edge : ∀ j, 0 ≤ x j ∧ x j < 4*T)
    (mm : ∀ i j, m i ≤ 2*m j)
    (cross : ∀ i j, k i ≤ T*m j)
    (lower : ∀ i j, T*m j ≤ 8*k i)
    (pa : 0 ≤ a) (pe : 0 ≤ e)
    (lo : ∀ j, V.p j ≤ 2*z j)
    (rel : ∀ j, (z j-V.p j)^2 ≤ a*V.p j^2*x j/T + e^2*V.p j^2/((n:ℝ)+1))
    (small : ∀ j, d j^2*((n:ℝ)+1) ≤ e^2*V.p j^2)
    (big : ∀ j, (z j-d j-V.p j)^2*(4*T-x j) ≤ e^2*V.p j^2*x j)
    (i : Fin n) :
    let r := 7*e+48*a+96*e^2
    (2*i.val ≤ n → |M i.castSucc/c - m i.castSucc| ≤ r*m i.castSucc) ∧
    (2*i.val+1 ≤ n → |K i/c - k i| ≤ r*k i) := by
  let h := fun j => a*V.p j*x j/T + e^2*V.p j/((n:ℝ)+1)
  have ph (j) : 0 ≤ h j := by
    have pw := V.pp j
    have px := (edge j).1
    unfold h;positivity
  have sq (j) : (V.p j-z j)^2 ≤ V.p j*h j := by
    rw [sub_sq_comm]
    refine (rel j).trans_eq ?_
    unfold h;ring
  have u : Couple V W z h c := ⟨x0,y0,pc,mom,ph,lo,sq⟩
  have fk (l : Fin n) {g : ℝ} (mg : ∀ j, m j ≤ g) :
      E h (F V l) ≤ a*(k l/T) + e^2*g := by
    calc
      _ = a*(k l/T) + e^2*E V.p (F V l)/((n:ℝ)+1) := by
        rw [←flux_sq V l,E,E,sum_div,mul_sum,mul_sum,sum_div,←sum_add_distrib]
        exact sum_congr rfl fun j _ => by unfold h;ring
      _ ≤ _ := by
        apply add_le_add le_rfl
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left (avg V x0 l mg) (sq_nonneg e)]
  have pm := V.hm i.castSucc
  have pk := V.hk i
  obtain ⟨ma,sp⟩ := split_test V x0 mm pe edge cross small big i
  dsimp only
  constructor
  · intro hi
    have f (l : Fin n) : E h (F V l) ≤ (a+2*e^2)*m i.castSucc := by
      refine (fk l (fun j => mm j i.castSucc)).trans ?_
      have h : k l/T ≤ m i.castSucc := (div_le_iff₀ pt).mpr (by linarith only [cross l i.castSucc])
      linarith only [mul_le_mul_of_nonneg_left h pa]
    have t := mass_error u i hi (by positivity : 0 ≤ a+2*e^2) f
    rw [abs_le] at t ma ⊢
    constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_left ma.1 pm.le,
      mul_le_mul_of_nonneg_left ma.2 pm.le,mul_nonneg pa pm.le,mul_nonneg (sq_nonneg e) pm.le]
  intro hi
  have fk' : E h (F V i) ≤ (4*a+8*e^2)*(k i/T) := by
    have lm (j) : m j ≤ 8*(k i/T) := by
      rw [←mul_div_assoc,le_div_iff₀ pt]
      linarith only [lower i j]
    refine (fk i lm).trans ?_
    linarith only [mul_nonneg pa (div_pos pk pt).le]
  have nv : E h (V.v i.succ) ≤ (4*a+8*e^2)*(T/k i) := by
    calc
      _ ≤ (4*a+8*e^2)*E V.p (V.v i.succ) := by
        rw [E,E,mul_sum]
        apply sum_le_sum
        intro j _
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have v := V.pp j
        have r : a*V.p j*x j/T ≤ 4*a*V.p j := by
          rw [div_le_iff₀ pt]
          linarith only [mul_le_mul_of_nonneg_left (edge j).2.le (mul_nonneg pa v.le)]
        have q := div_le_self (mul_nonneg (sq_nonneg e) v.le)
          (by simp : (1:ℝ) ≤ (n:ℝ)+1)
        unfold h
        linarith only [r,q,mul_nonneg (sq_nonneg e) v.le]
      _ ≤ _ := by
        rw [unit]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (V.hm _) pk]
        linarith only [cross i i.succ]
  have t := spring u i hi pt (fun j => ⟨(edge j).1,(edge j).2.le⟩)
    (by positivity : 0 ≤ 4*a+8*e^2) fk' nv
  rw [abs_le] at t sp ⊢
  constructor <;> linarith only [t.1,t.2,mul_le_mul_of_nonneg_left sp.1 pk.le,
    mul_le_mul_of_nonneg_left sp.2 pk.le,mul_nonneg pe pk.le]

theorem ceiling (hn : 1 ≤ n) (V : Spectral x m k) {R : ℝ} (pr : 0 ≤ R)
    (cross : ∀ i j, k i ≤ R*m j) (j) : x j ≤ 4*R := by
  let a := fun l => if j=l then (1:ℝ) else 0
  let i : Fin n := ⟨0,hn⟩
  have h : 0 ≤ ∑ l, V.p l*(4*R-x l)*a l^2 :=
    (mul_nonneg (V.hk i).le (sq_nonneg _)).trans (CradleDual.bond V cross pr a i)
  rw [sum_eq_single j] at h
  · simp only [a,if_true,one_pow,mul_one] at h
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (V.pp j)).mp h)
  · intro b _ ne
    simp [a,Ne.symm ne]
  simp

theorem scale (hn : 1 ≤ n) (V : Spectral x m k) (mm : ∀ i j, m i ≤ 2*m j)
    (kk : ∀ i j, k i ≤ 2*k j) (cross : ∀ i j, k i ≤ T*m j)
    {L : ℝ} (lt : T < L) :
    ∃ R, 0 < R ∧ R ≤ L ∧ (∀ j, x j < 4*R) ∧
      (∀ i j, k i ≤ R*m j) ∧ (∀ i j, R*m j ≤ 8*k i) := by
  let q := fun p : Fin n × Fin (n+1) => k p.1/m p.2
  obtain ⟨⟨l,r⟩,_,b⟩ := exists_max_image univ q
    ⟨(⟨0,hn⟩,0), mem_univ _⟩
  let D := k l/m r
  have dp : 0 < D := div_pos (V.hk l) (V.hm r)
  have de : D ≤ T := (div_le_iff₀ (V.hm r)).mpr (cross l r)
  have ce (i j) : k i ≤ D*m j := (div_le_iff₀ (V.hm j)).mp (b (i,j) (mem_univ _))
  let R := min (2*D) L
  have dl : D < R := lt_min (by linarith) (de.trans_lt lt)
  refine ⟨R,dp.trans dl,min_le_right _ _,fun j => ?_,fun i j => ?_,fun i j => ?_⟩
  · linarith only [ceiling hn V dp.le ce j,dl]
  · exact (ce i j).trans (mul_le_mul_of_nonneg_right dl.le (V.hm j).le)
  have e : D*m r = k l := div_mul_cancel₀ _ (V.hm r).ne'
  have h : R ≤ 2*D := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right h (V.hm j).le,
    mul_le_mul_of_nonneg_left (mm j r) dp.le,e,kk l i]

theorem remote {u v : Vec n} (s : smallSums u v) {G : ℝ} (pg : 0 < G)
    (lo : ∀ i, 0 ≤ u i) (lv : ∀ i, 0 ≤ v i)
    (a : StrictMono u) (b : StrictMono v) (j)
    (far : ∀ i, u i ≠ v i → G ≤ u i-u j ∧ G ≤ v i-v j)
    (fix : u j = v j) :
    Real.log (scaleP (fun i => v i^2) j) - Real.log (scaleP (fun i => u i^2) j) ≤ 8/G := by
  let S := univ.filter fun i => G ≤ u i-u j ∧ G ≤ v i-v j
  have spec (i) : i ∈ S ↔ G ≤ u i-u j ∧ G ≤ v i-v j := by simp [S]
  have iv : interval S := by
    intro i hi k _ l h _
    obtain ⟨d,r⟩ := (spec i).mp hi
    apply (spec l).mpr
    constructor <;> linarith only [d,r,a.monotone h,b.monotone h]
  have ss : S ⊆ univ.erase j := by
    intro i hi
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro eq
    have t := ((spec i).mp hi).1
    rw [eq,sub_self] at t
    exact pg.not_ge t
  have step (z : ℝ) (p : -u j ≤ z) :
      ∑ i ∈ S, (Real.log (v i+z)-Real.log (u i+z)) ≤ 2*(1/G) := by
    apply part_log s pg S iv
    · intro i hi
      linarith only [p,((spec i).mp hi).1]
    · intro i hi
      linarith only [p,((spec i).mp hi).2,fix,pg]
    · left;intro i _;ring
    left;intro i _ l _ t; linarith only [a.monotone t]
  have nz (f : Vec n) (m : StrictMono f) (p : ∀ i, 0 ≤ f i) :
      ∀ i ∈ univ.erase j, |f j^2-f i^2| ≠ 0 := by
    have sm : StrictMono (fun i => f i^2) := fun i k l => (sq_lt_sq₀ (p i) (p k)).mpr (m l)
    exact fun i hi => abs_ne_zero.mpr (sub_ne_zero.mpr (sm.injective.ne (Ne.symm (mem_erase.mp hi).1)))
  have fac {x y : ℝ} (p : 0 ≤ x) (h : G ≤ y-x) :
      Real.log |x^2-y^2| = Real.log (y+x)+Real.log (y+ -x) := by
    rw [abs_sub_comm,sq_sub_sq,abs_mul,abs_of_pos (show 0 < y+x by linarith),
      abs_of_pos (pg.trans_le h),Real.log_mul (show y+x ≠ 0 by linarith)
        (pg.trans_le h).ne',sub_eq_add_neg]
  rw [scaleP,scaleP,Real.log_prod (nz v b lv),Real.log_prod (nz u a lo),←sum_sub_distrib]
  calc
    _ = ∑ i ∈ S, (Real.log |v j^2-v i^2| - Real.log |u j^2-u i^2|) := by
      symm
      apply sum_subset ss
      intro i _ ns
      have h : u i = v i := Classical.byContradiction fun ne => ns ((spec i).mpr (far i ne))
      rw [fix,h,sub_self]
    _ = ∑ i ∈ S, ((Real.log (v i+u j)-Real.log (u i+u j)) +
      (Real.log (v i+ -u j)-Real.log (u i+ -u j))) := by
      refine sum_congr rfl fun i hi => ?_
      rw [fac (lv j) ((spec i).mp hi).2,fac (lo j) ((spec i).mp hi).1,fix]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [step (u j) (by linarith [lo j]),step (-u j) le_rfl,
        show 8/G = 8*(1/G) by ring,show 0 < 1/G by positivity]
theorem newgrid (hn : 0 < n)
    {u v g : Vec n} {s : ℝ}
    (V : Spectral (fun i => u i^2) m k)
    (W : Spectral (fun i => v i^2) M K)
    (h0 : u 0 = 0) (g0 : v 0 = 0) (hg : ∀ i, 3200 ≤ g i)
    (a : StrictMono u) (b : StrictMono v)
    (ag : ∀ j, (∀ i, i ≠ j → g j ≤ |u i-u j| ∧ g j ≤ |v i-v j|) ∨
      (∀ i, u i ≠ v i → g j ≤ u i-u j ∧ g j ≤ v i-v j))
    (ss : s^2 = 1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s → u j = v j)
    (discrepancy : CradleScale.smallSums u v) :
    ∃ (c : ℝ) (z : Vec n), 0<c ∧ (∀ i, |V.p i-z i| ≤ (32/g i)*V.p i) ∧
      moments n (fun i => u i^2) z (fun i => v i^2) (wf W c) := by
  let x := fun i => u i^2
  let y := fun i => v i^2
  have pu (i) : 0 ≤ u i := h0 ▸ a.monotone (Fin.zero_le i)
  have pv (i) : 0 ≤ v i := g0 ▸ b.monotone (Fin.zero_le i)
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (a h)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (pv i) (pv j)).mpr (b h)
  have x0 : x 0 = 0 := by simp [x,h0]
  have y0 : y 0 = 0 := by simp [y,g0]
  let c := V.p 0*CradleWave.P x/(W.p 0*CradleWave.P y)
  have pc : 0 < c := div_pos (mul_pos (V.pp _) (CradleWave.pp hx x0))
    (mul_pos (W.pp _) (CradleWave.pp hy y0))
  have eq : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x :=
    div_mul_cancel₀ _ (mul_pos (W.pp _) (CradleWave.pp hy y0)).ne'
  have pg (i) : 0 < g i := by linarith [hg i]
  suffices ∃ z : Vec n, (∀ i, |wf V 1 i-z i| ≤ (32/g i)*wf V 1 i) ∧ moments n x z y (wf W c) by
    obtain ⟨z,h,mom⟩ := this
    exact ⟨c,z,pc,by simpa [wf] using h,mom⟩
  apply CradleEdge.variable_grid V W x0 hx y0 hy hn c s (fun i => 32/g i) (fun i => div_nonneg (by norm_num) (pg i).le) eq ss
  intro j hj
  have fixed := common j hj
  refine ⟨by rw [fixed],?_⟩
  have p (w : Fin (n+1) → ℝ) (hw : StrictMono w) :
      0 < CradleScale.scaleP w j :=
    Finset.prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr (hw.injective.ne (Ne.symm (Finset.mem_erase.mp hi).1)))
  refine CradleScale.change_weight (V.pp _) (W.pp _) pc (hg j) ?_ (p x hx) (p y hy)
    ?_ ?_
  · rw [mul_assoc,CradleScale.product_identity V hn x0 hx,CradleScale.product_identity W hn y0 hy]
    exact eq.symm
  · rcases ag j with gap|far
    · exact CradleEdge.logbound (small_rev discrepancy) (pg j) pv pu b a j
        (fun i ne => (gap i ne).2) (fun i ne => (gap i ne).1) fixed.symm
    exact remote (small_rev discrepancy) (pg j) pv pu b a j
      (fun i ne => (far i (Ne.symm ne)).symm) fixed.symm
  rcases ag j with gap|far
  · exact CradleEdge.logbound discrepancy (pg j) pu pv a b j
      (fun i ne => (gap i ne).1) (fun i ne => (gap i ne).2) fixed
  exact remote discrepancy (pg j) pu pv a b j far fixed


theorem strips {n s B g x : ℝ}
    (pn : 1 ≤ n) (ps : 3200 ≤ s) (pb : 16 ≤ B) (hg : s ≤ g)
    (geo : 4*(n*s*B)^2-x ≤ 256*n^2*g^2) :
    let Q := n*s*B
    let L := (1+128/B^2)*Q^2
    Q^2 ≤ L ∧ L ≤ 2*Q^2 ∧ 4*L-x ≤ 1024*n^2*g^2 := by
  have b : 0 < B := by linarith
  have p : 0 < s := by linarith
  have e : 128/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith only [pb]
  have f : (1+128/B^2)*(n*s*B)^2=(n*s*B)^2+128*n^2*s^2 := by field_simp
  have r : n^2*s^2 ≤ n^2*g^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hg 2) (sq_nonneg _)
  dsimp only
  refine ⟨le_mul_of_one_le_left (sq_nonneg _) (by simp; positivity),
    mul_le_mul_of_nonneg_right (by linarith only [e]) (sq_nonneg _),?_⟩
  linarith only [geo,f,r,mul_nonneg (sq_nonneg n) (sq_nonneg g)]

theorem leak {n s B w z : ℝ}
    (pn : 1 ≤ n) (ps : 3200 ≤ s) (pb : 16 ≤ B) (pw : 0 < w)
    (diff : |w-z| ≤ (32/(n*s*B/4))*w) :
    w ≤ 2*z ∧ (z-w)^2*(n+1) ≤ (8192/(s*B))^2*w^2 := by
  have b : 0 < B := by linarith
  have p : 0 < s := by linarith
  have u : 0 < n := by linarith
  have d : 32/(n*s*B/4) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have f : 1*3200*16 ≤ n*s*B := by gcongr
    linarith only [f]
  constructor
  · linarith only [(abs_le.mp diff).2,mul_le_mul_of_nonneg_right d pw.le]
  have h : (z-w)^2 ≤ (32/(n*s*B/4)*w)^2 := by
    rw [sub_sq_comm,←sq_abs (w-z)]
    exact pow_le_pow_left₀ (abs_nonneg _) diff _
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ n+1 by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_pow,div_pow (8192:ℝ),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have g : n+1 ≤ 4096*n^2 := by nlinarith only [pn]
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ w^2*s^2*B^2 by positivity)]

theorem reduce {nR s B g w z u : ℝ}
    (pn : 1 ≤ nR) (ps : 3200 ≤ s) (pb : 16 ≤ B) (hg : s ≤ g)
    (geo : 4*(nR*s*B)^2-u^2 ≤ 256*nR^2*g^2)
    (pw : 0 < w) (pt : 0 < T) (lt : T ≤ (1+128/B^2)*(nR*s*B)^2)
    (xu : u^2 < 4*T)
    (diff : |w-z| ≤ (32/(if u < nR*s*B/4 then nR*s*B/4 else g))*w) :
    let e := 8192/(s*B)
    let a := 32768/s^2
    let d := if u < nR*s*B/4 then z-w else 0
    w ≤ 2*z ∧ (z-w)^2 ≤ a*w^2*u^2/T + e^2*w^2/(nR+1) ∧
      d^2*(nR+1) ≤ e^2*w^2 ∧ (z-d-w)^2*(4*T-u^2) ≤ e^2*w^2*u^2 := by
  have p : 0 < nR := by linarith
  have r : 0 < s := by linarith
  have b : 0 < B := by linarith
  dsimp only
  split_ifs at diff ⊢ with h
  · obtain ⟨lo,q⟩ := leak pn ps pb pw diff
    refine ⟨lo,le_add_of_nonneg_of_le (by positivity)
      ((le_div_iff₀ (by positivity)).mpr q),q,?_⟩
    rw [sub_sub_cancel,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  obtain ⟨q,v,bd⟩ := strips pn ps pb hg geo
  have hi : (1+128/B^2)*(nR*s*B)^2 ≤ 32*u^2 := by
    have t : (nR*s*B/4)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) (not_lt.mp h) 2
    linarith only [v,t]
  obtain ⟨lo,ab,cd⟩ := cradle_upper_edge_spacing_weight p ps pb hg q hi
    (by linarith only [xu,lt]) bd pw diff
  refine ⟨lo,le_add_of_le_of_nonneg ((le_div_iff₀ pt).mpr
    ((mul_le_mul_of_nonneg_left lt (sq_nonneg _)).trans ab)) (by positivity),?_,?_⟩
  · rw [zero_pow (by decide : 2 ≠ 0),zero_mul];positivity
  rw [sub_zero]
  exact (mul_le_mul_of_nonneg_left (by linarith only [lt]) (sq_nonneg _)).trans cd

end
end CradleRemote

open CradleRemote
set_option maxHeartbeats 2400000

theorem spring_chain_upper_band_discrepancy_stability {n : ℕ} (hn : 0 < n)
    {f u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {B s σ R : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (h0 : u 0 = 0) (g0 : v 0 = 0) (ps : 6400 ≤ s) (pb : 16 ≤ B) (bn : B ≤ n)
    (fu : ∀ i, |u i-f i| ≤ 4) (fv : ∀ i, |v i-f i| ≤ 4)
    (ub : ∀ i, f i ≤ 2*n*s*B)
    (gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (au : ∀ i j, i < j → s ≤ u j-u i) (av : ∀ i j, i < j → s ≤ v j-v i)
    (mm : ∀ i, m i.rev = m i) (mm' : ∀ i, M i.rev = M i)
    (km : ∀ i, k i.rev = k i) (km' : ∀ i, K i.rev = K i)
    (ss : σ^2 = 1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = σ → u j = v j)
    (far : ∀ i, u i ≠ v i → (n:ℝ)*s*B/2 ≤ u i ∧ (n:ℝ)*s*B/2 ≤ v i)
    (discrepancy : CradleScale.smallSums u v)
    (pr : 0 ≤ R) (ur : R ≤ 1+64/B^2)
    (old : spring_chain_contrast m k ≤ R) (cross : ∀ i j, k i ≤ R*((n:ℝ)*s*B)^2*m j)
    (small : 7*(8192/(s*B))+48*(32768/s^2)+96*(8192/(s*B))^2 ≤ 1/2) :
    let r := 7*(8192/(s*B))+48*(32768/s^2)+96*(8192/(s*B))^2
    spring_chain_contrast M K ≤ (1+2*r)^2*R ∧
      ∀ i j, K i ≤ (1+2*r)^2*R*((n:ℝ)*s*B)^2*M j := by
  let Q := (n:ℝ)*s*B
  let L := (1+128/B^2)*Q^2
  let e := 8192/(s*B)
  let a := 32768/s^2
  let r := 7*e+48*a+96*e^2
  let b := 1+2*r
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < s := by linarith
  have t : 0 < B := by linarith
  have np : (0:ℝ) < n := by linarith
  have pq : 0 < Q := by unfold Q; positivity
  have pe : 0 ≤ e := by unfold e; positivity
  have pa : 0 ≤ a := by unfold a; positivity
  have rp : 0 ≤ r := by unfold r; positivity
  have bp : 0 < b := by unfold b; positivity
  have hu : StrictMono u := fun i j h => sub_pos.mp (p.trans_le (au i j h))
  have hv : StrictMono v := fun i j h => sub_pos.mp (p.trans_le (av i j h))
  obtain ⟨l,pl⟩ := pow_unbounded_of_one_lt (u (Fin.last n)) (by norm_num : (1:ℝ)<2)
  have maxu (i) : 0 ≤ u i ∧ u i ≤ 2^l := by
    exact ⟨h0 ▸ hu.monotone (Fin.zero_le i),(hu.monotone (Fin.le_last i)).trans pl.le⟩
  have move (w : Fin (n+1) → ℝ) (fw : ∀ i, |w i-f i| ≤ 4) (i) :
      |w i/2-f i/2| ≤ 2 := by rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [fw i]
  obtain ⟨g',hg',_,gu',gv',geo'⟩ := CradleEdge.geometry (L:=l) hn
    (by linarith : 3200 ≤ s/2) (by linarith : 4 ≤ B) bn (f:=fun i => f i/2)
    (u:=fun i => u i/2) (v:=fun i => v i/2) (move u fu) (move v fv)
    (fun i => by linarith only [ub i]) (fun i j ne => by linarith only [gs i j ne])
    (fun i j h => by linarith only [au i j h]) (fun i j h => by linarith only [av i j h])
    (fun i => ⟨by linarith [(maxu i).1],by linarith [(maxu i).1,(maxu i).2]⟩)
  let g := fun i => 2*g' i
  have hg (i) : s ≤ g i := by unfold g;linarith only [hg' i]
  have geo (i) : 4*((n:ℝ)*s*B)^2-u i^2 ≤ 256*(n:ℝ)^2*(g i)^2 := by
    unfold g;linarith only [geo' i]
  have gap (w : Fin (n+1) → ℝ) (j i) (h : g' j ≤ |w i/2-w j/2|) :
      g j ≤ |w i-w j| := by
    rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    unfold g;linarith only [h]
  let D := fun j => if u j < Q/4 then Q/4 else g j
  have pd (j) : 3200 ≤ D j := by
    unfold D
    split
    · have q : 1*3200*16 ≤ Q := by unfold Q;gcongr; linarith
      linarith only [q]
    linarith only [ps,hg j]
  have ag (j) : (∀ i, i ≠ j → D j ≤ |u i-u j| ∧ D j ≤ |v i-v j|) ∨
      (∀ i, u i ≠ v i → D j ≤ u i-u j ∧ D j ≤ v i-v j) := by
    unfold D
    split_ifs with h
    · right
      have fj : u j = v j := by
        by_contra ne
        have ⟨q,_⟩ := far j ne
        change Q/2 ≤ u j at q
        linarith
      intro i ne
      have q : Q/2 ≤ u i ∧ Q/2 ≤ v i := far i ne
      constructor <;> linarith only [q.1,q.2,h,fj]
    exact Or.inl fun i ne => ⟨gap u j i (gu' j i ne),gap v j i (gv' j i ne)⟩
  obtain ⟨c,z,pc,diff,mom⟩ := newgrid hn V W h0 g0 pd hu hv ag ss common discrepancy
  have ur2 : R ≤ 2 := by
    have h : 64/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith only [pb]
    linarith only [ur,h]
  have hr := old.trans ur2
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at hr
  have lt : R*Q^2 < L := by
    have h : 64/B^2 < 128/B^2 := by gcongr;norm_num
    exact mul_lt_mul_of_pos_right (by linarith only [ur,h]) (by positivity)
  obtain ⟨T,pt,ut,xu,ct,low⟩ := CradleRemote.scale hn V hr.1 hr.2 cross lt
  let d := fun j => if u j < Q/4 then z j-V.p j else 0
  have spec (j) := CradleRemote.reduce pn (by linarith : 3200 ≤ s) pb (hg j) (geo j) (V.pp j) pt ut (xu j) (diff j)
  have comp (i : Fin n) := components (d:=d) (a:=a) (e:=e) V W (by simp [h0])
    (by simp [g0]) pc mom pt (fun j => ⟨sq_nonneg _,xu j⟩) hr.1 ct low pa pe
    (fun j => (spec j).1) (fun j => (spec j).2.1) (fun j => (spec j).2.2.1)
    (fun j => (spec j).2.2.2) i
  have mc (i) : M i ≤ b*(c*m i) ∧ c*m i ≤ b*M i := by
    refine CradleScale.mirrored mm mm' ?_ i
    intro l hl
    let j : Fin n := ⟨l.val,by omega⟩
    have eq : j.castSucc = l := Fin.ext rfl
    exact cradle_component_factor pc (V.hm l) rp small (by rw [←eq];exact (comp j).1 (by change 2*l.val ≤ n;omega))
  have kc (i) : K i ≤ b*(c*k i) ∧ c*k i ≤ b*K i := by
    refine CradleScale.mirrored km km' ?_ i
    intro l hl
    exact cradle_component_factor pc (V.hk l) rp small ((comp l).2 (by omega))
  change spring_chain_contrast M K ≤ b^2*R ∧ ∀ i j, K i ≤ b^2*R*Q^2*M j
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  rw [spring_chain_contrast_le_iff M K W.hm W.hk]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    linarith only [(mc i).1,mul_le_mul_of_nonneg_left (mc j).2 (mul_nonneg bp.le pr),
      mul_le_mul_of_nonneg_left (old.1 i j) (mul_pos bp pc).le]
  · intro i j
    linarith only [(kc i).1,mul_le_mul_of_nonneg_left (kc j).2 (mul_nonneg bp.le pr),
      mul_le_mul_of_nonneg_left (old.2 i j) (mul_pos bp pc).le]
  intro i j
  have h : k i ≤ R*Q^2*m j := cross i j
  linarith only [(kc i).1,mul_le_mul_of_nonneg_left (mc j).2 (show 0 ≤ b*R*Q^2 by positivity),
    mul_le_mul_of_nonneg_left h (mul_pos bp pc).le]
