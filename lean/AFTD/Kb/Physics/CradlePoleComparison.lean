import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainSecantComparison
import AFTD.Kb.Physics.CradlePoleFrequencyRounding
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.C

/-!
# cradle_pole_comparison

Topic: classical_mechanics   Node: 916616b5a728

Provenance: helper lemma. AFTD helper for the long-chain construction in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

Take a grid with a balanced admissible pole parameter b and any associated sample W. Compare the symmetric chain with squared frequencies W.fᵢ² to the reference with squared frequencies 4W.uᵢ². With A = W.S²/4, total mass times total compliance of the sample times A is at most that of the reference. Its nonzero spectral product is at most Aⁿ exp(h+2nb+200/K) times the corresponding reference product.
-/

namespace CradlePole
open CradleCuts Finset CradleWave
noncomputable section
variable {n K D : ℕ} {h b : ℝ} {G : Grid n K D h}
    (p : Param h b) (W : Sample G b)

namespace Sample
def d := delta G b W.S W.u
def z (i : Fin (n+1)) := W.f i ^ 2 / W.S ^ 2
def y (i : Fin (n+1)) := W.u i ^ 2

theorem pos : 0 < W.S := by linarith [W.lo,rp G]
theorem mf : StrictMono W.f := (f_bounds W.f W.init W.gaps).1
theorem fp (i) : 0 ≤ W.f i := (f_bounds W.f W.init W.gaps).2 i |>.1
theorem yu (i) : W.y i ≤ 1 := by
  unfold y; nlinarith [(W.unit i).1,(W.unit i).2]
theorem yp (i) : 0 ≤ W.y i := sq_nonneg _
theorem my : StrictMono W.y := fun i j ij =>
  (sq_lt_sq₀ (W.unit i).1 (W.unit j).1).mpr (W.mono ij)
theorem mz : StrictMono W.z := fun i j ij => div_lt_div_of_pos_right
  ((sq_lt_sq₀ (W.fp i) (W.fp j)).mpr (W.mf ij)) (sq_pos_of_pos W.pos)
theorem tail_y (i) (hi : G.a ≤ i) :
    3/4 ≤ sn i ∧ W.y i = (sn i)^2 :=
  ⟨G.last.trans ((sm n).monotone hi),by rw [y,(W.tail i hi).1]⟩
theorem tail_z (i) (hi : G.a ≤ i) :
    W.z i = (g h b (sn G.a)+gap G.a i/W.S)^2 := by
  rw [z,←div_pow,(W.tail i hi).2,add_div,mul_div_cancel_left₀ _ W.pos.ne']
theorem db (i) (hi : i ≤ G.a) : W.d i = -q h b (W.y i) := if_pos hi

include p
theorem rel (i) : W.z i = (1+W.d i)*W.y i := by
  rcases le_total i G.a with hi|hi
  · have a : 0 ≤ 1-q h b (W.y i) := by linarith [(qb p (W.yu i)).2,p.small]
    unfold y at a
    rw [z,W.bulk i hi,W.db i hi,mul_pow,mul_div_cancel_left₀ _ (sq_pos_of_pos W.pos).ne',
      g,mul_pow,Real.sq_sqrt a]
    unfold y;ring
  obtain ⟨pi,e⟩ := W.tail_y i hi
  have l : 0 < sn i := by linarith
  rw [W.tail_z i hi,e,d,tail_val G p W.S W.u (W.tail G.a le_rfl).1 hi]
  field_simp;ring

theorem tail_slope (i j) (hi : G.a ≤ i) (ij : i ≤ j) :
    W.z j-W.z i ≤ 2*(W.d j-W.d i) := by
  have hj := hi.trans ij
  obtain ⟨pu,eu⟩ := W.tail_y i hi
  obtain ⟨pv,ev⟩ := W.tail_y j hj
  have ep := gp i j ij
  have pp : 0 < rate n D := by linarith [rp G]
  have sp := W.pos
  have f : gap i j/rate n D ≤ 2*(gap i j/W.S) := by
    rw [← mul_div_assoc,div_le_div_iff₀ pp sp]
    linarith only [mul_le_mul_of_nonneg_left (show W.S ≤ 2*rate n D by linarith [rp G,W.hi]) ep]
  have a := G.thin i j hi ij
  have y1 : W.y j-W.y i ≤ gap i j/W.S/6 := by
    have l := (sm n).monotone ij
    have r : sn j+sn i ≤ 2 := by linarith [(sb j).2,(sb i).2]
    rw [eu,ev]
    nlinarith only [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr l),a,f]
  have b1 := gap_size G W.lo W.hi i hi
  have b2 := gap_size G W.lo W.hi j hj
  have s1 := gb p (sb G.a).1 (sb G.a).2.le
  have q : gap G.a j/W.S - gap G.a i/W.S = gap i j/W.S := by
    unfold gap;ring
  have z1 : 3/4*(gap i j/W.S) ≤ W.z j-W.z i := by
    have v : 3/4 ≤ (g h b (sn G.a)+gap G.a j/W.S)+(g h b (sn G.a)+gap G.a i/W.S) :=
      by linarith [b1.1,b2.1,s1.1,G.last]
    rw [W.tail_z i hi,W.tail_z j hj,sq_sub_sq,
      show g h b (sn G.a)+gap G.a j/W.S - (g h b (sn G.a)+gap G.a i/W.S) =
        gap i j/W.S by linarith]
    exact mul_le_mul_of_nonneg_right v (div_nonneg ep sp.le)
  have z2 : W.z i ≤ 1 + h/1000 := by
    rw [W.tail_z i hi]
    have za : g h b (sn G.a) + gap G.a i/W.S ≤ 1+h/100000 := by
      linarith [b1.2,s1.2,(sb G.a).2]
    have zb : 0 ≤ g h b (sn G.a) + gap G.a i/W.S := by linarith [b1.1,s1.1,G.last]
    nlinarith [pow_le_pow_left₀ zb za 2,p.small,p.pos]
  have z3 : 1+W.d i ≤ 2 := by
    by_contra! u
    have f : 9/16 ≤ W.y i := by rw [eu];nlinarith
    nlinarith [rel p W i,p.small]
  have d0 : W.z j - W.z i ≤ 2*((W.d j-W.d i)*W.y j) := by
    have v := mul_le_mul_of_nonneg_right z3 (sub_nonneg.mpr (W.my.monotone ij))
    linarith only [v,rel p W i,rel p W j,y1,z1,div_nonneg ep sp.le]
  have d1 : 0 ≤ W.d j-W.d i := by
    have l : 0 < W.y j := by rw [ev];nlinarith
    exact nonneg_of_mul_nonneg_left (by linarith [W.mz.monotone ij] : 0 ≤ (W.d j-W.d i)*W.y j) l
  linarith only [d0,mul_le_of_le_one_right d1 (W.yu j)]

theorem limits (i) :
    -h/100 ≤ W.d i ∧ W.d i ≤ h/10 ∧
      (W.y i < 1/4 → 0 ≤ W.d i) ∧ (b=0 → 0 ≤ W.d i) := by
  have dl (j) (hi : j ≤ G.a) :
      -h/100 ≤ W.d j ∧ W.d j ≤ 0 ∧ (W.y j < 1/4 → 0 ≤ W.d j) ∧ (b=0 → 0 ≤ W.d j) := by
    rw [W.db j hi]
    obtain ⟨l,r⟩ := qb p (W.yu j)
    exact ⟨by linarith,by linarith,fun q => by rw [zero_q _ _ _ p.pos q];simp,
      fun e => by simp [q,e]⟩
  rcases le_total i G.a with hi|hi
  · obtain ⟨l,u,v⟩ := dl i hi
    exact ⟨l,by linarith [p.pos],v⟩
  have r := tail_slope p W G.a i le_rfl hi
  have v := W.mz.monotone hi
  have a := dl G.a le_rfl
  obtain ⟨pu,eu⟩ := W.tail_y i hi
  have e : 1-h/4 ≤ W.y i := by
    have t := W.my.monotone hi
    rw [(W.tail_y G.a le_rfl).2] at t
    exact G.tail.trans t
  have l : 9/16 ≤ W.y i := by rw [eu];nlinarith
  refine ⟨by linarith [a.1],?_,by intro;linarith,fun q => by linarith [a.2.2.2 q]⟩
  have t := (gap_size G W.lo W.hi i hi)
  obtain ⟨x,y⟩ := gb p (sb G.a).1 (sb G.a).2.le
  have u : W.z i ≤ W.y i + h/1000 := by
    have v : g h b (sn G.a) + gap G.a i/W.S ≤ sn i + h/100000 :=
      by linarith [(sm n).monotone hi,t.2.1]
    have z : 0 ≤ g h b (sn G.a) + gap G.a i/W.S := by linarith [t.1,G.last]
    rw [W.tail_z i hi,eu]
    nlinarith [pow_le_pow_left₀ z v 2,p.pos,p.small,
      mul_le_of_le_one_right p.pos.le (sb i).2.le]
  by_contra! q
  nlinarith [rel p W i,p.pos]

theorem slopes (i j) (ij : i < j) :
    link h b (W.y i) (W.y j) (W.z i) (W.z j) (W.d i) (W.d j) ∧
    link h b (W.y j) (W.y i) (W.z j) (W.z i) (W.d j) (W.d i) := by
  have core (i j) (ij : i < j) (hi : j ≤ G.a) :
      link h b (W.y i) (W.y j) (W.z i) (W.z j) (W.d i) (W.d j) ∧
      link h b (W.y j) (W.y i) (W.z j) (W.z i) (W.d j) (W.d i) := by
    rw [W.db i (ij.le.trans hi),W.db j hi]
    apply both_bulk p (W.yp i) (W.my ij) (W.yu j) _ _ (W.mz ij)
    · rw [rel p W i,W.db i (ij.le.trans hi)]
    · rw [rel p W j,W.db j hi]
  by_cases a : j ≤ G.a
  · exact core _ _ ij a
  rcases lt_or_ge i G.a with t|t
  · have ai := (not_le.mp a).le
    obtain ⟨v,w⟩ := core i G.a t le_rfl
    have mx (i) (l : i ≤ G.a) : W.d i ≤ 0 := by
      rw [W.db i l]; exact neg_nonpos.mpr (qb p (W.yu i)).1
    refine cross p (W.my ij) (W.yu j) (W.mz t) (W.mz.monotone ai)
      (mx _ t.le) (mx _ le_rfl) ?_ ?_ v w (W.my.monotone ai)
    · linarith [tail_slope p W G.a j le_rfl ai,W.mz.monotone ai]
    · have lo := mul_le_mul_of_nonneg_right (limits p W i).1 (W.yp i)
      have up := mul_le_mul_of_nonneg_right (limits p W j).2.1 (W.yp j)
      linarith only [rel p W i,rel p W j,lo,up,W.yu j,p.pos,
        mul_le_of_le_one_right p.pos.le (W.yu i),mul_le_of_le_one_right p.pos.le (W.yu j)]
  exact both_tail p (W.my ij).le (W.yu j) (W.mz ij)
    (tail_slope p W i j t ij.le) (limits p W i).2.1 (limits p W j).2.1

end Sample
end
end CradlePole


namespace CradlePole
open Finset CradleWave
open CradleCuts hiding P
noncomputable section
variable {n K D : ℕ} {h b : ℝ} {G : Grid n K D h}
    (p : Param h b) (W : Sample G b)

namespace Sample

theorem change_sq {s t : ℝ} (ps : 0 ≤ s) (pt : 0 ≤ t) (su : s ≤ 2) (tu : t ≤ 2)
    {r : ℝ} (m : |s-t| ≤ r) : |s^2-t^2| ≤ 4*r := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ps pt)]
  exact mul_le_mul (by linarith) m (abs_nonneg _) (by norm_num)

include p
theorem change (i) :
    |W.d i - delta G b (rate n D) sn i| ≤ 256/rate n D := by
  have r : 0 < rate n D := by linarith [rp G]
  have pi := (W.unit i).1
  have pu := (W.unit i).2
  obtain ⟨v,w⟩ := sb i
  rcases le_total i G.a with hi|hi
  · have s := change_sq pi v (by linarith) (by linarith) (W.near i)
    rw [W.db i hi,delta,if_pos hi,y]
    rw [abs_le] at s ⊢
    have rp : 0 ≤ 1/rate n D := by positivity
    have eq : 256/rate n D = 256*(1/rate n D) := by ring
    have eq2 : 4/rate n D = 4*(1/rate n D) := by ring
    have e : sn i^2 ≤ 1 := by nlinarith
    rcases le_total ((W.u i)^2) ((sn i)^2) with z|z
    · have a := (qdiff p z e).1
      have b := qlip p z e
      constructor <;> linarith [s.1]
    · have a := (qdiff p z (W.yu i)).1
      have b := qlip p z (W.yu i)
      constructor <;> linarith [s.2]
  obtain ⟨l,u,m⟩ := gap_size G W.lo W.hi i hi
  have f := G.high i hi
  have s := (W.tail_y i hi).1
  have vs : 0 < sn i := by linarith
  have g0 := gp _ _ hi
  have a := gb p (sb G.a).1 (sb G.a).2.le
  have ap : 0 ≤ g h b (sn G.a) := by linarith [G.last,a.1]
  have ag : g h b (sn G.a) ≤ 1 := a.2.trans (sb G.a).2.le
  rw [d,tail_val G p W.S W.u (W.tail G.a le_rfl).1 hi,tail_val G p _ sn rfl hi,
    sub_sub_sub_cancel_right]
  refine le_trans (change_sq (by positivity) (by positivity)
    ((div_le_iff₀ vs).mpr (by linarith [G.stop]))
    ((div_le_iff₀ vs).mpr (by linarith [G.stop])) (r := 16/rate n D) ?_) ?_
  · rw [←sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos vs,div_le_iff₀ vs]
    refine m.trans ?_
    field_simp
    linarith
  · field_simp;norm_num

theorem drift :
    |total W.d-total (delta G b (rate n D) sn)| ≤ 100/K := by
  have k : (16384:ℝ) ≤ K := by exact_mod_cast G.big
  have kp : 0 < (K:ℝ) := by linarith
  have r : 0 < rate n D := by linarith [rp G]
  rw [total,total,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => change p W i).trans ?_)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel,
    nsmul_eq_mul,←mul_div_assoc,div_le_div_iff₀ r kp]
  have e := rate_bound G
  push_cast at e
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) kp.le]

theorem drift_bounds (ub : balance G b ≤ 0) (lb : b=0 ∨ balance G b = 0) :
    total W.d ≤ h+2*n*b+200/K ∧
      (h + 2*n*b ≤ total W.d ∨ b=0 ∧ ∀ i, 0 ≤ W.d i) := by
  have e := abs_le.mp (drift p W)
  unfold balance at ub lb
  refine ⟨by linarith [e.2,show 200/(K:ℝ) = 2*(100/(K:ℝ)) by ring],?_⟩
  rcases lb with r|r
  · exact Or.inr ⟨r,fun i => (limits p W i).2.2.2 r⟩
  · exact Or.inl (by linarith [e.1])

theorem determinant_est :
    P (fun i => W.f i^2) ≤ ((W.S^2/4)^n*P (fun i => 4*W.y i))*Real.exp (total W.d) := by
  let I := (univ : Finset (Fin (n+1))).erase 0
  have e (i) : W.f i^2 ≤ W.S^2/4*(4*W.y i) * Real.exp (W.d i) := by
    have t := rel p W i
    unfold z at t
    rw [(div_eq_iff (sq_pos_of_pos W.pos).ne').mp t]
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (W.d i))
      (mul_nonneg (sq_nonneg W.S) (W.yp i))
    linarith only [a]
  apply (prod_le_prod (s:=I) (fun i _ => sq_nonneg _) (fun i _ => e i)).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,←Real.exp_sum]
  have c : I.card = n := by simp [I,card_erase_of_mem]
  rw [c]
  exact le_rfl

end Sample
end
end CradlePole

theorem cradle_pole_comparison{n K D : ℕ} {h b : ℝ} {G : CradlePole.Grid n K D h}
    (p : CradlePole.Param h b) (W : CradlePole.Sample G b)
    (ub : CradlePole.balance G b ≤ 0) (lb : b=0 ∨ CradlePole.balance G b = 0)
    {m M : Fin (n+1) → ℝ} {k R : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun i => W.f i^2) m k)
    (U : CradleCuts.Spectral (fun i => 4*W.y i) M R) :
    W.S^2/4*((∑ i, m i)*(∑ i, (k i)⁻¹)) ≤ (∑ i, M i)*(∑ i, (R i)⁻¹) ∧
    CradleWave.P (fun i => W.f i^2) ≤
      ((W.S^2/4)^n*CradleWave.P (fun i => 4*W.y i))*Real.exp (h+2*n*b+200/K) := by
  obtain ⟨up,lo⟩ := CradlePole.Sample.drift_bounds p W ub lb
  have e := CradlePole.Sample.limits p W
  have hx : StrictMono (fun i => W.f i^2) :=
    fun i j ij => (sq_lt_sq₀ (W.fp i) (W.fp j)).mpr (W.mf ij)
  have hy : StrictMono (fun i => 4*W.y i) :=
    fun i j ij => mul_lt_mul_of_pos_left (W.my ij) (by norm_num)
  have y0 : 4*W.y 0 = 0 := by
    have a := (W.bounds 0).1
    simp [CradlePole.jt] at a
    simp [CradlePole.Sample.y,le_antisymm a (W.unit 0).1]
  have ps := sq_pos_of_pos W.pos
  constructor
  · refine spring_chain_secant_comparison V U (by simp [W.init]) hx y0 hy p.pos p.small
      p.nonneg ps (fun _ => rfl) ?_ W.yu (fun i => (e i).1) (fun i => (e i).2.1)
      (fun i => (e i).2.2.1) lo ?_
    · intro i
      exact ((div_eq_iff ps.ne').mp (CradlePole.Sample.rel p W i)).trans (mul_comm _ _)
    · intro i j h
      rcases lt_or_gt_of_ne h with r|r
      · exact (CradlePole.Sample.slopes p W i j r).1
      · exact (CradlePole.Sample.slopes p W j i r).2
  · exact (CradlePole.Sample.determinant_est p W).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr up) (mul_nonneg (by positivity)
        (CradleWave.pp hy y0).le))
