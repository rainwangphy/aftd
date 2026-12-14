import AFTD.Prelude
import AFTD.Kb.Physics.CradleBalancedPoleParameter
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.PerfectCradleArithmeticGeometricBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# cradle_pole_frequency_rounding

Topic: classical_mechanics   Node: db11d28ff877

Provenance: helper lemma. AFTD helper for the long-chain construction in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

For any grid G and admissible pole parameter b there exists a sample with positive odd integer frequency gaps at most D, starting at zero. The scale S lies between D/t and D/t+8. Its increasing reference coordinates uᵢ in [0,1) differ from sin(it) by at most 4t/D and satisfy the low-frequency bounds in Sample. The frequencies are Sg(uᵢ) up to the cutoff a and Sg(sin(at)) + 65537(i−a) thereafter, with uᵢ = sin(it) from a onwards.
-/

namespace CradlePole
open CradleCuts Finset CradleWave
noncomputable section
variable {n K D : ℕ} {h b : ℝ} (G : Grid n K D h) (p : Param h b)

def goal (G : Grid n K D h) (b : ℝ) (i : Fin (n+1)) :=
  rate n D * g h b (sn i)

include p
theorem step (i : Fin n) (hi : i.succ ≤ G.a) :
    2 < goal G b i.succ-goal G b i.castSucc ∧ goal G b i.succ-goal G b i.castSucc ≤ D := by
  have l : i.val+1 ≤ G.a.val := hi
  obtain ⟨x,y⟩ := bulk_step l G.a.isLt G.cut
  have s := gdiff p (sb i.castSucc).1 ((sm n).monotone (Fin.castSucc_le_succ i))
    (sb i.succ).2.le
  have pt := tp (show 0 < n+1 by omega)
  have id : sn i.succ-sn i.castSucc =
      (CradleMean.y (n+1) (i.val+1) - CradleMean.y (n+1) i.val) * t (n+1) := by
    unfold CradleMean.y sn t
    unfold t at pt
    rw [sub_mul,div_mul_cancel₀ _ pt.ne',div_mul_cancel₀ _ pt.ne']
    rfl
  have a : 2*t (n+1) < K*(sn i.succ-sn i.castSucc) := by
    rw [id,←mul_assoc]
    exact mul_lt_mul_of_pos_right x pt
  have w : sn i.succ-sn i.castSucc ≤ t (n+1) := by
    rw [id]
    exact mul_le_of_le_one_left pt.le y
  have v : 2*(K:ℝ) ≤ D := by linarith [G.wide,Nat.cast_nonneg (α:=ℝ) K]
  unfold goal rate
  rw [←mul_sub,div_mul_eq_mul_div,lt_div_iff₀ pt,div_le_iff₀ pt]
  have t0 := (sm n) (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  constructor
  · nlinarith only [a,mul_le_mul_of_nonneg_left s.1 (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul_of_nonneg_right v (sub_nonneg.mpr t0.le)]
  · exact mul_le_mul_of_nonneg_left (s.2.trans w) (by positivity)

theorem rounded :
    ∃ f : Vec n, f 0 = 0 ∧
      (∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) ∧
      (∀ i, i ≤ G.a → goal G b i ≤ f i ∧ f i ≤ goal G b i+2) ∧
      ∀ i, G.a ≤ i → f i = f G.a + gap G.a i := by
  classical
  let F := fun i v (r : ℕ) => Odd r ∧ r ≤ D ∧ goal G b i - v ≤ r ∧
    (r:ℝ) ≤ goal G b i - v + 2
  let nxt := fun i v => if e : ∃ r, F i v r then e.choose else D
  let step' := fun (i : Fin n) (v : ℝ) => v +
    if i.succ ≤ G.a then (nxt i.succ v : ℝ) else 65537
  let f := fun i : Fin (n+1) => Fin.induction (motive := fun _ => ℝ) 0 step' i
  have z : f 0 = 0 := by simp [f]
  have e (i : Fin n) : f i.succ = step' i (f i.castSucc) := by simp [f]
  have r (i) (hi : i ≤ G.a) : goal G b i ≤ f i ∧ f i ≤ goal G b i+2 := by
    induction i using Fin.induction with
    | zero => simp [goal,sn,g,z]
    | succ i ih =>
      obtain ⟨l,w⟩ := ih ((Fin.castSucc_le_succ i).trans hi)
      obtain ⟨a,c⟩ := step G p i hi
      have d : ∃ r, F i.succ (f i.castSucc) r :=
        CradleMean.next_odd G.odd _ (by linarith) (by linarith)
      have u := d.choose_spec.2.2
      rw [e]
      unfold step' nxt
      rw [if_pos hi,dif_pos d]
      constructor <;> linarith [u.1,u.2]
  refine ⟨f,z,?_,r,?_⟩
  · intro i
    rw [e]
    unfold step'
    split
    · unfold nxt
      split
      · next d => exact ⟨_,d.choose_spec.1,d.choose_spec.2.1,by ring⟩
      · exact ⟨_,G.odd,le_rfl,by ring⟩
    exact ⟨65537,⟨32768,by decide⟩,G.cap,by push_cast;ring⟩
  · intro i
    induction i using Fin.induction with
    | zero => intro ha; exact False.elim (G.start.not_ge ha)
    | succ i ih =>
      intro ai
      rcases ai.eq_or_lt with u|u
      · rw [←u];simp [gap]
      have l : G.a ≤ i.castSucc := by
        change G.a.val ≤ i.val
        change G.a.val < i.val+1 at u
        omega
      rw [e,ih l]
      unfold step'
      rw [if_neg u.not_ge]
      simp only [gap,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      ring

omit p in
theorem sine_room {z : ℝ} (pz : 0 ≤ z) (uz : z ≤ Real.pi/2)
    (sz : 1/4 ≤ z) : Real.sin z + 1/10000 ≤ z := by
  have l := Real.mul_le_sin (x := z/2) (by positivity) (by linarith)
  have a : 1/16 ≤ Real.sin (z/2) := by
    refine le_trans ?_ l
    field_simp
    linarith [Real.pi_lt_four]
  have c : Real.cos (z/2) ≤ 1-1/512 := by
    nlinarith [Real.sin_sq_add_cos_sq (z/2)]
  have t := Real.sin_le (x:=z/2) (by positivity)
  have b : 0 ≤ Real.cos (z/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [show Real.sin z = 2*Real.sin (z/2)*Real.cos (z/2) by
    rw [←Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  nlinarith [mul_le_mul t c b (by positivity)]

include G in
theorem inverse_bounds {u : ℝ} {i : Fin (n+1)} (pu : 0 ≤ u) (uu : u ≤ 1)
    (e : |g h b u-g h b (sn i)| ≤ 2/rate n D)
    (f : g h b u ≤ jt i)
    (l : g h b (sn i) - g h b u ≤ 8*sn i/rate n D) :
    u ≤ jt i ∧ (1-8/((K:ℝ)*((n+1:ℕ):ℝ)))*sn i ≤ u ∧
      |u-sn i| ≤ 2*t (n+1)/K := by
  have pk : (16384:ℝ) ≤ K := by exact_mod_cast G.big
  have pd : (16:ℝ)*K ≤ D := G.wide
  have kp : 0 < (K:ℝ) := by linarith
  have dp : 0 < (D:ℝ) := by linarith
  have v := rp G
  have pt := tp (show 0 < n+1 by omega)
  have r : |u-sn i| ≤ 4/rate n D := by
    rw [abs_le] at e ⊢
    have cv : 4/rate n D = 2*(2/rate n D) := by ring
    rcases le_total u (sn i) with h|h
    · have m := (gdiff p pu h (sb i).2.le).1
      constructor <;> linarith [div_nonneg (show (0:ℝ) ≤ 4 by norm_num)
        (show 0 ≤ rate n D by linarith)]
    · have m := (gdiff p (sb i).1 h uu).1
      constructor <;> linarith [div_nonneg (show (0:ℝ) ≤ 4 by norm_num)
        (show 0 ≤ rate n D by linarith)]
  have lr := rate_bound G
  have N : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  have up : 4/rate n D ≤ 1/10000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨?_,?_,r.trans ?_⟩
  · by_cases small : u < 1/2
    · rwa [g,zero_q _ _ _ p.pos (by nlinarith),sub_zero,Real.sqrt_one,mul_one] at f
    have w := (abs_le.mp (r.trans up)).2
    obtain ⟨pi,ui,_⟩ := angle i.isLt
    change u-sn i ≤ _ at w
    have a : sn i ≤ jt i := Real.sin_le pi
    exact (show u ≤ sn i+1/10000 by linarith).trans (sine_room pi ui.le
      (show 1/4 ≤ jt i by linarith))
  · have a : 0 ≤ 8/((K:ℝ)*((n+1:ℕ):ℝ)) := by positivity
    rcases le_total (sn i) u with m|m
    · exact (mul_le_of_le_one_left (sb i).1 (by linarith)).trans m
    have w := (gdiff p pu m (sb i).2.le).1
    have c : 16/rate n D ≤ 8/((K:ℝ)*((n+1:ℕ):ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)];linarith
    linarith only [w,l,mul_le_mul_of_nonneg_right c (sb i).1,
      show 16/rate n D*sn i = 2*(8*sn i/rate n D) by ring]
  · unfold rate; field_simp
    linarith

end
end CradlePole


namespace CradlePole
open CradleCuts Finset CradleWave
noncomputable section
variable {n K D : ℕ} {h b : ℝ} (G : Grid n K D h) (p : Param h b)

structure Sample (G : Grid n K D h) (b : ℝ) where
  f : Vec n
  u : Vec n
  S : ℝ
  lo : rate n D ≤ S
  hi : S ≤ rate n D + 8
  init : f 0 = 0
  gaps : ∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r
  mono : StrictMono u
  unit : ∀ i, 0 ≤ u i ∧ u i < 1
  bounds : ∀ i, u i ≤ jt i ∧ (1-8/((K:ℝ)*((n+1:ℕ):ℝ)))*sn i ≤ u i
  near : ∀ i, |u i-sn i| ≤ 4/rate n D
  bulk : ∀ i, i ≤ G.a → f i = S * g h b (u i)
  tail : ∀ i, G.a ≤ i → u i = sn i ∧ f i = S*g h b (sn G.a) + gap G.a i

theorem f_bounds (f : Vec n) (f0 : f 0 = 0)
    (gaps : ∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) :
    StrictMono f ∧ ∀ i, 0 ≤ f i ∧ f i ≤ D*(i.val:ℝ) := by
  have mf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨r,o,_,e⟩ := gaps i
    exact sub_pos.mp (e.symm ▸ (Nat.cast_pos.mpr o.pos))
  refine ⟨mf,fun i => ⟨f0 ▸ mf.monotone (Fin.zero_le i),?_⟩⟩
  induction i using Fin.induction with
  | zero => simp [f0]
  | succ i ih =>
    obtain ⟨r,_,u,e⟩ := gaps i
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith [show (r:ℝ) ≤ D by exact_mod_cast u]

include p in
theorem sample : Nonempty (Sample G b) := by
  obtain ⟨f,f0,gaps,bulk,tail⟩ := rounded G p
  obtain ⟨mf,bd⟩ := f_bounds f f0 gaps
  let S := f G.a / g h b (sn G.a)
  have w := bulk G.a le_rfl
  unfold goal at w
  have a : 1/4 ≤ g h b (sn G.a) := by
    linarith [(gb p (sb G.a).1 (sb G.a).2.le).1,G.last]
  have pa : 0 < g h b (sn G.a) := by linarith
  have id : S*g h b (sn G.a) = f G.a := div_mul_cancel₀ _ pa.ne'
  have lo : rate n D ≤ S := (le_div_iff₀ pa).mpr w.1
  have hi : S ≤ rate n D+8 := (div_le_iff₀ pa).mpr (by linarith [w.2])
  have pt : 0 < rate n D := by linarith [rp G]
  have ps : 0 < S := by linarith
  have e (i : Fin (n+1)) :
      ∃ u, 0 ≤ u ∧ u < 1 ∧ (i ≤ G.a → u ≤ sn G.a ∧ f i = S*g h b u) ∧
        (G.a ≤ i → u = sn i) := by
    rcases lt_or_ge i G.a with q|q
    · obtain ⟨u,⟨pu,uu⟩,hu⟩ := inv_g p (sb G.a).1 (sb G.a).2.le
        (div_nonneg (bd i).1 ps.le) ((div_le_iff₀ ps).mpr
          (by rw [mul_comm,id]; exact (mf q).le))
      exact ⟨u,pu,uu.trans_lt (sb G.a).2,fun _ =>
        ⟨uu,by rw [hu,mul_div_cancel₀ _ ps.ne']⟩,fun z => False.elim (q.not_ge z)⟩
    exact ⟨sn i,(sb i).1,(sb i).2,fun z =>
      ⟨(sm n).monotone z,by rw [le_antisymm z q,id]⟩,fun _ => rfl⟩
  choose u pu uu ub ut using e
  have mu : StrictMono u := by
    intro i j ij
    by_cases r : j ≤ G.a
    · by_contra! z
      have v := (gdiff p (pu j) z (uu i).le).1
      have q := mf ij
      rw [(ub i (ij.le.trans r)).2,(ub j r).2] at q
      linarith [lt_of_mul_lt_mul_left q ps.le]
    rw [ut j (not_le.mp r).le]
    rcases le_total i G.a with l|l
    · exact (ub i l).1.trans_lt (sm n (not_le.mp r))
    · rw [ut i l]; exact sm n ij
  have a1 (i) : |g h b (u i)-g h b (sn i)| ≤ 2/rate n D ∧
      g h b (u i) ≤ jt i ∧ g h b (sn i)-g h b (u i) ≤ 8*sn i/rate n D := by
    have pi := (sb i).1
    have gi := gb p pi (sb i).2.le
    have pg : 0 ≤ g h b (sn i) := by linarith [gi.1]
    have gp : g h b (sn i) ≤ jt i := gi.2.trans (Real.sin_le (angle i.isLt).1)
    rcases le_total i G.a with q|q
    · obtain ⟨l,r⟩ := bulk i q
      unfold goal at l r
      have v : f i = S*g h b (u i) := (ub i q).2
      have l1 : (S-rate n D)*g h b (sn i) ≤ 2 := by
        have va := (gdiff p pi ((sm n).monotone q) (sb G.a).2.le).1
        have vb := (sm n).monotone q
        refine (mul_le_mul_of_nonneg_left (show g h b (sn i) ≤ g h b (sn G.a) by linarith)
          (sub_nonneg.mpr lo)).trans ?_
        linarith [w.2]
      have t : g h b (u i) ≤ jt i := by
        have z : rate n D * jt i = D * (i.val:ℝ) := by
          unfold rate jt
          have := tp (show 0 < n+1 by omega)
          field_simp
        apply le_of_mul_le_mul_left _ ps
        rw [←v]
        exact (bd i).2.trans (z ▸ mul_le_mul_of_nonneg_right lo (show 0 ≤ jt i from (angle i.isLt).1))
      refine ⟨?_,t,?_⟩
      · refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) pt lo)
        rw [abs_le,←neg_div,div_le_iff₀ ps,le_div_iff₀ ps]
        constructor <;> linarith [mul_le_mul_of_nonneg_right lo pg]
      · apply le_trans _ (div_le_div_of_nonneg_left (show 0 ≤ 8*sn i by positivity) pt lo)
        rw [le_div_iff₀ ps]
        linarith only [l,v,mul_le_mul_of_nonneg_right hi pg,gi.2]
    rw [ut i q,sub_self,abs_zero]
    exact ⟨by positivity,gp,by positivity⟩
  refine ⟨f,u,S,lo,hi,f0,gaps,mu,fun i => ⟨pu i,uu i⟩,?_,?_,
    fun i q => (ub i q).2,fun i q => ⟨ut i q,by rw [id,tail i q]⟩⟩
  · intro i
    obtain ⟨a,b,c⟩ := a1 i
    have z := inverse_bounds G p (pu i) (uu i).le a b c
    exact ⟨z.1,z.2.1⟩
  · intro i
    have v := (a1 i).1
    rw [abs_le] at v ⊢
    have z : 0 ≤ 4/rate n D := by positivity
    have cv : 4/rate n D = 2*(2/rate n D) := by ring
    rcases le_total (u i) (sn i) with t|t
    · have z' := (gdiff p (pu i) t (sb i).2.le).1
      constructor <;> linarith [v.1]
    · have z' := (gdiff p (sb i).1 t (uu i).le).1
      constructor <;> linarith [v.2]

end
end CradlePole

theorem cradle_pole_frequency_rounding{n K D : ℕ} {h b : ℝ}
    (G : CradlePole.Grid n K D h) (p : CradlePole.Param h b) :
    Nonempty (CradlePole.Sample G b) := by
  exact CradlePole.sample G p
