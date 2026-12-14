import AFTD.Prelude
import AFTD.Kb.Tcs.QarySymmetricCriticalDivergenceBound
import AFTD.Kb.Tcs.JeffreysRenyiSdpi
import AFTD.Kb.Tcs.JeffreysBinaryEvenRadialBound
import AFTD.Kb.Tcs.JeffreysErasedBinaryPowerContraction
import AFTD.Kb.Tcs.JeffreysRenyiDiv
import AFTD.Kb.Tcs.QarySymmetricChannelApply
import AFTD.Kb.Tcs.JeffreysRenyiAdmissible
import AFTD.Kb.Tcs.V

/-!
# qary_symmetric_sdpi_lower_of_bounded

Topic: information   Node: d556a19a2b4d

Provenance: helper lemma. AFTD proof for OP-3413, arXiv:2612.13851, Conjecture 1 and Theorems 1–3. Supporting argument for the lower bound in Theorem 3(a) and the necessary condition in Theorem 3(b), using the antipodal inputs of Appendix C.

For q≥3, positive unequal v,u with v+(q−1)u=1 and p>0 different from one, assume the set of admissible divergence ratios PowerLift.quotients q v u p is bounded above. Then (v−u)²/(v+u) is at most jeffreys_renyi_sdpi q v u p.
-/

namespace ErasedBinary
noncomputable section
open Filter Real Topology
set_option maxHeartbeats 1800000

lemma near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
  Filter.Eventually.and self_mem_nhdsWithin ((gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds)

lemma higher {f g : ℝ → ℝ} {k : ℝ} (n : ℕ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (d : ∀ᶠ x in 𝓝[>] 0, HasDerivAt f (g x) x)
    (l : Tendsto (fun x => g x / x^n) (𝓝[>] 0) (𝓝 k)) :
    Tendsto (fun x => f x / x^(n+1)) (𝓝[>] 0) (𝓝 (k/((n:ℝ)+1))) := by
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=g) (g':=fun x => ((n:ℝ)+1)*x^n) d
  · filter_upwards with x
    convert (hasDerivAt_id' x).pow (n+1) using 1 <;> first | rfl | simp
  · filter_upwards [near] with x hx
    have := hx.1; positivity
  · exact hf
  · simpa using id0.pow (n+1)
  convert l.div_const ((n:ℝ)+1) using 1
  funext x; simp only [div_eq_mul_inv,mul_inv_rev]; ring

lemma ddX (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    HasDerivAt (DX s) ((s^2-1)*(1+X s x)/(1-x^2)^2) x := by
  have h := ((ddH s xl xu).add (ddH (-s) xl xu)).div_const 2
  convert h using 1 <;> try rfl
  unfold X
  ring

lemma tX (s : ℝ) : Tendsto (X s) (𝓝[>] 0) (𝓝 0) := by
  simpa [show X s 0 = 0 by simp [X,H]] using
    (dX s le_rfl zero_lt_one).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

lemma tDX (s : ℝ) : Tendsto (DX s) (𝓝[>] 0) (𝓝 0) := by
  simpa [show DX s 0 = 0 by simp [DX,DH,H]] using
    (ddX s le_rfl zero_lt_one).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

lemma quad (s : ℝ) :
    Tendsto (fun x => X s x / x^2) (𝓝[>] 0) (𝓝 ((s^2-1)/2)) := by
  have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have v : Tendsto (fun x => (s^2-1)*(1+X s x)/(1-x^2)^2/x^0) (𝓝[>] 0) (𝓝 (s^2-1)) := by
    have h := ((tendsto_const_nhds (x:=s^2-1)).mul
      (tendsto_const_nhds (x:=(1:ℝ)) |>.add (tX s))).div
      (((tendsto_const_nhds (x:=(1:ℝ))).sub (e.pow 2)).pow 2) (by norm_num)
    norm_num at h ⊢
    exact h
  have d : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (DX s) ((s^2-1)*(1+X s x)/(1-x^2)^2) x :=
    near.mono fun x hx => ddX s hx.1.le hx.2
  have d' : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (X s) (DX s x) x :=
    near.mono fun x hx => dX s hx.1.le hx.2
  have u := higher 0 (tDX s) d v
  norm_num at u
  have a := higher 1 (tX s) d' (k:=s^2-1) (by simpa using u)
  norm_num at a; exact a

lemma cubic (s : ℝ) :
    Tendsto (fun x => (DX s x-(s^2-1)*x) / x^3) (𝓝[>] 0)
      (𝓝 ((s^2-1)*((s^2-1)/2+2)/3)) := by
  let K := s^2-1
  have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun x => (K*(1+X s x)/(1-x^2)^2-K)/x^2) (𝓝[>] 0)
      (𝓝 (K*(K/2+2))) := by
    have u := ((tendsto_const_nhds (x:=K)).mul (((quad s).add_const 2).sub (e.pow 2))).div
      (((tendsto_const_nhds (x:=(1:ℝ))).sub (e.pow 2)).pow 2) (by norm_num)
    norm_num at u
    refine u.congr' ?_
    filter_upwards [near] with x hx
    obtain ⟨a,b⟩ := hx
    simp only [Pi.div_apply]
    have t : 0 < 1-x^2 := by nlinarith
    field_simp
    <;> ring
  have v : Tendsto (fun x => DX s x-K*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tDX s).sub (e.const_mul K)
  have d : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun y => DX s y-K*y) (K*(1+X s x)/(1-x^2)^2-K) x := by
    filter_upwards [near] with x hx
    convert (ddX s hx.1.le hx.2).sub ((hasDerivAt_id' x).const_mul K) using 1 <;> first | rfl | ring
  have a := higher 2 v d h
  norm_num at a; exact a

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Filter Real Topology
set_option maxHeartbeats 2200000

def logPower (s h x : ℝ) := log (1+h*X s x)
def fourth (s h : ℝ) := h*(s^2-1)*((s^2-1)+4-3*h*(s^2-1))/24

lemma quartic (s h : ℝ) :
    Tendsto (fun x => (logPower s h x - h*(s^2-1)*x^2/2) / x^4)
      (𝓝[>] 0) (𝓝 (fourth s h)) := by
  let K := s^2-1
  have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have z : Tendsto (fun x => 1+h*X s x) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tX s).const_mul h).const_add 1
  have f : Tendsto (fun x => logPower s h x - h*K*x^2/2) (𝓝[>] 0) (𝓝 0) := by
    simpa [logPower] using (z.log one_ne_zero).sub (((e.pow 2).const_mul (h*K)).div_const 2)
  have d : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun t => logPower s h t - h*K*t^2/2)
      (h*DX s x/(1+h*X s x)-h*K*x) x := by
    filter_upwards [near,z.eventually_ne one_ne_zero] with x hx ne
    have a := (((dX s hx.1.le hx.2).const_mul h).const_add 1).log ne
    convert a.sub ((((hasDerivAt_id' x).pow 2).const_mul (h*K)).div_const 2) using 1 <;> first | rfl | (norm_num; ring)
  have u := (((cubic s).sub ((quad s).const_mul (h*K))).const_mul h).div z one_ne_zero
  have w : Tendsto (fun x => (h*DX s x/(1+h*X s x)-h*K*x)/x^3) (𝓝[>] 0)
      (𝓝 (h*(K*(K/2+2)/3-h*K*(K/2))/1)) := by
    refine u.congr' ?_
    filter_upwards [near,z.eventually_ne one_ne_zero] with x hx nz
    have t := hx.1
    change 1+h*X s x ≠ 0 at nz
    simp only [Pi.div_apply]
    unfold K
    field_simp
    <;> ring
  convert higher 3 f d w using 2
  unfold fourth K
  norm_num
  <;> ring

lemma expansion (s h : ℝ) {r : ℝ} (rp : 0 < r) :
    Tendsto (fun x => (logPower s h (r*x) - h*r^2*(s^2-1)*x^2/2) / x^4)
      (𝓝[>] 0) (𝓝 (r^4*fourth s h)) := by
  have t : Tendsto (fun x => r*x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul r, near.mono (fun x hx => mul_pos rp hx.1)⟩
  refine (((quartic s h).comp t).const_mul (r^4)).congr' ?_
  filter_upwards [near] with x hx
  simp only [Function.comp_apply]
  have := hx.1
  field_simp
  <;> ring

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Filter Real Topology
set_option maxHeartbeats 1700000

lemma leading (s h : ℝ) {r : ℝ} (rp : 0 < r) :
    Tendsto (fun x => logPower s h (r*x) / x^2) (𝓝[>] 0)
      (𝓝 (h*r^2*(s^2-1)/2)) := by
  have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t := (((expansion s h rp).mul (e.pow 2)).add_const (h*r^2*(s^2-1)/2))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at t
  refine t.congr' ?_
  filter_upwards [near] with x hx
  have := hx.1
  field_simp
  <;> ring

lemma necessary {s h r c : ℝ} (hs : 1 < s) (hp : 0 < h) (rp : 0 < r)
    (hbound : ∀ t, 0 < t → t < 1 → logPower s h (r*t) ≤ c*logPower s 1 t) :
    h*r^2 ≤ c ∧ (c = h*r^2 → 3*(1-h)*(s^2-1)*r^2 ≤ 2*(3-s^2)*(1-r^2)) := by
  have k : 0 < s^2-1 := by nlinarith
  constructor
  · have q := le_of_tendsto_of_tendsto (leading s h rp) ((leading s 1 one_pos).const_mul c)
      (by
        filter_upwards [near] with t ht
        rw [one_mul,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hbound t ht.1 ht.2) (sq_nonneg _))
    apply le_of_mul_le_mul_right _ k
    linarith only [q]
  intro eq
  subst c
  have q := le_of_tendsto_of_tendsto (expansion s h rp)
    ((quartic s 1).const_mul (h*r^2)) (by
      filter_upwards [near] with t ht
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hbound t ht.1 ht.2])
  unfold fourth at q
  apply le_of_mul_le_mul_left _ (show 0 < h*r^2*(s^2-1) by positivity)
  linarith only [q]

lemma log_pos {s t : ℝ} (hs : 1 < s) (hp : 0 < t) (hu : t < 1) :
    0 < logPower s 1 t := by
  apply Real.log_pos
  rw [one_mul]
  apply lt_add_of_pos_right
  rw [coshx s hp.le hu,profile,sub_pos,one_lt_div (Real.cosh_pos _)]
  have h : 0 < angle t := by
    unfold angle
    exact div_pos (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))) (by norm_num)
  rw [Real.cosh_lt_cosh,abs_of_pos h,abs_of_pos (mul_pos (by linarith) h)]
  exact lt_mul_of_one_lt_left h hs

end
end ErasedBinary

namespace PowerLift
noncomputable section
open Real Finset ErasedBinary
set_option maxHeartbeats 2200000

variable {q : ℕ}

def atom (i j : Fin q) (a b : ℝ) (k : Fin q) :=
  (if i=k then a else 0) + (if j=k then b else 0)

lemma atomSum (i j : Fin q) (a b : ℝ) : ∑ k, atom i j a b k = a+b := by
  simp [atom,sum_add_distrib]

lemma atomAdm {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (s : a+b=1) (hne : a ≠ b)
    {i j : Fin q} (ij : i ≠ j) : jeffreys_renyi_admissible p (atom i j a b) (atom i j b a) := by
  have n (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (k : Fin q) : 0 ≤ atom i j a b k := by
    unfold atom; split_ifs <;> positivity
  refine ⟨⟨n a b ha hb,(atomSum ..).trans s⟩,⟨n b a hb ha,(atomSum ..).trans ((add_comm ..).trans s)⟩,?_,?_⟩
  · intro e
    exact hne (by simpa [atom,ij.symm] using congrFun e i)
  split
  · exact ⟨i,by simp [atom,ij.symm,ha,hb]⟩
  intro k
  unfold atom
  split_ifs <;> simp [ha,hb,add_pos ha hb,add_pos hb ha]

lemma atomOut (v u : ℝ) (i j : Fin q) (a b : ℝ) :
    qary_symmetric_channel_apply q v u (atom i j a b) = mix (channel v u) i j a b := by
  funext k
  simp only [atom,qary_symmetric_channel_apply,mix,channel,add_mul,sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]

lemma atomIn {p : ℝ} (hp : 0 < p) (i j : Fin q) (ij : i ≠ j) (a b : ℝ) :
    S p (atom i j a b) (atom i j b a) = T p a b + T p b a := by
  have eq (k : Fin q) : T p (atom i j a b k) (atom i j b a k) =
      (if i=k then T p a b else 0) + (if j=k then T p b a else 0) := by
    by_cases h : i=k
    · subst k; simp [atom,ij.symm]
    by_cases t : j=k
    · subst k; simp [atom,ij]
    simp [atom,h,t,T,zero_rpow (show p ≠ 0 by linarith)]
  simp only [S,eq,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true]

lemma symPair {t p : ℝ} (tl : 0 ≤ t) (tu : t < 1) :
    pair p t (-t) = 1+X (2*p-1) t := by
  have a := factor p (u:=1) (v:=t) one_pos (by linarith) tu
  have b := factor p (u:=1) (v:=-t) one_pos (by linarith) (by linarith)
  rw [div_one] at a b
  rw [swapH,sub_neg_eq_add,← sub_eq_add_neg] at b
  rw [pair,sub_neg_eq_add,← sub_eq_add_neg,a,b,X]
  ring

lemma symSwap (t p : ℝ) : pair p (-t) t = pair p t (-t) := by
  unfold pair
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

lemma atomInput {p t a b : ℝ} (hp : 0 < p) (tl : 0 < t) (tu : t < 1)
    (ab : a+b=1) (diff : a-b=t) {i j : Fin q} (ij : i ≠ j) :
    jeffreys_renyi_div p (atom i j a b) (atom i j b a) = 2/(p-1)*logPower (2*p-1) 1 t := by
  have z := symPair (p:=p) tl.le tu
  rw [pair,sub_neg_eq_add,← sub_eq_add_neg,show (1+t)/2=a by linarith,
    show (1-t)/2=b by linarith] at z
  change 1/(p-1)*log (S p (atom i j a b) (atom i j b a))+
    1/(p-1)*log (S p (atom i j b a) (atom i j a b))=_
  rw [atomIn hp i j ij,atomIn hp i j ij,add_comm (T p b a),logPower,one_mul,← z]
  unfold T; ring

end
end PowerLift

namespace PowerLift
noncomputable section
open Real Finset ErasedBinary
set_option maxHeartbeats 2200000
variable {q : ℕ}

lemma atomChannel {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p t a b : ℝ} (tl : 0 < t) (tu : t < 1)
    (ab : a+b=1) (diff : a-b=t) {i j : Fin q} (ij : i ≠ j) :
    jeffreys_renyi_div p (qary_symmetric_channel_apply q v u (atom i j a b))
      (qary_symmetric_channel_apply q v u (atom i j b a)) =
      2/(p-1)*logPower (2*p-1) (v+u) (|v-u|/(v+u)*t) := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have ba := (add_comm b a).trans ab
  have f := asBias p 0 hv hu hs i j ij ha hb hb ha ab ba
  have g := asBias p 0 hv hu hs i j ij hb ha ha hb ba ab
  simp only [risk,zero_mul,sub_zero,diff,show b-a= -t by linarith,mul_neg,symSwap] at f g
  rw [atomOut,atomOut]
  let U := mix (channel v u) i j a b
  let V := mix (channel v u) i j b a
  change 1/(p-1)*log (S p U V)+1/(p-1)*log (S p V U)=_
  unfold U V
  have z : pair p ((v-u)/(v+u)*t) (-((v-u)/(v+u)*t)) =
      1+X (2*p-1) (|v-u|/(v+u)*t) := by
    have l : 0 ≤ |v-u|/(v+u) := by positivity
    have u1 : |v-u|/(v+u) < 1 := (div_lt_one (add_pos hv hu)).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)
    have r := symPair (p:=p) (mul_nonneg l tl.le) ((mul_lt_of_lt_one_left tl u1).trans tu)
    rcases le_total 0 (v-u) with h|h
    · rw [abs_of_nonneg h] at r ⊢
      exact r
    rw [abs_of_nonpos h,neg_div,neg_mul,neg_neg,symSwap] at r
    rw [abs_of_nonpos h,neg_div,neg_mul]
    exact r
  rw [f,g,z,logPower,show ∀ x : ℝ, 1-(v+u)+(v+u)*(1+x)=1+(v+u)*x by intro x; ring]
  ring

def quotients (q : ℕ) (v u p : ℝ) :=
  { r : ℝ | ∃ (P₀ P₁ : Fin q → ℝ), jeffreys_renyi_admissible p P₀ P₁ ∧
    r = jeffreys_renyi_div p (qary_symmetric_channel_apply q v u P₀)
                           (qary_symmetric_channel_apply q v u P₁) /
        jeffreys_renyi_div p P₀ P₁ }

lemma antipodal_mem (hq : 3 ≤ q) {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p t : ℝ} (hp : 0 < p) (ne : p ≠ 1) (tl : 0 < t) (tu : t < 1) :
    logPower (2*p-1) (v+u) (|v-u|/(v+u)*t) / logPower (2*p-1) 1 t ∈ quotients q v u p := by
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have ij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let a := (1+t)/2
  let b := (1-t)/2
  have pa : 0 < a := by unfold a; linarith
  have pb : 0 < b := by unfold b; linarith
  have ab : a+b=1 := by unfold a b; ring
  have diff : a-b=t := by unfold a b; ring
  refine ⟨_,_,atomAdm hp pa pb ab (by linarith) ij,?_⟩
  rw [atomChannel hv hu hs tl tu ab diff ij,atomInput hp tl tu ab diff ij]
  exact (mul_div_mul_left _ _ (by exact div_ne_zero (by norm_num) (sub_ne_zero.mpr ne))).symm

lemma fromBound (hq : 3 ≤ q) {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hs : v+((q:ℝ)-1)*u=1) {p c : ℝ} (hp : 1 < p)
    (upper : ∀ x ∈ quotients q v u p, x ≤ c) :
    (v+u)*(|v-u|/(v+u))^2 ≤ c ∧
    (c = (v+u)*(|v-u|/(v+u))^2 →
      3*(1-(v+u))*((2*p-1)^2-1)*(|v-u|/(v+u))^2 ≤
      2*(3-(2*p-1)^2)*(1-(|v-u|/(v+u))^2)) := by
  have l : 1 < 2*p-1 := by linarith
  have r := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (add_pos hv hu)
  apply necessary l (add_pos hv hu) r
  intro t tl tu
  exact (div_le_iff₀ (log_pos l tl tu)).mp (upper _ (antipodal_mem hq hv hu hs (zero_lt_one.trans hp) (ne_of_gt hp) tl tu))

end
end PowerLift

open Filter Topology

theorem qary_symmetric_sdpi_lower_of_bounded
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (p : ℝ) (hp : 0 < p) (ne : p ≠ 1)
    (bd : BddAbove (PowerLift.quotients q v u p)) :
    (v-u)^2/(v+u) ≤ jeffreys_renyi_sdpi q v u p := by
  have rp := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (add_pos hv hu)
  let s := 2*p-1
  have k : s^2-1 ≠ 0 := by
    unfold s; rcases lt_or_gt_of_ne ne with a|a <;> nlinarith
  have d : (1:ℝ)*1^2*(s^2-1)/2 ≠ 0 := by simp [k]
  have t := (ErasedBinary.leading s (v+u) rp).div (ErasedBinary.leading s 1 one_pos) d
  have h := add_pos hv hu
  rw [show (v+u)*(|v-u|/(v+u))^2*(s^2-1)/2/(1*1^2*(s^2-1)/2) =
    (v-u)^2/(v+u) by rw [div_pow,sq_abs]; field_simp] at t
  apply le_of_tendsto t
  filter_upwards [ErasedBinary.near] with x hx
  rw [Pi.div_apply,one_mul,div_div_div_cancel_right₀ (by have := hx.1; positivity)]
  exact le_csSup bd (PowerLift.antipodal_mem hq hv hu hsum hp ne hx.1 hx.2)
