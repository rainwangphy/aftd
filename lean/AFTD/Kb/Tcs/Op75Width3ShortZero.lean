import AFTD.Prelude
import AFTD.Kb.Tcs.ReluNetworkHasUnitIntervalZero
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.EvalHiddenLayer
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.Relu
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ReluEncodeVec3

/-!
# op75_width3_short_zero

Topic: np_completeness   Node: 3cc2d196c87e

Provenance: helper lemma. OP-75, arXiv:2610.06092, Remark 5.15. Helper for the width-three verification problem on the full unit interval.

A width-three network has a zero in the unit interval if and only if it vanishes at a fraction a/b of natural numbers with positive denominator and a at most b, whose two concatenated self-delimiting encodings have total length at most twice the length of the network encoding.
-/

namespace Op75Short

-- A one-sided approximation may turn a strict sign into a tie.
def Fits (n : ℕ) (x y : ℝ) : Prop :=
  ∀ a b : ℤ, |a| ≤ 2 ^ n → 0 ≤ (a : ℝ) * x + b → 0 ≤ (a : ℝ) * y + b

lemma Fits.shrink {n m : ℕ} {x y : ℝ} (h : Fits n x y) (hm : m ≤ n) : Fits m x y :=
  fun a b ha => h a b (ha.trans (pow_le_pow_right₀ (by norm_num) hm))

lemma mesh (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℕ, 0 < b ∧ a ≤ b ∧ b ≤ 2 ^ n ∧ Fits n x ((a : ℝ) / (b : ℝ)) := by
  classical
  let S := ((Finset.Icc (0 : ℤ) (2^n)) ×ˢ (Finset.Icc (1 : ℤ) (2^n))).filter
    (fun z => (z.1 : ℝ) / z.2 ≤ x)
  have hm (a b : ℤ) : (a,b) ∈ S ↔
      ((0 ≤ a ∧ a ≤ 2^n) ∧ (1 ≤ b ∧ b ≤ 2^n)) ∧ (a : ℝ) / b ≤ x := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hp : (1 : ℤ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hs : S.Nonempty :=
    ⟨(0,1), (hm 0 1).2 ⟨⟨⟨le_rfl, by omega⟩, le_rfl, hp⟩, by simpa using hx.1⟩⟩
  obtain ⟨⟨a,b⟩, hab, htop⟩ := S.exists_max_image (fun z => (z.1 : ℝ) / z.2) hs
  obtain ⟨⟨⟨ha,_⟩,hb,hbn⟩,hle⟩ := (hm a b).1 hab
  have hb' : 0 < b := by omega
  have hbr : (0:ℝ) < b := by exact_mod_cast hb'
  have hab' : a ≤ b := by
    have : (a:ℝ) ≤ b := by simpa using (div_le_iff₀ hbr).mp (hle.trans hx.2)
    exact_mod_cast this
  have hbn' : b ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hbn
  refine ⟨a.toNat, b.toNat, by omega, by omega, by omega, ?_⟩
  have hcast (t : ℤ) (ht : 0 ≤ t) : (t.toNat : ℝ) = (t : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
  rw [hcast a ha, hcast b hb'.le]
  intro c d hc h
  rcases le_or_gt c 0 with hc0|hc0
  · have hc' : (c:ℝ) ≤ 0 := by exact_mod_cast hc0
    exact h.trans (add_le_add (mul_le_mul_of_nonpos_left hle hc') le_rfl)
  have hc' : (0:ℝ) < c := by exact_mod_cast hc0
  rcases le_or_gt 0 d with hd|hd
  · exact add_nonneg (mul_nonneg hc'.le (div_nonneg (by exact_mod_cast ha) hbr.le))
      (by exact_mod_cast hd)
  have hdiv : ((-d : ℤ) : ℝ) / c ≤ x := by
    rw [div_le_iff₀ hc', Int.cast_neg]
    linarith
  have hdc : -d ≤ c := by
    have : ((-d : ℤ) : ℝ) ≤ c := by simpa using (div_le_iff₀ hc').mp (hdiv.trans hx.2)
    exact_mod_cast this
  have hcn := (le_abs_self c).trans hc
  have hmem := (hm (-d) c).2 ⟨⟨⟨by omega, hdc.trans hcn⟩, by omega, hcn⟩, hdiv⟩
  have hmax : ((-d : ℤ) : ℝ) / c ≤ (a : ℝ) / b := htop (-d,c) hmem
  rw [div_le_iff₀ hc', Int.cast_neg] at hmax
  linarith

-- Each coefficient is charged for its numerator and denominator digits.
def bits (q : ℚ) : ℕ := (Nat.digits 2 q.num.natAbs).length + (Nat.digits 2 q.den).length
def cost (qs : List ℚ) : ℕ := (qs.map bits).sum

def Scaled (n : ℕ) (d : ℤ) (q : ℚ) : Prop :=
  ∃ a : ℤ, |a| ≤ 2^n ∧ (d : ℝ) * (q : ℝ) = (a : ℝ)

lemma Scaled.extend {n m : ℕ} {d e : ℤ} {q : ℚ}
    (hq : Scaled n d q) (he : |e| ≤ 2^m) : Scaled (n+m) (d*e) q := by
  obtain ⟨a,ha,hqa⟩ := hq
  refine ⟨a*e, ?_, ?_⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha he (abs_nonneg _) (by positivity)
  · push_cast
    rw [mul_right_comm, hqa]

lemma singleton (q : ℚ) :
    |(q.den : ℤ)| ≤ 2 ^ bits q ∧ Scaled (bits q) (q.den : ℤ) q := by
  have bound (k : ℕ) (hk : (Nat.digits 2 k).length ≤ bits q) : (k : ℤ) ≤ 2 ^ bits q := by
    have : k < 2 ^ bits q := (Nat.digits_length_le_iff (by decide : 1 < 2) k).mp hk
    exact_mod_cast this.le
  have hden : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact bound _ (by unfold bits; omega)
  refine ⟨q.num, ?_, ?_⟩
  · rw [← Int.natCast_natAbs]
    exact bound _ (by unfold bits; omega)
  · rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hden.ne']

lemma scale (qs : List ℚ) :
    ∃ d : ℤ, 0 < d ∧ |d| ≤ 2 ^ cost qs ∧ ∀ q ∈ qs, Scaled (cost qs) d q := by
  induction qs with
  | nil => exact ⟨1, by decide, by simp [cost], by simp⟩
  | cons q qs ih =>
    obtain ⟨d,hd,hbound,hqs⟩ := ih
    obtain ⟨hq,hscale⟩ := singleton q
    have hden : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
    rw [show cost (q :: qs) = bits q + cost qs by simp [cost]]
    refine ⟨(q.den:ℤ)*d, mul_pos hden hd, ?_, ?_⟩
    · rw [abs_mul, pow_add]
      exact mul_le_mul hq hbound (abs_nonneg _) (by positivity)
    · intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r
        exact hscale.extend hbound
      · rw [Nat.add_comm, mul_comm]
        exact (hqs r h).extend hq

-- The intercept need only be integral. The common denominator is shared across a layer.
def Line (x y : ℝ) (n : ℕ) (d : ℤ) (u v : ℝ) : Prop :=
  ∃ a b : ℤ, |a| ≤ 2^n ∧ (d : ℝ) * u = (a : ℝ) * x + b ∧
    (d : ℝ) * v = (a : ℝ) * y + b

variable {x y u v u' v' : ℝ} {n m : ℕ} {d e : ℤ} {q : ℚ}

lemma Line.add (h : Line x y n d u v) (h' : Line x y n d u' v') :
    Line x y (n+1) d (u+u') (v+v') := by
  obtain ⟨a,b,ha,hx,hy⟩ := h
  obtain ⟨a',b',ha',hx',hy'⟩ := h'
  refine ⟨a+a', b+b', ?_, ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (abs_add_le _ _).trans (add_le_add ha ha')
  · rw [mul_add, hx, hx']
    push_cast
    ring
  · rw [mul_add, hy, hy']
    push_cast
    ring

lemma Line.weight (h : Line x y n d u v) (hq : Scaled m e q) :
    Line x y (n+m) (d*e) ((q:ℝ)*u) ((q:ℝ)*v) := by
  obtain ⟨a,b,ha,hx,hy⟩ := h
  obtain ⟨c,hc,hq'⟩ := hq
  refine ⟨a*c, b*c, ?_, ?_, ?_⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha hc (abs_nonneg _) (by positivity)
  · push_cast
    rw [show (d:ℝ)*e*((q:ℝ)*u) = ((d:ℝ)*u)*((e:ℝ)*q) by ring, hx, hq']
    ring
  · push_cast
    rw [show (d:ℝ)*e*((q:ℝ)*v) = ((d:ℝ)*v)*((e:ℝ)*q) by ring, hy, hq']
    ring

lemma Scaled.bias (hq : Scaled m e q) : Line x y (n+m) (d*e) (q:ℝ) (q:ℝ) := by
  obtain ⟨c,_,he⟩ := hq
  refine ⟨0, d*c, by rw [abs_zero]; positivity, ?_, ?_⟩ <;> simp [mul_assoc, he]

lemma Line.nonneg (h : Line x y n d u v) (hf : Fits n x y) (hd : 0 < d)
    (hu : 0 ≤ u) : 0 ≤ v := by
  obtain ⟨a,b,ha,hx,hy⟩ := h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (mul_nonneg_iff_of_pos_left hd').mp
  rw [hy]
  exact hf a b ha (hx ▸ mul_nonneg hd'.le hu)

lemma Line.nonpos (h : Line x y n d u v) (hf : Fits n x y) (hd : 0 < d)
    (hu : u ≤ 0) : v ≤ 0 := by
  obtain ⟨a,b,ha,hx,hy⟩ := h
  have h' : Line x y n d (-u) (-v) :=
    ⟨-a,-b,by rwa [abs_neg],by rw [mul_neg,hx]; push_cast; ring,
      by rw [mul_neg,hy]; push_cast; ring⟩
  exact neg_nonneg.mp (h'.nonneg hf hd (neg_nonneg.mpr hu))

lemma Line.activate (h : Line x y n d u v) (hf : Fits n x y) (hd : 0 < d) :
    Line x y n d (relu u) (relu v) := by
  unfold relu
  rcases le_total 0 u with hu|hu
  · rwa [max_eq_left hu, max_eq_left (h.nonneg hf hd hu)]
  · rw [max_eq_right hu, max_eq_right (h.nonpos hf hd hu)]
    exact ⟨0,0,by rw [abs_zero]; positivity,by simp,by simp⟩

lemma row {U V : Fin 3 → ℝ} (h : ∀ i, Line x y n d (U i) (V i))
    {w : Fin 3 → ℚ} {b : ℚ} (hw : ∀ i, Scaled m e (w i)) (hb : Scaled m e b) :
    Line x y (n+m+2) (d*e)
      ((∑ i, (w i:ℝ) * U i) + (b:ℝ)) ((∑ i, (w i:ℝ) * V i) + (b:ℝ)) := by
  have z := ((h 0).weight (hw 0)).add ((h 1).weight (hw 1))
  have r := z.add (((h 2).weight (hw 2)).add hb.bias)
  simpa only [Fin.sum_univ_three, add_assoc] using r

def vec (w : Fin 3 → ℚ) : List ℚ := [w 0, w 1, w 2]
lemma mem_vec (w : Fin 3 → ℚ) (i : Fin 3) : w i ∈ vec w := by
  fin_cases i <;> simp [vec]

def layer (l : ReLUHiddenLayer 3) : List ℚ :=
  vec (l.weight 0) ++ vec (l.weight 1) ++ vec (l.weight 2) ++ vec l.bias

lemma mem_weight (l : ReLUHiddenLayer 3) (i j : Fin 3) : l.weight i j ∈ layer l := by
  fin_cases i <;> simp [layer, mem_vec]

def steps (ls : List (ReLUHiddenLayer 3)) : ℕ :=
  (ls.map fun l => cost (layer l) + 2).sum

lemma propagate (ls : List (ReLUHiddenLayer 3)) {U V : Fin 3 → ℝ}
    (hd : 0 < d) (h : ∀ i, Line x y n d (U i) (V i)) (hf : Fits (n + steps ls) x y) :
    ∃ D : ℤ, 0 < D ∧ ∀ i, Line x y (n + steps ls) D
      (ls.foldl (fun v l => evalHiddenLayer l v) U i)
      (ls.foldl (fun v l => evalHiddenLayer l v) V i) := by
  induction ls generalizing U V d n with
  | nil => exact ⟨d,hd,by simpa [steps] using h⟩
  | cons l ls ih =>
    have heq : n + steps (l :: ls) = n + cost (layer l) + 2 + steps ls := by
      simp only [steps, List.map_cons, List.sum_cons]
      omega
    rw [heq] at hf ⊢
    obtain ⟨e,he,_,hs⟩ := scale (layer l)
    simp only [List.foldl_cons]
    apply ih (mul_pos hd he) _ hf
    intro i
    have hw (j : Fin 3) := hs _ (mem_weight l i j)
    have hb := hs _ (show l.bias i ∈ layer l from List.mem_append_right _ (mem_vec _ i))
    exact (row h hw hb).activate (hf.shrink (Nat.le_add_right _ _)) (mul_pos hd he)

def input (net : ReLUNetwork 3) := vec net.in_weight ++ vec net.in_bias
def output (net : ReLUNetwork 3) := vec net.out_weight ++ [net.out_bias]

def budget (net : ReLUNetwork 3) :=
  cost (input net) + steps net.layers + cost (output net) + 2

lemma transfer (net : ReLUNetwork 3) (hf : Fits (budget net) x y)
    (hx : evalNetwork net x = 0) : evalNetwork net y = 0 := by
  obtain ⟨d,hd,_,hs⟩ := scale (input net)
  let U (z : ℝ) (i : Fin 3) := (net.in_weight i:ℝ)*z + (net.in_bias i:ℝ)
  have hi (i : Fin 3) : Line x y (cost (input net)) d (U x i) (U y i) := by
    obtain ⟨a,ha,hwa⟩ := hs _ (List.mem_append_left _ (mem_vec net.in_weight i))
    obtain ⟨b,_,hwb⟩ := hs _ (List.mem_append_right _ (mem_vec net.in_bias i))
    refine ⟨a,b,ha,?_,?_⟩ <;> unfold U <;> rw [mul_add, ← mul_assoc, hwa, hwb]
  obtain ⟨D,hD,hL⟩ := propagate net.layers hd hi (hf.shrink (by unfold budget; omega))
  obtain ⟨e,he,_,hs'⟩ := scale (output net)
  have hw (i : Fin 3) := hs' _ (List.mem_append_left _ (mem_vec net.out_weight i))
  have hb := hs' net.out_bias (by simp [output])
  have result : Line x y (budget net) (D*e) (evalNetwork net x) (evalNetwork net y) :=
    row hL hw hb
  exact le_antisymm (result.nonpos hf (mul_pos hD he) hx.le)
    (result.nonneg hf (mul_pos hD he) hx.ge)

lemma nat_len (n : ℕ) : (relu_encode_nat n).length = 2 * (Nat.digits 2 n).length + 1 := by
  unfold relu_encode_nat
  generalize Nat.digits 2 n = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

lemma rat_len (q : ℚ) : (relu_encode_rat q).length = 2 * bits q + 3 := by
  simp only [relu_encode_rat, relu_encode_int, List.length_append, List.length_cons, nat_len, bits]
  omega

lemma vec_len (w : Fin 3 → ℚ) : (relu_encode_vec3 w).length = 2 * cost (vec w) + 9 := by
  simp [relu_encode_vec3, rat_len, vec, cost]
  omega

lemma cost_append (u v : List ℚ) : cost (u ++ v) = cost u + cost v := by
  simp [cost]

lemma layer_len (l : ReLUHiddenLayer 3) :
    (relu_encode_hidden_layer3 l).length = 2 * cost (layer l) + 36 := by
  simp only [relu_encode_hidden_layer3, List.length_append, vec_len, layer, cost_append]
  omega

lemma layers_len (ls : List (ReLUHiddenLayer 3)) :
    2 * steps ls ≤ (ls.flatMap (fun l => true :: relu_encode_hidden_layer3 l)).length := by
  induction ls with
  | nil => simp [steps]
  | cons l ls ih =>
    simp only [steps, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      List.length_cons, layer_len] at ih ⊢
    omega

lemma budget_le (net : ReLUNetwork 3) :
    2 * budget net + 3 ≤ (relu_network3_encode net).length := by
  have h := layers_len net.layers
  have hb (q : ℚ) : cost [q] = bits q := by simp [cost]
  simp only [budget, input, output, cost_append, hb, relu_network3_encode,
    List.length_append, List.length_cons, List.length_nil, vec_len, rat_len]
  omega

lemma small_len {a : ℕ} (ha : a ≤ 2^n) : (relu_encode_nat a).length ≤ 2*n + 3 := by
  have ha' : a < 2 ^ (n+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  have := (Nat.digits_length_le_iff (by decide : 1 < 2) a).mpr ha'
  rw [nat_len]
  omega

end Op75Short

theorem op75_width3_short_zero (net : ReLUNetwork 3) :
    relu_network_has_unit_interval_zero net ↔
      ∃ a b : ℕ, 0 < b ∧ a ≤ b ∧
        (relu_encode_nat a ++ relu_encode_nat b).length ≤ 2 * (relu_network3_encode net).length ∧
        evalNetwork net ((a : ℝ) / (b : ℝ)) = 0 := by
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨a,b,hb,hab,hle,hf⟩ := Op75Short.mesh (Op75Short.budget net) x hx
    refine ⟨a,b,hb,hab,?_,Op75Short.transfer net hf hz⟩
    rw [List.length_append]
    have := Op75Short.budget_le net
    have h1 := Op75Short.small_len hle
    have h2 := Op75Short.small_len (hab.trans hle)
    omega
  · rintro ⟨a,b,hb,hab,_,hz⟩
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    refine ⟨_,⟨by positivity,?_⟩,hz⟩
    rw [div_le_iff₀ hb', one_mul]
    exact_mod_cast hab
