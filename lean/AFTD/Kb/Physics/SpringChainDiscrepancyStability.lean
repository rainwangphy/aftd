import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainParityStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_discrepancy_stability

Topic: classical_mechanics   Node: b83fd3849d42

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. Quantitative control on changing one parity of the input spectrum for the free-chain inverse problem. Spaced cumulative rounding as in experiment 61593 motivated the interval hypothesis. This is an intermediate step for rounding both parities. The factor still depends on the range of scales.

Let n≥1 and L be natural numbers. Let m,M be mass lists of length n+1 and k,K spring lists of length n, all invariant under reversal. Let u,v be real frequency lists starting at zero. Assume spectral data V of type CradleCuts.Spectral (fun i => u i ^ 2) m k and W of type CradleCuts.Spectral (fun i => v i ^ 2) M K. For real G≥3200 and all i<j assume G≤uⱼ−uᵢ and G≤vⱼ−vᵢ. Assume also 0<t≤1, uᵢ²≤t·2^L and t≤V.p 0 times mᵢ for every i. Let s be real with s²=1. Suppose uⱼ=vⱼ for all j with (−1)^j=s, and assume CradleScale.smallSums u v, meaning the sum of v−u over any consecutive interval of indices has absolute value at most 2. If the contrast of (m,k) is at most R≥0, that of (M,K) is at most (1+1280/G)^(6(2(L+1)+1)) R.
-/

namespace CradleScale
open Finset Polynomial
open CradleCuts hiding P
noncomputable section
variable {n : ℕ}
def interval (S : Finset (Fin (n+1))) :=
  ∀ i ∈ S, ∀ k ∈ S, ∀ j, i ≤ j → j ≤ k → j ∈ S

theorem layer (S : Finset (Fin (n+1))) (d w : Vec n) (M : ℝ) (pm : 0 ≤ M)
    (ww : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ M)
    (part : ∀ a : ℝ, 0 ≤ a → ∑ i ∈ S.filter (fun i => a < w i), d i ≤ 2) :
    ∑ i ∈ S, d i*w i ≤ 2*M := by
  classical
  suffices h : ∀ l : ℕ, ∀ T : Finset (Fin (n+1)), T.card ≤ l → ∀ (b : Vec n) (B : ℝ),
      0 ≤ B → (∀ i ∈ T, 0 < b i ∧ b i ≤ B) →
      (∀ a : ℝ, 0 ≤ a → ∑ i ∈ T.filter (fun i => a < b i), d i ≤ 2) →
      ∑ i ∈ T, d i*b i ≤ 2*B by
    let T := S.filter (fun i => 0 < w i)
    have l : ∑ i ∈ S, d i*w i = ∑ i ∈ T, d i*w i := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have a := (ww i hi).1
      have z : w i ≤ 0 := le_of_not_gt (fun e => hn (mem_filter.mpr ⟨hi,e⟩))
      rw [le_antisymm z a,mul_zero]
    rw [l]
    refine h T.card T le_rfl w M pm (fun i hi =>
      ⟨(mem_filter.mp hi).2,(ww i (mem_filter.mp hi).1).2⟩) ?_
    intro a pa
    rw [show T.filter (fun i => a < w i) = S.filter (fun i => a < w i) by
      ext i;simp only [T,mem_filter];exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,pa.trans_lt h.2⟩,h.2⟩⟩]
    exact part a pa
  intro l
  induction l with
  | zero =>
    intro T c b B bp _ _
    rw [card_eq_zero.mp (by omega : T.card=0),sum_empty]
    positivity
  | succ l ih =>
    intro T c b B bp bounds sub
    rcases T.eq_empty_or_nonempty with t|t
    · rw [t,sum_empty];positivity
    obtain ⟨i,hi,mi⟩ := exists_min_image T b t
    obtain ⟨pi,ui⟩ := bounds i hi
    let U := T.filter fun j => b i < b j
    have size : U.card ≤ l := by
      have e : U ⊂ T := ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hi)).2⟩
      have := card_lt_card e
      omega
    have p := sub 0 le_rfl
    rw [filter_true_of_mem (fun j hj => (bounds j hj).1)] at p
    have r := ih U size (fun j => b j-b i) (B-b i) (by linarith)
      (fun j hj => ⟨sub_pos.mpr (mem_filter.mp hj).2,
        by linarith [(bounds j (mem_filter.mp hj).1).2]⟩)
      (by
        intro a ha
        rw [show U.filter (fun j => a < b j-b i) = T.filter (fun j => a+b i < b j) by
          ext j;simp only [U,mem_filter];constructor
          · rintro ⟨⟨h,_⟩,e⟩;exact ⟨h,by linarith⟩
          · rintro ⟨h,e⟩;exact ⟨⟨h,by linarith⟩,by linarith⟩]
        exact sub _ (by positivity))
    have eq : ∑ j ∈ U, d j*(b j-b i) = ∑ j ∈ T, d j*(b j-b i) := by
      refine sum_subset (filter_subset _ _) fun j hj hn => ?_
      have v : b j ≤ b i := le_of_not_gt fun e => hn (mem_filter.mpr ⟨hj,e⟩)
      rw [le_antisymm v (mi j hj),sub_self,mul_zero]
    rw [eq] at r
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at r
    linarith only [r,mul_le_mul_of_nonneg_right p pi.le]

def smallSums (u v : Vec n) :=
  ∀ S, interval S → |∑ i ∈ S, (v i-u i)| ≤ 2

theorem small_rev {u v : Vec n} (h : smallSums u v) : smallSums v u := by
  intro S c
  simpa only [sum_sub_distrib,abs_sub_comm] using h S c

theorem part_log {u v : Vec n} (s : smallSums u v) {G : ℝ} (pg : 0 < G)
    (S : Finset (Fin (n+1))) (iv : interval S)
    (a b : Vec n) (ha : ∀ i ∈ S, G ≤ a i) (hb : ∀ i ∈ S, 0 < b i)
    (diff : (∀ i ∈ S, b i-a i = v i-u i) ∨ (∀ i ∈ S, b i-a i = u i-v i))
    (mon : (∀ i ∈ S, ∀ j ∈ S, i ≤ j → a i ≤ a j) ∨
      (∀ i ∈ S, ∀ j ∈ S, i ≤ j → a j ≤ a i)) :
    ∑ i ∈ S, (Real.log (b i)-Real.log (a i)) ≤ 2*(1/G) := by
  let d := fun i => b i-a i
  let w := fun i => 1/a i
  have p (i) (hi : i ∈ S) := pg.trans_le (ha i hi)
  have r (i) (hi : i ∈ S) : Real.log (b i)-Real.log (a i) ≤ d i*w i := by
    rw [←Real.log_div (hb i hi).ne' (p i hi).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (hb i hi) (p i hi))).trans_eq ?_
    unfold d w;field_simp [(p i hi).ne']
    <;> ring
  refine (sum_le_sum r).trans (layer S d w _ (by positivity)
    (fun i hi => ⟨one_div_nonneg.mpr (p i hi).le,one_div_le_one_div_of_le pg (ha i hi)⟩) ?_)
  intro t _
  let T := S.filter fun i => t < w i
  have ti : interval T := by
    intro i hi k hk j l u
    obtain ⟨ai,vi⟩ := mem_filter.mp hi
    obtain ⟨ak,vk⟩ := mem_filter.mp hk
    have aj := iv i ai k ak j l u
    refine mem_filter.mpr ⟨aj,?_⟩
    rcases mon with m|m
    · exact vk.trans_le (one_div_le_one_div_of_le (p j aj) (m j aj k ak u))
    · exact vi.trans_le (one_div_le_one_div_of_le (p j aj) (m i ai j aj l))
  rcases diff with m|m
  · exact le_trans (le_of_eq (sum_congr rfl fun i h => m i (mem_filter.mp h).1))
      (abs_le.mp (s T ti)).2
  · exact le_trans (le_of_eq (sum_congr rfl fun i h => m i (mem_filter.mp h).1))
      (abs_le.mp (small_rev s T ti)).2


def scaleP (x : Vec n) (j : Fin (n+1)) := ∏ i ∈ univ.erase j, |x j-x i|

theorem prod_log {u v : Vec n} (s : smallSums u v) {G : ℝ} (pg : 0 < G)
    (lo : ∀ i, 0 ≤ u i) (lv : ∀ i, 0 ≤ v i)
    (au : ∀ i j, i < j → G ≤ u j-u i) (av : ∀ i j, i < j → G ≤ v j-v i)
    (j) (fix : u j = v j) :
    Real.log (scaleP (fun i => v i^2) j) - Real.log (scaleP (fun i => u i^2) j) ≤ 8/G := by
  have a : StrictMono u := fun i k h => sub_pos.mp (pg.trans_le (au i k h))
  have b : StrictMono v := fun i k h => sub_pos.mp (pg.trans_le (av i k h))
  have half (S : Finset (Fin (n+1))) (c : interval S)
      (side : (∀ i ∈ S, i < j) ∨ (∀ i ∈ S, j < i)) :
      ∑ i ∈ S, (Real.log |v j^2-v i^2|-Real.log |u j^2-u i^2|) ≤ 4/G := by
    let d := fun f : Vec n => fun i => |f i-f j|
    let h := fun f : Vec n => fun i => f i+f j
    have pd (i) (hi : i ∈ S) : G ≤ d u i ∧ G ≤ d v i := by
      rcases side with q|q
      · rw [show d u i = u j-u i from by unfold d;rw [abs_of_neg (sub_neg.mpr (a (q i hi))),neg_sub],
          show d v i = v j-v i from by unfold d;rw [abs_of_neg (sub_neg.mpr (b (q i hi))),neg_sub]]
        exact ⟨au i j (q i hi),av i j (q i hi)⟩
      exact ⟨(au j i (q i hi)).trans (le_abs_self _),(av j i (q i hi)).trans (le_abs_self _)⟩
    have ph (i) (hi : i ∈ S) : G ≤ h u i ∧ G ≤ h v i := by
      have e := pd i hi
      unfold d at e
      unfold h
      exact ⟨e.1.trans (abs_le.mpr ⟨by linarith [lo i],by linarith [lo j]⟩),
        e.2.trans (abs_le.mpr ⟨by linarith [lv i],by linarith [lv j]⟩)⟩
    have p := part_log s pg S c (h u) (h v) (fun i hi => (ph i hi).1)
      (fun i hi => pg.trans_le (ph i hi).2)
      (Or.inl (fun i _ => by unfold h;rw [fix];ring))
      (Or.inl (fun i _ k _ l => add_le_add_left (a.monotone l) _))
    have q : ∑ i ∈ S, (Real.log (d v i)-Real.log (d u i)) ≤ 2*(1/G) := by
      apply part_log s pg S c (d u) (d v) (fun i hi => (pd i hi).1)
        (fun i hi => pg.trans_le (pd i hi).2)
      · rcases side with l|l
        · right; intro i hi; unfold d
          rw [abs_of_neg (sub_neg.mpr (a (l i hi))),abs_of_neg (sub_neg.mpr (b (l i hi))),fix];ring
        left;intro i hi;unfold d
        rw [abs_of_pos (sub_pos.mpr (a (l i hi))),abs_of_pos (sub_pos.mpr (b (l i hi))),fix];ring
      · rcases side with l|l
        · right;intro i hi k hk m;unfold d
          rw [abs_of_neg (sub_neg.mpr (a (l i hi))),abs_of_neg (sub_neg.mpr (a (l k hk)))]
          linarith [a.monotone m]
        left;intro i hi k hk m;unfold d
        rw [abs_of_pos (sub_pos.mpr (a (l i hi))),abs_of_pos (sub_pos.mpr (a (l k hk)))]
        linarith [a.monotone m]
    have eq (f : Vec n) (i) (pd : G ≤ d f i) (ph : G ≤ h f i) :
        Real.log |f j^2-f i^2| = Real.log (h f i)+Real.log (d f i) := by
      rw [abs_sub_comm,sq_sub_sq,abs_mul,abs_of_pos (show 0 < f i+f j from pg.trans_le ph)]
      exact Real.log_mul (pg.trans_le ph).ne' (pg.trans_le pd).ne'
    calc
      _ = ∑ i ∈ S, ((Real.log (h v i)-Real.log (h u i)) +
         (Real.log (d v i)-Real.log (d u i))) := by
        refine sum_congr rfl fun i hi => ?_
        rw [eq v i (pd i hi).2 (ph i hi).2,eq u i (pd i hi).1 (ph i hi).1];ring
      _ ≤ _ := by rw [sum_add_distrib];linarith only [p,q,show 4/G = 4*(1/G) by ring]
  have l := half (Iio j)
    (fun _ _ _ ik _ _ r => mem_Iio.mpr (r.trans_lt (mem_Iio.mp ik)))
    (Or.inl (fun _ => mem_Iio.mp))
  have r := half (Ioi j)
    (fun _ hi _ _ _ h _ => mem_Ioi.mpr ((mem_Ioi.mp hi).trans_le h))
    (Or.inr (fun _ => mem_Ioi.mp))
  have nz (f : Vec n) (m : StrictMono f) (p : ∀ i, 0 ≤ f i) :
      ∀ i ∈ univ.erase j, |f j^2-f i^2| ≠ 0 := by
    have sm : StrictMono (fun i => f i^2) := fun i k l => (sq_lt_sq₀ (p i) (p k)).mpr (m l)
    exact fun i hi => abs_ne_zero.mpr (sub_ne_zero.mpr (sm.injective.ne (Ne.symm (mem_erase.mp hi).1)))
  have split : (univ : Finset (Fin (n+1))).erase j = Iio j ∪ Ioi j := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi];exact ne_iff_lt_or_gt
  rw [scaleP,scaleP,Real.log_prod (nz v b lv),Real.log_prod (nz u a lo),
      ←sum_sub_distrib,split,sum_union (by
        rw [disjoint_left]
        exact fun i hi h => (mem_Iio.mp hi).not_ge (mem_Ioi.mp h).le)]
  linarith only [l,r,show 8/G = 2*(4/G) by ring]

theorem product_identity {x m : Vec n} {k : Fin n → ℝ} (V : Spectral x m k)
    (hn : 0 < n) (h0 : x 0 = 0) (hx : StrictMono x) (j) :
    V.p j * scaleP x j = V.p 0 * CradleWave.P x := by
  let I := (univ : Finset (Fin (n+1))).erase j
  let f := ∏ i ∈ I, (X - C (x i))
  have a : f.natDegree = n := by simp [f,I,card_erase_of_mem]
  have b : f.coeff n = 1 := by rw [←a];exact (monic_prod_X_sub_C x I).coeff_natDegree
  have t := top V h0 hx hn f a.le
  rw [sum_eq_single j,b] at t
  · have e : |f.eval (x j)| = scaleP x j := by simp [f,eval_prod,scaleP,I,Finset.abs_prod]
    have l := congrArg abs t
    simp only [abs_mul,abs_of_pos (V.pp _),abs_pow,abs_neg,abs_one,one_pow,mul_one,e,
      abs_of_pos (CradleWave.pp hx h0)] at l
    exact l
  · intro i _ ne
    have m : i ∈ I := by simp [I,ne]
    have v : f.eval (x i) = 0 := by
      unfold f;rw [eval_prod];exact prod_eq_zero m (by simp)
    rw [v,mul_zero]
  · simp


theorem close_log {a b G : ℝ} (pa : 0 < a) (pb : 0 < b) (hg : 3200 ≤ G)
    (l : Real.log a-Real.log b ≤ 8/G) :
    a ≤ (1+16/G)*b := by
  have pg : 0 < G := by linarith
  have u : 8/G ≤ 1/2 := by rw [div_le_iff₀ pg];linarith
  have p : 0 ≤ 8/G := by positivity
  have c := Real.exp_bound_div_one_sub_of_interval p (show 8/G < 1 by linarith)
  have e : 1/(1-8/G) ≤ 1+16/G := by
    rw [div_le_iff₀ (by linarith)]
    rw [show 16/G = 2*(8/G) by ring]
    nlinarith
  rw [←Real.log_div pa.ne' pb.ne'] at l
  have v := Real.exp_le_exp.mpr l
  rw [Real.exp_log (div_pos pa pb)] at v
  exact (div_le_iff₀ pb).mp (v.trans (c.trans e))

theorem change_weight {a b c x y G : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (hg : 3200 ≤ G)
    (h : a*x = c*b*y) (px : 0 < x) (py : 0 < y)
    (l : Real.log x-Real.log y ≤ 8/G) (r : Real.log y-Real.log x ≤ 8/G) :
    2*|c*b-a| ≤ 32/G * a := by
  have pg : 0 < G := by linarith
  have f := close_log px py hg l
  have g := close_log py px hg r
  have w : c*b ≤ (1+16/G)*a := by
    apply le_of_mul_le_mul_right _ py
    linarith only [h,mul_le_mul_of_nonneg_left f pa.le]
  have v : a ≤ (1+16/G)*(c*b) := by
    apply le_of_mul_le_mul_right _ px
    linarith only [h,mul_le_mul_of_nonneg_left g (mul_pos pc pb).le]
  rw [show 32/G = 2*(16/G) by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,by linarith only [w]⟩) (by norm_num)
  by_cases t : a ≤ c*b
  · linarith [show 0 ≤ 16/G*a by positivity]
  linarith only [v,mul_le_mul_of_nonneg_left (not_le.mp t).le (show 0 ≤ 16/G by positivity)]

end
end CradleScale

theorem spring_chain_discrepancy_stability {n L : ℕ} (hn : 0 < n)
    {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {t G s R : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (h0 : u 0 = 0) (g0 : v 0 = 0) (hg : 3200 ≤ G)
    (au : ∀ i j, i < j → G ≤ u j-u i) (av : ∀ i j, i < j → G ≤ v j-v i)
    (mm : ∀ i, m i.rev = m i) (mm' : ∀ i, M i.rev = M i)
    (km : ∀ i, k i.rev = k i) (km' : ∀ i, K i.rev = K i)
    (mx : ∀ i, u i^2 ≤ t*2^L)
    (pt : 0 < t) (ut : t ≤ 1) (start : ∀ i, t ≤ V.p 0 * m i)
    (ss : s^2 = 1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val = s → u j = v j)
    (discrepancy : CradleScale.smallSums u v)
    (pr : 0 ≤ R) (old : spring_chain_contrast m k ≤ R) :
    spring_chain_contrast M K ≤ (1+1280/G)^(6*(2*(L+1)+1))*R := by
  let x := fun i => u i^2
  let y := fun i => v i^2
  have pg : 0 < G := by linarith
  have a : StrictMono u := fun i k h => sub_pos.mp (pg.trans_le (au i k h))
  have b : StrictMono v := fun i k h => sub_pos.mp (pg.trans_le (av i k h))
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
  rw [show 1280/G = 40*(32/G) by ring]
  refine spring_chain_parity_stability hn V W x0 hx y0 hy mm mm' km km' ?_ mx pt ut start
    (by positivity) ?_ pc eq ss ?_ pr old
  · intro i ne
    have e := au 0 i (Fin.pos_of_ne_zero ne)
    change 1 ≤ (u i)^2
    nlinarith
  · rw [div_le_iff₀ pg];linarith
  intro j hj
  have fixed := common j hj
  refine ⟨by change u j^2 = v j^2;rw [fixed],?_⟩
  have p (w : Fin (n+1) → ℝ) (hw : StrictMono w) :
      0 < CradleScale.scaleP w j :=
    Finset.prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr (hw.injective.ne (Ne.symm (Finset.mem_erase.mp hi).1)))
  refine CradleScale.change_weight (V.pp _) (W.pp _) pc hg ?_ (p x hx) (p y hy)
    (CradleScale.prod_log (CradleScale.small_rev discrepancy) pg pv pu av au j fixed.symm)
    (CradleScale.prod_log discrepancy pg pu pv au av j fixed)
  rw [mul_assoc,CradleScale.product_identity V hn x0 hx,CradleScale.product_identity W hn y0 hy]
  exact eq.symm
