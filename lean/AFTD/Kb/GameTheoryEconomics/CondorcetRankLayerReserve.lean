import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankLayerSquare
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAvoidanceSquare
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAvoidanceOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_rank_layer_reserve

Topic: social_choice   Node: 2ebff6151723

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/square.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. Conditional association in directed percolation is discussed in https://arxiv.org/abs/math/0408176 (Theorems 1.2 and 3.1).

Let n be natural and C assign to each k in Fin n a finite set of at most four strictly earlier indices in Fin n. Let e,q be real functions on Fin n with each e between zero and 0.003 inclusive and each q between 0.70 and one inclusive. For every finite subset S of Fin n, 0.34 to the power of the cardinality of S is at most RankLayerLaw.cdf C e q S 0 times the square of RankLayerLaw.cdf C e q S 1.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset RankOrder RankBridge
noncomputable section
namespace RankExtra

def factor : Kind → ℝ
  | .stuck => 10/7
  | .seed => 1000/997
  | .gate => 1

def loadF (b : ℕ → Kind) (S : Finset ℕ) := ∏ i ∈ S, factor (b i)

lemma ge (u : Kind) : 1 ≤ factor u := by cases u <;> norm_num [factor]
lemma load_pos (b : ℕ → Kind) (S : Finset ℕ) : 0 < loadF b S :=
  prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (ge _)
lemma load_mono (b : ℕ → Kind) {S T : Finset ℕ} (h : S ⊆ T) :
    loadF b S ≤ loadF b T := by
  apply prod_le_prod_of_subset_of_one_le h
  · exact fun _ _ => zero_le_one.trans (ge _)
  · exact fun _ _ _ => ge _

def reduced (E : Law) (n : ℕ) (b : ℕ → Kind) (S : Finset ℕ) :=
  L E n S / (loadF b S)^3

lemma gate_adj (l u a c z r : ℝ) (ha : 0 < a) (hc : a ≤ c)
    (hu : 0 ≤ u) (hr : 0 < r) (hs : z*r ≤ l) :
    (z/a - (0.66/0.295)*(u/a-u/c))*r ≤ l/a := by
  have hw := div_le_div_of_nonneg_left hu ha hc
  calc
    _ ≤ z/a*r := mul_le_mul_of_nonneg_right (sub_le_self _
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hw))) hr.le
    _ = z*r/a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hs ha.le

variable {n : ℕ} {E : Law} {b : ℕ → Kind} {C : ℕ → Finset ℕ}
variable (h : Runs n E b C)
include h

lemma low_nonneg (k : ℕ) (hk : k≤n) (S : Finset ℕ) : 0 ≤ L E k S := by
  rw [L,← map_zero (E k)]
  apply h.order _ hk
  intro x
  rcases bits S x with ⟨a|a,c|c⟩ <;> norm_num [a,c]

lemma step_extra {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) :
    RankSquare.Step (B E n) (reduced E n b) k S := by
  have hk0 := Nat.le_of_lt hk
  have ins : insert k S ⊆ range (k+1) := by
    rw [range_add_one]
    exact insert_subset_insert k s
  obtain ⟨be,le⟩ := stable h le_rfl hk ins
  obtain ⟨bo,lo⟩ := stable h le_rfl hk0 s
  have nz := low_nonneg h k hk0 S
  have fd : loadF b (insert k S) = factor (b k) * loadF b S := by
    exact prod_insert (fun e => (lt_irrefl k) (mem_range.mp (s e)))
  have hd := load_pos b S
  have nn := mul_nonneg (div_nonneg nz (pow_nonneg hd.le 3)) (sq_nonneg (B E k S))
  cases j : b k with
  | stuck =>
    left
    unfold reduced
    rw [le,be,bo,lo,recurB h hk s,fd,j,mul_pow,mul_comm _ (loadF b S ^ 3),← div_div]
    have ll : L E (k+1) (insert k S) = 1 * L E k S := by
      rw [L,h.recurrence _ hk,j,lowPlain s _ _ 1 (by intro x; norm_num [q,m,r,t]),map_smul,
        smul_eq_mul]
      rfl
    rw [ll]
    simp only [r,t,factor]
    ring_nf at nn ⊢
    linarith only [nn]
  | seed =>
    left
    unfold reduced
    rw [le,be,bo,lo,recurB h hk s,fd,j,mul_pow,mul_comm _ (loadF b S ^ 3),← div_div]
    have ll : L E (k+1) (insert k S) = 0.61 * L E k S := by
      rw [L,h.recurrence _ hk,j,lowPlain s _ _ 0.61 (by intro x; norm_num [q,m,r,t]),map_smul,
        smul_eq_mul]
      rfl
    rw [ll]
    simp only [r,t,factor]
    ring_nf at nn ⊢
    linarith only [nn]
  | gate =>
    obtain ⟨bu,lu⟩ := stable h le_rfl hk0 (union_subset s (h.dag k hk))
    right
    let z := E k (av (S ∪ C k) * cold S)
    let a := loadF b S ^ 3
    let c := loadF b (S ∪ C k) ^ 3
    let u := L E k (S ∪ C k)
    refine ⟨C k,h.dag k hk,h.size k hk,z/a - 0.66/0.295*(u/a-u/c),?_,?_,?_⟩
    · unfold reduced
      rw [bo,lo,bu,div_mul_eq_mul_div (L E k S)]
      exact gate_adj _ u a c z _ (pow_pos hd 3)
        (pow_le_pow_left₀ hd.le (load_mono b subset_union_left) 3)
        (low_nonneg h k hk0 _) (positive h hk0 S s) (sign h hk s)
    · rw [be,bo,bu,recurB h hk s,j]
      rfl
    · unfold reduced
      rw [le,lo,lu,fd,j]
      change L E (k+1) (insert k S) / (1 * loadF b S)^3 = _
      have eq : L E (k+1) (insert k S) = 0.635*L E k S - 0.295*z + 0.66*u := by
        rw [L,h.recurrence _ hk,j,lowGate s,map_add,map_sub]
        simp only [map_smul,smul_eq_mul,L,z,u]
      rw [eq,one_mul]
      unfold a c u
      ring

lemma stronger (S : Finset ℕ) (s : S ⊆ range n) :
    0.34^S.card ≤ reduced E n b S * B E n S^2 := by
  have a : av ∅ = 1 := by funext x; simp [av]
  have c : cold ∅ = 1 := by funext x; simp [cold]
  have unit : B E n ∅ = 1 ∧ reduced E n b ∅ = 1 := by
    simp only [B,L,reduced,loadF,prod_empty,one_pow,div_one,a,c,mul_one,h.unit n le_rfl,and_self]
  have anti (T : Finset ℕ) (_ : T ⊆ range n) (U : Finset ℕ) (e : U ⊆ T) :
      B E n T ≤ B E n U := by
    apply h.order n le_rfl
    intro x
    unfold av
    split_ifs with t u u
    · exact le_rfl
    · exact False.elim (u (fun i hi => t i (e hi)))
    · norm_num
    · exact le_rfl
  exact (condorcet_rank_avoidance_square n (B E n) (reduced E n b) unit (positive h le_rfl) anti
    (fun _ hk _ sub => step_extra h hk sub)).1 S s

end RankExtra
end

open Finset RankOrder RankBridge
open scoped Classical
noncomputable section
namespace RankExtra
variable {n : ℕ}

def flipAt (i : Fin n) (D : Mask n) : Mask n :=
  fun j => if j = i then !(D j) else D j

lemma flip_twice (i : Fin n) : Function.Involutive (flipAt i) := by
  intro D
  funext j
  by_cases h : j = i <;> simp [flipAt,h]

variable (C : Children n) (dag : ∀ k, ∀ j ∈ C k, j < k)
variable (e v : Fin n → ℝ)
include dag

lemma flip_cond (D : Mask n) (i j : Fin n) (h : j ≤ i) :
    (∀ a ∈ C j, flipAt i D a = false) ↔ (∀ a ∈ C j, D a = false) := by
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  simp only [flipAt,if_neg (ne_of_lt (lt_of_lt_of_le (dag _ _ ha) h))]

lemma flip_pair (D : Mask n) (i : Fin n) :
    priority C e v D i + priority C e v (flipAt i D) i = 1 := by
  simp only [priority,flip_cond C dag D i i le_rfl]
  cases j : D i <;> simp [flipAt,j]

def pref (C : Children n) (e v : Fin n → ℝ) (k : ℕ) (D : Mask n) :=
  ∏ j ∈ before n k, priority C e v D j

lemma flip_pref (D : Mask n) (i : Fin n) :
    pref C e v i.val (flipAt i D) = pref C e v i.val D := by
  apply prod_congr rfl
  intro j hj
  have h : j < i := (mem_filter.mp hj).2
  simp only [priority,flip_cond C dag D i j h.le]
  rw [show flipAt i D j = D j by simp [flipAt,h.ne]]

lemma flip_next (D : Mask n) (i : Fin n) :
    pref C e v (i.val+1) D + pref C e v (i.val+1) (flipAt i D) =
    pref C e v i.val D := by
  have step (M : Mask n) : pref C e v (i.val+1) M =
      priority C e v M i * pref C e v i.val M := by
    rw [pref,before_next,prod_insert (by simp [before])]
    rfl
  rw [step,step,flip_pref C dag,← add_mul,flip_pair C dag,one_mul]

lemma normalize : ∑ D : Mask n, prior C e v D = 1 := by
  have each (k : ℕ) (hk : k ≤ n) :
      (∑ D : Mask n, pref C e v k D) * (2:ℝ)^k = (2:ℝ)^n := by
    induction k with
    | zero =>
      have bz : before n 0 = ∅ := by ext; simp [before]
      simp [pref,bz,Mask,Fintype.card_fun]
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      let f : Mask n ≃ Mask n := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
      have eq : 2 * (∑ D : Mask n, pref C e v (k+1) D) =
          ∑ D : Mask n, pref C e v k D := by
        rw [two_mul]
        nth_rw 2 [← f.sum_comp (pref C e v (k+1))]
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun D _ => flip_next C dag e v D i)
      rw [pow_succ,← ih (Nat.le_of_succ_le hk),← eq]
      ring
  have bn : before n n = univ := by
    ext i
    simp [before,i.isLt]
  have h := each n le_rfl
  simp only [pref,bn] at h
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) (h.trans (one_mul _).symm)

end RankExtra
end

open Finset RankOrder RankBridge
open scoped Classical
noncomputable section
namespace RankExtra
variable {n : ℕ} (C : Children n) (e v : Fin n → ℝ) (S : Finset (Fin n))

def tweak (S : Finset (Fin n)) (f : Fin n → ℝ) (a : ℝ) (i : Fin n) :=
  if i ∈ S then a else f i

lemma comparison (D : Mask n)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 0.003) (hv : ∀ i, 0.70 ≤ v i ∧ v i ≤ 1) :
    prior C (tweak S e 0) (tweak S v 1) D ≤
      prob C e v S D * loadF (typ C D) (flat S) := by
  unfold prob
  split
  next ok =>
    rw [loadF,flat,prod_image Fin.val_injective.injOn]
    have ex : (∏ i : Fin n, if i ∈ S then factor (typ C D i.val) else 1)
        = ∏ i ∈ S, factor (typ C D i.val) := by
      rw [prod_ite_mem univ S (fun i => factor (typ C D i.val)),univ_inter]
    rw [← ex,prior,prior,← prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      simp only [priority,tweak]
      split_ifs <;> linarith [(he i).1,(he i).2,(hv i).1,(hv i).2]
    · intro i _
      by_cases hi : i ∈ S
      · have bit := ok i hi
        simp only [priority,tweak,hi,if_true,bit,typ,dif_pos i.isLt,Fin.eta,
          Bool.false_eq_true,if_false]
        split_ifs <;> norm_num [factor] <;> linarith [(he i).2,(hv i).1]
      · simp [priority,tweak,hi]
  next bad =>
    unfold clear at bad
    push Not at bad
    obtain ⟨i,hi,bit⟩ := bad
    have yes : D i = true := by cases t : D i <;> simp_all
    rw [zero_mul]
    apply le_of_eq
    apply prod_eq_zero (mem_univ i)
    simp [priority,tweak,yes,hi]

end RankExtra
end

open Finset RankOrder RankLayerLaw
open scoped Classical
noncomputable section
namespace RankExtra
open RankBridge
lemma conclude {n : ℕ} (C : Children n) (e v : Fin n → ℝ)
    (dag : ∀ k, ∀ a ∈ C k, a < k) (deg : ∀ k, (C k).card ≤ 4)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 0.003) (hv : ∀ i, 0.70 ≤ v i ∧ v i ≤ 1) (S : Finset (Fin n)) :
    0.34^S.card ≤ RankLayerLaw.cdf C e v S 0 * RankLayerLaw.cdf C e v S 1 ^ 2 := by
  have w (D : Mask n) := prun C D dag deg
  let f := prob C e v S
  have a0 : RankLayerLaw.cdf C e v S 0 = ∑ D, f D * L (P C D) n (flat S) := by
    apply weighted C dag e v S 0 (av (flat S) * cold (flat S))
    intro D s
    simp only [(thresholds D s S).2.2,Pi.mul_apply]
    rcases bits (flat S) s with ⟨i|i,j|j⟩ <;> norm_num [i,j]
  have a1 : RankLayerLaw.cdf C e v S 1 = ∑ D, f D * B (P C D) n (flat S) := by
    apply weighted C dag e v S 1 (av (flat S))
    intro D s
    simp only [(thresholds D s S).2.1]
    rcases (bits (flat S) s).1 with i|i <;> norm_num [i]
  let t (D : Mask n) := loadF (typ C D) (flat S)
  have ht (D : Mask n) : 0 < t D := load_pos _ _
  let p (D : Mask n) := f D * t D
  have hp (D : Mask n) : 0 ≤ p D := by
    refine mul_nonneg ?_ (ht D).le
    unfold f prob
    split
    · exact prpos C e v D (fun i => ⟨(he i).1,by linarith [(he i).2]⟩)
        (fun i => ⟨by linarith [(hv i).1],(hv i).2⟩)
    · exact le_rfl
  have mass : 1 ≤ ∑ D, p D := by
    rw [← normalize C dag (tweak S e 0) (tweak S v 1)]
    exact sum_le_sum (fun D _ => comparison C e v S D he hv)
  have adj (g : Mask n → ℝ) : (∑ D, f D * g D) = ∑ D, p D * (g D / t D) := by
    apply sum_congr rfl
    intro D _
    unfold p
    rw [mul_assoc,mul_div_cancel₀ _ (ht _).ne']
  rw [a0,a1,adj,adj]
  have cost : (0.34:ℝ)^S.card ≤ 0.34^S.card * (∑ D, p D)^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ mass)
  refine cost.trans (average _ (by positivity) p (fun D => L (P C D) n (flat S)/t D)
    (fun D => B (P C D) n (flat S)/t D) hp
    (fun D => div_pos (positive (w D) le_rfl _ (flats S).1) (ht D)) ?_)
  intro D
  rw [← (flats S).2]
  apply (stronger (w D) _ (flats S).1).trans_eq
  unfold reduced t
  ring

end RankExtra
end

theorem condorcet_rank_layer_reserve (n : ℕ) (C : Fin n → Finset (Fin n))
    (e q : Fin n → ℝ) (dag : ∀ k, ∀ i ∈ C k, i < k)
    (deg : ∀ k, (C k).card ≤ 4)
    (he : ∀ k, 0 ≤ e k ∧ e k ≤ 0.003) (hq : ∀ k, 0.70 ≤ q k ∧ q k ≤ 1)
    (S : Finset (Fin n)) :
    0.34^S.card ≤
      RankLayerLaw.cdf C e q S 0 * RankLayerLaw.cdf C e q S 1 ^ 2 := by
  exact RankExtra.conclude C e q dag deg he hq S
