import AFTD.Prelude
import AFTD.Kb.Physics.CradleAdaptiveRotationRepairs
import AFTD.Kb.Physics.CradleNearRotationDiscrepancy

/-!
# cradle_three_gap_sparse_repairs

Topic: classical_mechanics   Node: 29055f0c4deb

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Split into eight subsequences. Apply cradle_adaptive_rotation_repairs to each to decide how many edits are needed. On consecutive full blocks of size 10²² reassign those corrections to sites in the two windows of width 1/1000 at the endpoints of the centered interval. The good-block discrepancy guarantees enough sites. Leave the final partial block unchanged. Every interval cuts at most two full blocks and the partial block. Use the rough bound by the block size at the cuts and sum the eight estimates.

For centered values dₖ in [−1/2,1/2) for k=0 through N−1, call an interval of length L good when on it d is within 1/√L modulo one of a translate of the rotation k(√2−1)/8. Suppose every nonempty interval of length at most 10²⁴ is good. There are representatives vₖ=dₖ or dₖ±1 of absolute value at most 501/1000 with error sum of magnitude at most 10²⁵√L on every nonempty interval, changing at most 10²⁵√L representatives on each good interval.
-/

open Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 4000
namespace CradleNarrow
open CradleRepair
noncomputable section

def B : ℕ := 10000000000000000

lemma room {a b : ℕ} (sz : b-a=B) (d : ℕ → ℝ)
    (r : ∀ k ∈ Ico a b, -1/2 ≤ d k ∧ d k < 1/2) (g : Good d a b)
    (x y : ℝ) (hx : -1/2 ≤ x) (hy : y ≤ 1/2) (eq : y-x=1/1000) :
    4004 * Real.sqrt ((b-a:ℕ):ℝ) ≤
      (((Ico a b).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) := by
  have hh : 1 ≤ b-a := by rw [sz];norm_num [B]
  obtain ⟨w,hw⟩ := g
  let f (k : Fin (b-a)) := a+k.val
  let u := fun k => d (f k)
  have m (k) : f k ∈ Ico a b := by rw [mem_Ico];unfold f;omega
  have rot (k : Fin (b-a)) : ∃ l : ℤ,
      |u k-(w+a*(Real.sqrt 2-1))-(k.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt ((b-a:ℕ):ℝ) := by
    obtain ⟨l,hl⟩ := hw (f k) (m k)
    refine ⟨l,?_⟩
    unfold u f
    unfold f at hl
    push_cast at hl
    convert hl using 2
    ring
  have cnt := (cradle_near_rotation_discrepancy hh u _ (fun k => r _ (m k)) rot).2
    x y hx (by linarith) hy
  have le : ((univ.filter (fun k => x ≤ u k ∧ u k < y)).card:ℝ) ≤
      (((Ico a b).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn f
    · exact fun k hk => mem_filter.mpr ⟨m k,(mem_filter.mp hk).2⟩
    exact fun _ _ _ _ he => Fin.ext (Nat.add_left_cancel he)
  have cast : ((b-a:ℕ):ℝ) = 100000000^2 := by rw [sz];norm_num [B]
  have sr : Real.sqrt ((b-a:ℕ):ℝ) = 100000000 := by rw [cast, Real.sqrt_sq (by norm_num)]
  rw [eq,sr,cast] at cnt
  rw [sr]
  linarith only [le,(abs_le.mp cnt).1]

lemma select {a b : ℕ} (sz : b-a=B) (d v : ℕ → ℝ)
    (r : ∀ k ∈ Ico a b, -1/2 ≤ d k ∧ d k < 1/2) (g : Good d a b)
    (small : (((Ico a b).filter (fun k => v k ≠ d k)).card:ℝ) ≤
      4004 * Real.sqrt ((b-a:ℕ):ℝ))
    (s x y : ℝ) (ns : s ≠ 0) (hx : -1/2 ≤ x) (hy : y ≤ 1/2) (eq : y-x=1/1000) :
    ∃ T : Finset ℕ, (∀ k ∈ T, x ≤ d k ∧ d k < y) ∧
      ∑ k ∈ Ico a b, (if k ∈ T then (1:ℝ) else 0) =
      ∑ k ∈ Ico a b, (if v k=d k+s then (1:ℝ) else 0) := by
  let P := (Ico a b).filter fun k => v k=d k+s
  let S := (Ico a b).filter fun k => x ≤ d k ∧ d k < y
  have inc : P ⊆ (Ico a b).filter (fun k => v k ≠ d k) := by
    intro k hk
    obtain ⟨hm,he⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hm,fun h => ns (by linarith)⟩
  have le : P.card ≤ S.card := (card_le_card inc).trans (Nat.cast_le (α:=ℝ) |>.mp
    (small.trans (room sz d r g x y hx hy eq)))
  obtain ⟨T,t,ct⟩ := exists_subset_card_eq le
  refine ⟨T,fun _ h => (mem_filter.mp (t h)).2,?_⟩
  have e : ((Ico a b).filter (fun k => k ∈ T)) = T := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp (t h)).1,h⟩⟩
  rw [sum_boole,sum_boole,e,ct]

def Valid (d u : ℕ → ℝ) (k : ℕ) :=
  |u k| ≤ 501/1000 ∧ (u k=d k ∨ u k=d k+1 ∨ u k=d k-1)

lemma block {a b : ℕ} (sz : b-a=B) (d v : ℕ → ℝ)
    (r : ∀ k ∈ Ico a b, -1/2 ≤ d k ∧ d k < 1/2) (g : Good d a b)
    (small : (((Ico a b).filter (fun k => v k ≠ d k)).card:ℝ) ≤
      4004 * Real.sqrt ((b-a:ℕ):ℝ))
    (hv : ∀ k ∈ Ico a b, v k=d k ∨ v k=d k+1 ∨ v k=d k-1) :
    ∃ u : ℕ → ℝ, (∀ k ∈ Ico a b, Valid d u k) ∧
      (∑ k ∈ Ico a b, u k) = (∑ k ∈ Ico a b, v k) ∧
      (∑ k ∈ Ico a b, edits d u k) = ∑ k ∈ Ico a b, edits d v k := by
  obtain ⟨P,hP,eP⟩ := select sz d v r g small 1 (-1/2) (-499/1000)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨Q,hQ,eQ⟩ := select sz d v r g small (-1) (499/1000) (1/2)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  let u := fun k => d k+(if k ∈ P then (1:ℝ) else 0)-(if k ∈ Q then (1:ℝ) else 0)
  have dis (k) (h : k ∈ P) (h' : k ∈ Q) : False := by linarith [(hP k h).2,(hQ k h').1]
  refine ⟨u,?_,?_,?_⟩
  · intro k hk
    have a1 := r _ hk
    unfold Valid u
    by_cases p : k ∈ P
    · rw [if_pos p,if_neg (dis k p),sub_zero]
      exact ⟨abs_le.mpr ⟨by linarith [a1.1],by linarith [(hP k p).2]⟩,Or.inr (Or.inl rfl)⟩
    rw [if_neg p,add_zero]
    by_cases q : k ∈ Q
    · rw [if_pos q]
      exact ⟨abs_le.mpr ⟨by linarith [(hQ k q).1],by linarith [a1.2]⟩,Or.inr (Or.inr rfl)⟩
    rw [if_neg q,sub_zero]
    exact ⟨abs_le.mpr ⟨by linarith [a1.1],by linarith [a1.2]⟩,Or.inl rfl⟩
  · unfold u
    rw [sum_sub_distrib,sum_add_distrib,eP,eQ,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rcases hv k hk with h|h|h <;> split_ifs <;> (first | linarith | grind)
  have eq : (∑ k ∈ Ico a b, edits d u k) =
      (∑ k ∈ Ico a b, if k ∈ P then (1:ℝ) else 0)+
      (∑ k ∈ Ico a b, if k ∈ Q then (1:ℝ) else 0) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    unfold edits u
    by_cases p : k ∈ P
    · have nq : k ∉ Q := dis k p
      simp [p,nq]
    by_cases q : k ∈ Q <;> simp [p,q]
  rw [eq,eP,eQ,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  unfold edits
  rcases hv k hk with h|h|h <;> split_ifs <;> (first | linarith | grind)


lemma transfer {N : ℕ} (f : ℕ → ℝ) (bound : ∀ k < N, |f k| ≤ 3)
    (blocksum : ∀ i : ℕ, (i+1)*B ≤ N → ∑ k ∈ Ico (i*B) ((i+1)*B), f k = 0)
    (i j : ℕ) (hi : i < j) (hj : j ≤ N) :
    |∑ k ∈ Ico i j, f k| ≤ 10^18 := by
  have zero (i : ℕ) (h : i*B ≤ N) : ∑ k ∈ range (i*B), f k = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : i*B ≤ (i+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hs := blocksum i h
      rw [sum_Ico_eq_sub _ le,ih (le.trans h),sub_zero] at hs
      exact hs
  have pref (m : ℕ) (h : m ≤ N) : |∑ k ∈ range m, f k| ≤ 3*(B:ℝ) := by
    let a := m/B*B
    have ha : a ≤ m := Nat.div_mul_le_self _ _
    have hb : m-a ≤ B := by
      have mod : m%B+a=m := by unfold a;rw [Nat.mul_comm _ B]; exact Nat.mod_add_div _ _
      rw [show m-a=m%B by omega]
      exact (Nat.mod_lt _ (by norm_num [B] : 0 < B)).le
    have eq : (∑ k ∈ Ico a m, f k) = ∑ k ∈ range m, f k := by
      rw [sum_Ico_eq_sub _ ha, show (∑ k ∈ range a, f k) = 0 from zero _ (ha.trans h),sub_zero]
    rw [←eq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _k ∈ Ico a m, (3:ℝ))
    · exact sum_le_sum fun k hk => bound k ((mem_Ico.mp hk).2.trans_le h)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by norm_num)
  rw [sum_Ico_eq_sub _ hi.le]
  apply (abs_sub _ _).trans
  have a := pref i (hi.le.trans hj)
  have b := pref j hj
  norm_num [B] at a b
  linarith

lemma repair (N : ℕ) (d : ℕ → ℝ) (r : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2)
    (g : ∀ i j : ℕ, i < j → j ≤ N → j-i=B → Good d i j) :
    ∃ u : ℕ → ℝ, (∀ k < N, Valid d u k) ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        |∑ k ∈ Ico i j, u k| ≤ 10^20*Real.sqrt ((j-i:ℕ):ℝ) ∧
        (Good d i j → ∑ k ∈ Ico i j, edits d u k ≤ 10^20*Real.sqrt ((j-i:ℕ):ℝ)) := by
  obtain ⟨v,hv,_,cost⟩ := cradle_adaptive_rotation_repairs N d r 0 (by norm_num)
  have data (i : ℕ) : ∃ t : ℕ → ℝ,
      (∀ k ∈ Ico (i*B) ((i+1)*B), k < N → Valid d t k) ∧
      ((i+1)*B ≤ N →
        (∑ k ∈ Ico (i*B) ((i+1)*B), (t k-v k)) = 0 ∧
        (∑ k ∈ Ico (i*B) ((i+1)*B), (edits d t k-edits d v k)) = 0) := by
    by_cases h : (i+1)*B ≤ N
    swap
    · refine ⟨d,fun k _ kN => ⟨abs_le.mpr
        ⟨by linarith [(r k kN).1],by linarith [(r k kN).2]⟩,Or.inl rfl⟩,fun e => (h e).elim⟩
    have lt : i*B < (i+1)*B := by rw [add_mul,one_mul];exact Nat.lt_add_of_pos_right (by norm_num [B])
    have sz : (i+1)*B-i*B=B := by rw [add_mul,one_mul,Nat.add_sub_cancel_left]
    have good := g _ _ lt h sz
    obtain ⟨t,ht,hs,hc⟩ := block sz d v
      (fun k hk => r k ((mem_Ico.mp hk).2.trans_le h)) good ((cost _ _ lt h).2 good)
      (fun k hk => hv k ((mem_Ico.mp hk).2.trans_le h))
    exact ⟨t,fun k hk _ => ht k hk,fun _ =>
      ⟨by rw [sum_sub_distrib,hs,sub_self],by rw [sum_sub_distrib,hc,sub_self]⟩⟩
  choose t ht hs using data
  let u := fun k => t (k/B) k
  have pos : 0 < B := by norm_num [B]
  have eq (i k : ℕ) (h : k ∈ Ico (i*B) ((i+1)*B)) : u k=t i k := by
    have e : k/B=i := le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (mem_Ico.mp h).2))
      ((Nat.le_div_iff_mul_le pos).mpr (mem_Ico.mp h).1)
    unfold u;rw [e]
  have hu (k : ℕ) (h : k < N) : Valid d u k := ht _ k (mem_Ico.mpr
      ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩) h
  refine ⟨u,hu,?_⟩
  intro i j hij hj
  have sq : 1 ≤ Real.sqrt ((j-i:ℕ):ℝ) := by
    have x : 1 ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
    simpa using Real.sqrt_le_sqrt x
  obtain ⟨x,y⟩ := cost i j hij hj
  constructor
  · have le : ∀ k < N, |u k-v k| ≤ 3 := by
      intro k hk
      have a := abs_le.mp (hu k hk).1
      have b := r k hk
      rcases hv k hk with h|h|h <;> rw [abs_le] <;> constructor <;> linarith
    have z := transfer (N:=N) (fun k => u k-v k) le (fun l h => by
      rw [sum_congr rfl (fun k hk => congrArg (fun z => z-v k) (eq l k hk))]
      exact (hs l h).1) i j hij hj
    rw [sum_sub_distrib] at z
    rw [abs_le];constructor <;> linarith only [abs_le.mp x,abs_le.mp z,sq]
  intro good
  have le : ∀ k < N, |edits d u k-edits d v k| ≤ 3 := by
    intro k hk;unfold edits;split_ifs <;> norm_num
  have z := transfer (N:=N) (fun k => edits d u k-edits d v k) le (fun l h => by
    refine Eq.trans (sum_congr rfl (fun k hk => ?_)) (hs l h).2
    unfold edits;rw [eq l k hk]) i j hij hj
  rw [sum_sub_distrib] at z
  have ye : (∑ k ∈ Ico i j, edits d v k) ≤ 4004*Real.sqrt ((j-i:ℕ):ℝ) := by
    simpa only [edits,sum_boole] using y good
  linarith only [(abs_le.mp z).2,ye,sq]



def localGood (d : ℕ → ℝ) (i j : ℕ) :=
    ∃ w : ℝ, ∀ k ∈ Ico i j, ∃ l : ℤ,
      |d k-w-(k:ℝ)*((Real.sqrt 2-1)/8)-(l:ℝ)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)
def ix (r i : ℕ) := (i+7-r)/8

lemma transferGood {d : ℕ → ℝ} {i j a b r : ℕ} (hab : a < b) (le : b-a ≤ j-i)
    (inside : ∀ k ∈ Ico a b, 8*k+r ∈ Ico i j) (g : localGood d i j) :
    Good (fun k => d (8*k+r)) a b := by
  obtain ⟨w,hw⟩ := g
  refine ⟨w+r*((Real.sqrt 2-1)/8),fun k hk => ?_⟩
  obtain ⟨l,hl⟩ := hw _ (inside k hk)
  have ha : 0 < b-a := by omega
  have e : d (8*k+r)-(w+r*((Real.sqrt 2-1)/8))-(k:ℝ)*(Real.sqrt 2-1)-(l:ℝ) =
      d (8*k+r)-w-((8*k+r:ℕ):ℝ)*((Real.sqrt 2-1)/8)-(l:ℝ) := by push_cast;ring
  refine ⟨l,?_⟩
  rw [e]
  exact hl.trans (one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast le)))

lemma splitSum (i j : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ Ico i j, u k) =
    ∑ r ∈ range 8, ∑ k ∈ Ico (ix r i) (ix r j), u (8*k+r) := by
  have map (k) (_ : k ∈ Ico i j) : k%8 ∈ range 8 := mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=fun k => k%8) map]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  symm
  apply sum_bij (fun k _ => 8*k+r)
  · intro k hk;rw [mem_Ico] at hk;unfold ix at hk
    rw [mem_filter,mem_Ico];omega
  · intro k _ l _ h;omega
  · intro k hk
    rw [mem_filter,mem_Ico] at hk
    exact ⟨k/8,mem_Ico.mpr (by unfold ix;omega),by omega⟩
  · intros;rfl

end
end CradleNarrow
open CradleNarrow

theorem cradle_three_gap_sparse_repairs (N : ℕ) (d : ℕ → ℝ)
    (ran : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2) :
    let good := fun i j : ℕ => ∃ w : ℝ, ∀ k ∈ Finset.Ico i j, ∃ l : ℤ,
      |d k-w-(k:ℝ)*((Real.sqrt 2-1)/8)-(l:ℝ)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)
    (∀ i j : ℕ, i < j → j ≤ N → j-i ≤ 10^24 → good i j) →
    ∃ v : ℕ → ℝ,
      (∀ k < N, |v k| ≤ 501/1000 ∧ (v k=d k ∨ v k=d k+1 ∨ v k=d k-1)) ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        |∑ k ∈ Finset.Ico i j, v k| ≤ 10^25*Real.sqrt ((j-i:ℕ):ℝ) ∧
        (good i j → (((Finset.Ico i j).filter (fun k => v k ≠ d k)).card:ℝ) ≤
          10^25*Real.sqrt ((j-i:ℕ):ℝ)) := by
  change (∀ i j : ℕ, i < j → j ≤ N → j-i ≤ 10^24 → localGood d i j) → _
  intro g
  let x := fun (r k : ℕ) => d (8*k+r)
  have rk (r k : ℕ) (h : k < ix r N) : -1/2 ≤ x r k ∧ x r k < 1/2 :=
    ran _ (by unfold ix at h;omega)
  have gr (r a b : ℕ) (ab : a < b) (bn : b ≤ ix r N) (sz : b-a=B) :
      CradleRepair.Good (x r) a b := by
    unfold ix at bn
    unfold B at sz
    have e := g (8*a+r) (8*b+r-7) (by omega) (by omega) (by omega)
    exact transferGood ab (by omega : b-a ≤ (8*b+r-7)-(8*a+r))
      (fun k hk => by rw [mem_Ico] at hk ⊢;omega) e
  choose u hu hc using fun r => repair _ _ (rk r) (gr r)
  let v (k : ℕ) := u (k%8) (k/8)
  have eq (r k : ℕ) (hr : r < 8) : v (8*k+r)=u r k := by
    unfold v
    rw [show (8*k+r)%8=r by omega,show (8*k+r)/8=k by omega]
  refine ⟨v,?_,?_⟩
  · intro k hk
    have hv := hu (k%8) (k/8) (by unfold ix;omega)
    unfold Valid x at hv
    rw [show 8*(k/8)+k%8=k by omega] at hv
    exact hv
  intro i j ij jn
  have part (r : ℕ) (hr : r ∈ range 8) :
      |∑ k ∈ Ico (ix r i) (ix r j), v (8*k+r)| ≤ 10^20*Real.sqrt ((j-i:ℕ):ℝ) ∧
      (localGood d i j → (∑ k ∈ Ico (ix r i) (ix r j), CradleRepair.edits d v (8*k+r)) ≤
        10^20*Real.sqrt ((j-i:ℕ):ℝ)) := by
    rw [mem_range] at hr
    by_cases h : ix r i < ix r j
    swap
    · rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty,sum_empty,abs_zero]
      exact ⟨by positivity,fun _ => by positivity⟩
    have le : ix r j-ix r i ≤ j-i := by unfold ix;omega
    have lim := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show ((ix r j-ix r i:ℕ):ℝ) ≤ ((j-i:ℕ):ℝ) by exact_mod_cast le))
      (show (0:ℝ) ≤ 10^20 by norm_num)
    obtain ⟨m,p⟩ := hc r _ _ h (by unfold ix;omega)
    constructor
    · simp_rw [fun k => eq r k hr]
      exact m.trans lim
    intro good
    have gg : CradleRepair.Good (x r) (ix r i) (ix r j) :=
      transferGood h le (fun k hk => by rw [mem_Ico] at hk ⊢;unfold ix at hk;omega) good
    unfold CradleRepair.edits
    simp_rw [fun k => eq r k hr]
    exact (p gg).trans lim
  have tot : (∑ _r ∈ range 8, 10^20*Real.sqrt ((j-i:ℕ):ℝ)) ≤ 10^25*Real.sqrt ((j-i:ℕ):ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast;linarith [Real.sqrt_nonneg ((j-i:ℕ):ℝ)]
  constructor
  · rw [splitSum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r hr => (part r hr).1).trans tot)
  intro good
  have e : (((Ico i j).filter (fun k => v k ≠ d k)).card:ℝ) =
      ∑ k ∈ Ico i j, CradleRepair.edits d v k := by simp only [CradleRepair.edits,sum_boole]
  rw [e,splitSum]
  exact (sum_le_sum fun r hr => (part r hr).2 good).trans tot
