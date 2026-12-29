import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineTwoIntervals
import AFTD.Kb.Tcs.BonsaiSpineBlankSeparation
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bonsai_spine_two_window_exclusion

Topic: combinatorics   Node: 77f4029fa8c7

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

For every leaf bound L there is a natural c giving the following exclusion for sequences of n-vertex rooted ancestor orders A,B, each with at most L leaves, with equal hook moments for positive orders from m through n, all eventually. Define the impulse at row h, column q as minus the coefficient of Y^h X^(n−q+1) in (Y−X)(Y−1) times the difference of the common-ancestor sample polynomials. Say a fixed strip of real matrices b_j supported on common finite integer sets T×D occurs at arguments z_j if for some integer r,up and natural p with m+c≤p≤n+1 and r+T in (p,up], the impulse for p−c<h≤up equals the sum over the given indices j of b_j(h−r,q−h−(z_j−r)) for all q. Measure row moments by summing b_j(u,v)(−v)^l over v. Let x,y be integer sequences with x,y,y−x tending to positive infinity and x/y tending to a real r₀. Suppose a fixed strip on two indices occurs eventually at arguments x,y. Both matrices have all row moments zero below k and one has a nonzero kth row moment. Suppose a second fixed strip has a distinguished matrix at argument y with all row moments zero below a and some nonzero ath row moment. The remaining finite set of indices excludes zero, has moments zero through a, and has arguments z_j tending to positive infinity with (y−x)/z_j each having a finite limit. When r₀ differs from one assume this second strip occurs eventually. These assumptions are contradictory.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiTrack
open Filter Finset BonsaiBlank BonsaiPathBand
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

structure Strip where
  T : Finset ℤ
  D : Finset ℤ
  b : ℕ → ℤ → ℤ → ℝ

namespace Strip
variable (W : Strip)

def mu (i : ℕ) (u : ℤ) (j : ℕ) : ℝ :=
  ∑ v ∈ W.D, W.b i u v * (- (v : ℝ)) ^ j

def row (i : ℕ) (u : ℤ) : Band :=
  W.D.image fun v : ℤ => (- (v : ℝ) + (- (u : ℝ)), part W.T (W.b i) u v)

def below (i k : ℕ) : Prop := ∀ t ∈ W.T, ∀ j < k, W.mu i t j = 0

def seen (i k : ℕ) : Prop := ∃ t ∈ W.T, W.mu i t k ≠ 0

def fits (s : Finset ℕ) (z : ℕ → ℝ) : Prop :=
  ∃ (r lo up : ℤ) (d : ℕ → ℤ) (Q : Finset ℤ) (Z : ℤ → ℤ → ℝ),
    (∀ i ∈ s, z i = ((r+d i:ℤ):ℝ)) ∧
    (∀ i ∈ s, ∀ u v, W.b i u v ≠ 0 → u ∈ W.T ∧ v ∈ W.D) ∧
    (∀ u ∈ W.T, r+u ∈ Ioc lo up) ∧
    (∀ i ∈ s, ∀ u ∈ W.T, ∀ v ∈ W.D, r+u+d i+v ∈ Q) ∧
    (∀ q, Z lo q = 0) ∧
    (∀ h ∈ Ioc lo up, ∀ q, Z h q = Z (h-1) (q-1) +
        ∑ i ∈ s, W.b i (h-r) (q-h-d i)) ∧
    (∀ u ∈ W.T, ∑ q ∈ Q, Z (r+u) q / (q:ℝ) = 0)

lemma move {i k j : ℕ} (low : W.below i k) (hj : j ≤ k) (u t : ℤ) (ht : t ∈ W.T) :
    ∑ v ∈ W.D, W.b i t v * (- (v : ℝ) + (- (u : ℝ)))^j = W.mu i t j := by
  simp_rw [add_pow, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_self j))]
  · simp [mu]
  intro l hl ne
  have h := low t ht l (by have := mem_range.mp hl; omega)
  unfold mu at h
  simp only [← mul_assoc, ← sum_mul, h, zero_mul]

lemma inj (i : ℕ) (u : ℤ) : Set.InjOn
    (fun v : ℤ => (- (v : ℝ) + (- (u : ℝ)), part W.T (W.b i) u v)) ↑W.D := by
  intro a _ b _ e
  have h := congrArg Prod.fst e
  simp only [neg_inj, add_left_inj, Int.cast_inj] at h
  exact h

lemma readMoment {i k j : ℕ} (low : W.below i k) (hj : j ≤ k) (u : ℤ) :
    moment (W.row i u) j = ∑ t ∈ W.T, if t ≤ u then W.mu i t j else 0 := by
  unfold moment row
  rw [sum_image (W.inj i u)]
  simp only [part, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  by_cases h : t ≤ u
  · simp only [if_pos h]
    exact W.move low hj u t ht
  simp [h]

lemma zero {i k j : ℕ} (h : W.below i k) (hj : j < k) (u : ℤ) :
    moment (W.row i u) j = 0 := by
  rw [W.readMoment h hj.le u]
  exact sum_eq_zero fun t ht => by simp [h t ht j hj]

lemma witness {i k : ℕ} (h : W.below i k) (nz : W.seen i k) :
    ∃ u ∈ W.T, moment (W.row i u) k ≠ 0 := by
  classical
  let s := W.T.filter fun t => W.mu i t k ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨t,ht,e⟩ := nz
    exact ⟨t,mem_filter.mpr ⟨ht,e⟩⟩
  let u := s.min' hs
  obtain ⟨ht,e⟩ := mem_filter.mp (show u ∈ s from min'_mem s hs)
  refine ⟨u,ht,?_⟩
  rw [W.readMoment h le_rfl u, sum_eq_single_of_mem u ht, if_pos le_rfl]
  · exact e
  intro t mt ne
  split
  · by_contra nt
    have : u ≤ t := min'_le s t (mem_filter.mpr ⟨mt,nt⟩)
    omega
  rfl

lemma project {s : Finset ℕ} {z : ℕ → ℝ} (hz : W.fits s z)
    {u : ℤ} (hu : u ∈ W.T) : ∑ i ∈ s, readBand (W.row i u) (z i) = 0 := by
  obtain ⟨r,lo,up,d,Q,Z,zval,supp,inside,mem,lower,recurs,proj⟩ := hz
  have h := mem_Ioc.mp (inside u hu)
  have total := BonsaiBlank.recover s (fun _ => r) d (fun _ => W.T) W.b Z lo up lower
    (fun i hi x v p => (supp i hi x v p).1)
    (fun _ _ t ht => (mem_Ioc.mp (inside t ht)).1) recurs (r+u) h.1.le h.2
  refine Eq.trans ?_ (proj u hu)
  simp_rw [total, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  unfold readBand BonsaiPathBand.weight row
  rw [sum_image (W.inj i u), zval i hi]
  let f : ℤ → ℤ := fun v => r+u+d i+v
  let g : ℤ → ℝ := fun q => part W.T (W.b i) (r+u-r) (q-(r+u)-d i) / (q : ℝ)
  have sub : W.D.image f ⊆ Q := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact mem i hi u hu v hv
  have vanish (q : ℤ) (_hq : q ∈ Q) (ne : q ∉ W.D.image f) : g q = 0 := by
    have no : q-(r+u)-d i ∉ W.D := fun e => ne (mem_image.mpr ⟨_,e,by unfold f; omega⟩)
    have out (t : ℤ) : W.b i t (q-(r+u)-d i) = 0 := by
      by_contra n
      exact no (supp i hi t _ n).2
    simp [g,part,out]
  have injf : Set.InjOn f ↑W.D := fun _ _ _ _ e => add_left_cancel e
  refine Eq.trans ?_ (sum_subset sub vanish : (∑ q ∈ W.D.image f, g q) = ∑ q ∈ Q, g q)
  rw [sum_image injf]
  refine sum_congr rfl fun v _ => ?_
  unfold g f
  simp only [pow_zero, mul_one, show r+u-r=u by omega, show r+u+d i+v-(r+u)-d i=v by omega]
  push_cast
  congr 1
  ring

end Strip
end
end BonsaiTrack



set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiTrack
open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiWindow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def entry (p : Plane) (h x : ℤ) : ℝ :=
  if 0 ≤ x then (((p.coeff h.toNat).coeff x.toNat : ℤ) : ℝ) else 0

def impulse (n : ℕ) (p : Plane) (h q : ℤ) : ℝ :=
  - entry p h (n-q+1)

lemma pass (p : Plane) (h x : ℤ) (hh : 0 < h) :
    entry p h x = entry p (h-1) (x+1) + -entry (BonsaiLeaf.delta * p) h (x+1) := by
  have eh : h.toNat = (h-1).toNat+1 := by omega
  have e : ((BonsaiLeaf.delta * p).coeff h.toNat) =
      p.coeff (h-1).toNat - X * p.coeff h.toNat := by
    rw [BonsaiLeaf.delta,sub_mul,coeff_sub,coeff_C_mul,eh,coeff_X_mul]
  unfold entry
  rw [e]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, if_pos (by omega : 0 ≤ x+1), if_pos (by omega : 0 ≤ x+1),
      show (x+1).toNat = x.toNat+1 by omega, coeff_sub, coeff_X_mul, Int.cast_sub]
    ring
  rw [if_neg hx]
  by_cases z : 0 ≤ x+1
  · rw [if_pos z,if_pos z,show (x+1).toNat = 0 by omega,coeff_sub,coeff_X_mul_zero]
    simp
  simp [z]

variable {n m L : ℕ} {A B : Fin n → Fin n → Prop}

lemma passHook (h q : ℤ) (hh : 0 < h) :
    entry (formDiff A B) h (n-q) =
    entry (formDiff A B) (h-1) (n-(q-1)) +
       impulse n (BonsaiLong.data A univ - BonsaiLong.data B univ) h q := by
  have e : BonsaiLong.data A univ - BonsaiLong.data B univ = BonsaiLeaf.delta * formDiff A B := by
    rw [BonsaiLong.data,BonsaiLong.data,formDiff,mul_sub,mul_sub]
  rw [e,impulse,show (n:ℤ)-(q-1) = n-q+1 by omega]
  exact pass _ _ _ hh

def columns (n : ℕ) := (range (n+1)).image fun j : ℕ => (n:ℤ) - j

lemma scalar (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (eq : ∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k)
    (h : ℤ) (hh : (m:ℤ) < h) (Q : Finset ℤ) (sub : columns n ⊆ Q) :
    ∑ q ∈ Q, entry (formDiff A B) h (n-q) / (q:ℝ) = 0 := by
  rw [← sum_subset sub]
  · unfold columns
    have inj : Set.InjOn (fun j : ℕ => (n:ℤ)-j) ↑(range (n+1)) := by
      intro a _ b _ e
      dsimp at e
      omega
    rw [sum_image inj]
    have raw := BonsaiDeep.hookWeight ha hb h.toNat fun k hk => eq k (by omega)
    have sc : ∑ j ∈ range (n+1), (((formDiff A B).coeff h.toNat).coeff j : ℝ) /
        ((n : ℝ) - j) = 0 := by
      simpa using (congrArg (fun x : ℚ => (x : ℝ)) raw)
    refine Eq.trans ?_ sc
    refine sum_congr rfl fun j hj => ?_
    rw [show (n:ℤ)-(n-j) = j by omega]
    simp [entry]
  intro q _ hq
  unfold entry
  split
  · have high : n ≤ ((n : ℤ)-q).toNat := by
      by_contra! small
      exact hq (mem_image.mpr ⟨((n:ℤ)-q).toNat,mem_range.mpr (by omega),by omega⟩)
    rw [BonsaiDeep.hookOutside ha hb (.inl high),Int.cast_zero,zero_div]
  simp

lemma fromHooks (L : ℕ) :
    ∃ C : ℕ, ∀ {n m : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      (tips A univ).card ≤ L → (tips B univ).card ≤ L →
      (∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
      ∀ (W : Strip) (s : Finset ℕ) (z : ℕ → ℤ) (r up : ℤ) (p : ℕ),
      m+C ≤ p → p ≤ n+1 →
      (∀ i ∈ s, ∀ u v, W.b i u v ≠ 0 → u ∈ W.T ∧ v ∈ W.D) →
      (∀ u ∈ W.T, r+u ∈ Ioc (p:ℤ) up) →
      (∀ h ∈ Ioc ((p:ℤ)-C) up, ∀ q, impulse n (BonsaiLong.data A univ - BonsaiLong.data B univ) h q =
        ∑ i ∈ s, W.b i (h-r) (q-h-(z i-r))) →
      W.fits s (fun i => (z i:ℝ)) := by
  obtain ⟨C,_,quiet⟩ := bonsai_hook_quiet_intervals L 1 (by decide)
  refine ⟨C,?_⟩
  intro n m A B ha hb la lb eq W s z r up p hp pn supp inside seen
  obtain ⟨_,lo,l1,l2,l3,blank⟩ := quiet ha hb la lb eq p hp pn
  let ext := s.biUnion fun i => W.T.biUnion fun u => W.D.image fun v => r+u+(z i-r)+v
  let Q := columns n ∪ ext
  refine ⟨r,lo,up,fun i => z i-r,Q,fun h q => entry (formDiff A B) h (n-q),
    ?_,supp,?_,?_,?_,?_,?_⟩
  · intro i _
    rw [show r+(z i-r) = z i by omega]
  · intro u hu
    obtain ⟨a,b⟩ := mem_Ioc.mp (inside u hu)
    exact mem_Ioc.mpr ⟨by omega,b⟩
  · intro i hi u hu v hv
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,hv,rfl⟩⟩⟩)
  · intro q
    simp [entry,blank lo le_rfl (by omega)]
  · intro h hh q
    obtain ⟨a,b⟩ := mem_Ioc.mp hh
    dsimp only
    rw [passHook h q (by omega),seen h (mem_Ioc.mpr ⟨by omega,b⟩) q]
  intro u hu
  have := (mem_Ioc.mp (inside u hu)).1
  exact scalar ha hb eq (r+u) (by omega) Q subset_union_left

end
end BonsaiTrack

open BonsaiTrack BonsaiPathBand Filter Topology Finset in
theorem bonsai_spine_two_row_test (x y : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    (r : ℝ) (rat : Tendsto (fun i => x i / y i) atTop (𝓝 r))
    (U : Strip) (k : ℕ) (v₀ : U.below 0 k) (v₁ : U.below 1 k)
    (seen : U.seen 0 k ∨ U.seen 1 k)
    (head : ∀ᶠ n in atTop, U.fits {0,1} (fun i => if i=0 then x n else y n))
    (V : Strip) (a : ℕ) (base : V.below 0 a) (lead : V.seen 0 a)
    (z : ℕ → ℕ → ℝ) (s : Finset ℕ) (pos : 0 ∉ s)
    (higher : ∀ i ∈ s, V.below i (a+1))
    (up : ∀ p ∈ s, Tendsto (z p) atTop atTop)
    (rp : ∀ p ∈ s, ∃ t : ℝ, Tendsto (fun i => (y i-x i) / z p i) atTop (𝓝 t))
    (tail : r ≠ 1 → ∀ᶠ n in atTop, V.fits (insert 0 s) (fun i => if i=0 then y n else z i n)) :
    False := by
  have top : ∃ u ∈ U.T, moment (U.row 0 u) k ≠ 0 ∨ moment (U.row 1 u) k ≠ 0 := by
    rcases seen with h|h
    · obtain ⟨u,hu,m⟩ := U.witness v₀ h
      exact ⟨u,hu,.inl m⟩
    obtain ⟨u,hu,m⟩ := U.witness v₁ h
    exact ⟨u,hu,.inr m⟩
  obtain ⟨u,hu,mu⟩ := top
  obtain ⟨v,hv,mv⟩ := V.witness base lead
  refine bonsai_spine_two_intervals x y hx hy sep r rat (U.row 0 u) (U.row 1 u) k
    (fun _ hj => U.zero v₀ hj u) (fun _ hj => U.zero v₁ hj u) mu ?_
    (V.row 0 v) a mv (fun _ hj => V.zero base hj v) (fun i => V.row i v) z s
    (fun i hi _ hj => V.zero (higher i hi) (Nat.lt_succ_of_le hj) v) up rp ?_
  · filter_upwards [head] with n hn
    simpa using U.project hn hu
  intro hr
  filter_upwards [tail hr] with n hn
  have f := V.project hn hv
  rw [sum_insert pos,if_pos rfl] at f
  refine Eq.trans ?_ f
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [if_neg (show i ≠ 0 by rintro rfl; exact pos hi)]

namespace BonsaiTrack
open Polynomial Finset BonsaiLeaf BonsaiLong
noncomputable section
set_option maxHeartbeats 1200000

def occurs (W : Strip) (s : Finset ℕ) (z : ℕ → ℤ)
    (n m c : ℕ) (P : Plane) : Prop :=
  ∃ (r up : ℤ) (p : ℕ), m+c ≤ p ∧ p ≤ n+1 ∧
    (∀ i ∈ s, ∀ u v, W.b i u v ≠ 0 → u ∈ W.T ∧ v ∈ W.D) ∧
    (∀ u ∈ W.T, r+u ∈ Ioc (p:ℤ) up) ∧
    (∀ h ∈ Ioc ((p:ℤ)-c) up, ∀ q, impulse n P h q =
      ∑ i ∈ s, W.b i (h-r) (q-h-(z i-r)))

def valid (L n m : ℕ) (A B : Fin n → Fin n → Prop) : Prop :=
  is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
  (tips A univ).card ≤ L ∧ (tips B univ).card ≤ L ∧
  ∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k

def collision (n : ℕ) (A B : Fin n → Fin n → Prop) :=
  BonsaiLong.data A univ - BonsaiLong.data B univ

end
end BonsaiTrack

open BonsaiTrack Filter Topology Finset in
theorem bonsai_spine_two_window_exclusion (L : ℕ) :
    ∃ c : ℕ, ∀ (n m : ℕ → ℕ) (A B : ∀ i, Fin (n i) → Fin (n i) → Prop),
    (∀ᶠ i in atTop, valid L (n i) (m i) (A i) (B i)) →
    ∀ (x y : ℕ → ℤ) (r : ℝ), Tendsto (fun i => (x i : ℝ)) atTop atTop →
    Tendsto (fun i => (y i : ℝ)) atTop atTop →
    Tendsto (fun i => (y i : ℝ) - x i) atTop atTop →
    Tendsto (fun i => (x i : ℝ) / y i) atTop (𝓝 r) →
    ∀ (U : Strip) (k : ℕ), U.below 0 k → U.below 1 k → (U.seen 0 k ∨ U.seen 1 k) →
    (∀ᶠ i in atTop, occurs U {0,1} (fun j => if j=0 then x i else y i)
      (n i) (m i) c (collision (n i) (A i) (B i))) →
    ∀ (V : Strip) (a : ℕ), V.below 0 a → V.seen 0 a →
    ∀ (z : ℕ → ℕ → ℤ) (s : Finset ℕ), 0 ∉ s → (∀ j ∈ s, V.below j (a+1)) →
    (∀ j ∈ s, Tendsto (fun i => (z j i : ℝ)) atTop atTop) →
    (∀ j ∈ s, ∃ t : ℝ, Tendsto (fun i => ((y i : ℝ)-x i) / z j i) atTop (𝓝 t)) →
    (r ≠ 1 → ∀ᶠ i in atTop, occurs V (insert 0 s) (fun j => if j=0 then y i else z j i)
        (n i) (m i) c (collision (n i) (A i) (B i))) →
    False := by
  obtain ⟨c,test⟩ := fromHooks L
  refine ⟨c,?_⟩
  intro n m A B hooks x y r hx hy sep rat U k f g nz first V a v w z s pos high up rp last
  have fit (i : ℕ) (ok : valid L (n i) (m i) (A i) (B i))
      (W : Strip) (S : Finset ℕ) (t : ℕ → ℤ)
      (hw : occurs W S t (n i) (m i) c (collision (n i) (A i) (B i))) :
      W.fits S (fun j => (t j:ℝ)) := by
    obtain ⟨ha,hb,la,lb,eq⟩ := ok
    obtain ⟨d,b,p,hp,pn,supp,inside,e⟩ := hw
    exact test ha hb la lb eq W S t d b p hp pn supp inside e
  refine bonsai_spine_two_row_test (fun i => x i) (fun i => y i) hx hy sep r rat U k f g nz ?_
    V a v w (fun j i => z j i) s pos high up rp ?_
  · filter_upwards [hooks,first] with i ok occ
    simpa only [Int.cast_ite] using
      fit i ok U {0,1} (fun j => if j=0 then x i else y i) occ
  intro hr
  filter_upwards [hooks,last hr] with i ok occ
  simpa only [Int.cast_ite] using
    fit i ok V (insert 0 s) (fun j => if j=0 then y i else z j i) occ
