import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1SpareTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourBlockingWalks
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_weighted_spare_balance

Topic: fair_division   Node: 6d20a7b83568

Provenance: helper lemma. OP-4560, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . New reduction for the campaign ef1_arbitrary_valuations_four_agents, using the comparison and rank lemmas from ef1_four_vacancy_layers and ef1_four_blocking_walks. The remaining issue is how to construct the distributions. Checked against the secretive formulation for monotone goods in https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf .

Fix n known agents with arbitrary real set valuations on m items. A seating matches them to distinct slots of a complete partition into n+1 slots, satisfies EF1 against all slots with one deletion total per comparison, and leaves a spare X. A shortening is a bundle itself or the result of deleting one item. Put B = n+2. For each bundle X independently choose p(X) = B raised to the power −(4d+1) with d a nonnegative integer at most floor(max(2^m−2,0)/2). On a seating choose, independently per occupied slot Y, either the vector e_X − e_Z for a shortening Z of Y, or p(X) times e_Z − e_Y for a shortening Z of X. Sum these vectors over the occupied slots. The coordinates are indexed by bundles. Then every additional real set valuation admits a seating on which the last agent passes EF1 from the spare if and only if for every allowed p the convex hull of these sums contains zero. For k ranks the sufficient direction only needs d up to floor(max(k−2,0)/2), giving a single test for up to three levels.
-/

namespace EfBalance
open EfVacant EfReserve Finset
variable {n m : ℕ}

abbrev Reply (m : ℕ) := Bool × Bag m

/-- With true, shorten the spare. With false, shorten the rival. -/
def Legal (X Y : Bag m) (r : Reply m) : Prop :=
  if r.1 then Short r.2 X else Short r.2 Y

def unitVec (X : Bag m) : Bag m → ℝ := fun Z => if Z = X then 1 else 0

def stepVec (p : Bag m → ℝ) (X Y : Bag m) (r : Reply m) : Bag m → ℝ :=
  if r.1 then p X • (unitVec r.2 - unitVec Y) else unitVec X - unitVec r.2

/-- Choose a legal response independently at each occupied slot. -/
def moves (v : Fin n → Bag m → ℝ) (p : Bag m → ℝ) : Set (Bag m → ℝ) :=
  {z | ∃ (A : Seat n → Bag m) (s : Seat n) (r : Seat n → Reply m),
    Full A ∧ Seats v A s ∧ (∀ j, j ≠ s → Legal (A s) (A j) (r j)) ∧
    (∑ j ∈ univ.erase s, stepVec p (A s) (A j) (r j)) = z}

def Balanced (v : Fin n → Bag m → ℝ) (p : Bag m → ℝ) : Prop :=
  (0 : Bag m → ℝ) ∈ convexHull ℝ (moves v p)

def Palette (n k : ℕ) (p : Bag m → ℝ) : Prop :=
  ∀ X, ∃ d : ℕ, d ≤ (k - 2) / 2 ∧ p X = (((n : ℝ) + 2)^(4*d+1))⁻¹

lemma finite_moves (v : Fin n → Bag m → ℝ) (p : Bag m → ℝ) :
    (moves v p).Finite := by
  let f : (Seat n → Bag m) × Seat n × (Seat n → Reply m) → (Bag m → ℝ) :=
    fun t => ∑ j ∈ univ.erase t.2.1,
      stepVec p (t.1 t.2.1) (t.1 j) (t.2.2 j)
  apply (Set.finite_range f).subset
  rintro z ⟨A,s,r,_,_,_,e⟩
  exact ⟨(A,s,r),e⟩

lemma apart_seat {A : Seat n → Bag m} {s j} (ha : Full A) (ne : j ≠ s) :
    Disjoint (A s) (A j) :=
  disjoint_left.mpr fun _ h => away ha (Ne.symm ne) h

lemma possible_reply {X Y : Bag m} (h : Disjoint X Y)
    (f : (Bag m → ℝ) →ₗ[ℝ] ℝ) {p : Bag m → ℝ} (hp : 0 < p X)
    (pass : Test (fun Z => f (unitVec Z)) X Y) :
    ∃ r, Legal X Y r ∧ 0 ≤ f (stepVec p X Y r) := by
  rcases (test_iff h).mp pass with ⟨B,s,b⟩|⟨B,s,b⟩
  · refine ⟨(false,B),s,?_⟩
    simpa [stepVec] using sub_nonneg.mpr b
  refine ⟨(true,B),s,?_⟩
  simpa [stepVec] using mul_nonneg hp.le (sub_nonneg.mpr b)

lemma necessary {v : Fin n → Bag m → ℝ} {p : Bag m → ℝ}
    (solve : ∀ w, ∃ A s, Wins v w A s) (hp : ∀ X, 0 < p X) : Balanced v p := by
  classical
  by_contra bad
  obtain ⟨f,t,neg,low⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (moves v p))
    ((finite_moves v p).isCompact_convexHull ℝ).isClosed bad
  rw [map_zero] at low
  obtain ⟨A,s,ha,hs,h⟩ := solve (fun Z => f (unitVec Z))
  have choices (j : Seat n) : ∃ r, j ≠ s →
      Legal (A s) (A j) r ∧ 0 ≤ f (stepVec p (A s) (A j) r) := by
    by_cases e : j = s
    · exact ⟨(false,A j),fun hj => (hj e).elim⟩
    obtain ⟨r,hr,hf⟩ := possible_reply (apart_seat ha e) f.toLinearMap (hp _) (h j)
    exact ⟨r,fun _ => ⟨hr,hf⟩⟩
  choose r good using choices
  let z := ∑ j ∈ univ.erase s, stepVec p (A s) (A j) (r j)
  have hz : z ∈ moves v p := ⟨A,s,r,ha,hs,fun j ne => (good j ne).1,rfl⟩
  have hn : 0 ≤ f z := by
    unfold z
    rw [map_sum]
    exact sum_nonneg fun j hj => (good j (mem_erase.mp hj).1).2
  exact hn.not_gt ((neg z (subset_convexHull ℝ _ hz)).trans low)

def price (u : Bag m → ℝ) : (Bag m → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ X, u X * z X
  map_add' := by intro a b; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro c a
    simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma price_unit (u : Bag m → ℝ) (X : Bag m) :
    price u (unitVec X) = u X := by
  simp [price,unitVec]

lemma take_move {v : Fin n → Bag m → ℝ} {p : Bag m → ℝ}
    (bal : Balanced v p) (u : Bag m → ℝ) :
    ∃ (A : Seat n → Bag m) (s : Seat n) (r : Seat n → Reply m),
      Full A ∧ Seats v A s ∧ (∀ j, j ≠ s → Legal (A s) (A j) (r j)) ∧
      0 ≤ ∑ j ∈ univ.erase s, price u (stepVec p (A s) (A j) (r j)) := by
  have event : ∃ z ∈ moves v p, 0 ≤ price u z := by
    by_contra! no
    have sub : moves v p ⊆ {z | price u z < 0} := fun z hz => no z hz
    have h : price u 0 < 0 :=
      convexHull_min sub (convex_halfSpace_lt (price u).isLinear 0) bal
    simp at h
  obtain ⟨z,⟨A,s,r,ha,hs,hg,rfl⟩,hz⟩ := event
  rw [map_sum] at hz
  exact ⟨A,s,r,ha,hs,hg,hz⟩

end EfBalance


namespace EfBalance
open EfVacant EfReserve Finset
variable {n m k : ℕ}

lemma row_negative (s b : Seat n) (ne : b ≠ s) (g : Seat n → ℝ) {u : ℝ}
    (pos : 0 < u) (ub : ∀ j, j ≠ s → g j ≤ u)
    (loss : g b ≤ u - (n + 2 : ℝ) * u) :
    (∑ j ∈ univ.erase s, g j) < 0 := by
  let J := univ.erase s
  have bj : b ∈ J := mem_erase.mpr ⟨ne,mem_univ _⟩
  have size : J.card = n := by simp [J,Seat]
  have aux : ∑ j ∈ J.erase b, g j ≤ (n : ℝ) * u := by
    calc
      _ ≤ ∑ _j ∈ J.erase b, u :=
        sum_le_sum fun j hj => ub j (mem_erase.mp (mem_of_mem_erase hj)).1
      _ ≤ ∑ _j ∈ J, u :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => pos.le
      _ = _ := by simp [size]
  rw [← sum_erase_add _ _ bj]
  linarith

/-- The base exceeds the number of rivals. Choose the inverse power
using only the rank gain available from shortening the spare. -/
lemma suffice_ranks {v : Fin n → Bag m → ℝ}
    (bal : ∀ p, Palette n k p → Balanced v p) (w : Bag m → Fin k) :
    ∃ A s, Full A ∧ Seats v A s ∧ ∀ j, Test w (A s) (A j) := by
  classical
  let b : ℝ := (n : ℝ) + 2
  have hb : 1 ≤ b := by unfold b; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  let u (X : Bag m) := b ^ (2 * (w X).val)
  have pos (X) : 0 < u X := pow_pos hb0 _
  have step {X Y} (lt : w X < w Y) : b * (b * u X) ≤ u Y := by
    unfold u
    rw [← pow_succ', ← pow_succ']
    apply pow_le_pow_right₀ hb
    omega
  have best (X : Bag m) : ∃ Z, Short Z X ∧ ∀ T, Short T X → w T ≤ w Z := by
    let D := univ.filter fun T => Short T X
    have hn : D.Nonempty := ⟨X,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    obtain ⟨Z,hz,all⟩ := exists_max_image D w hn
    exact ⟨Z,(mem_filter.mp hz).2,fun T ht => all T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose H sh top using best
  let d (X : Bag m) := min (((w (H X)).val - (w X).val) / 2) ((k - 2) / 2)
  let p (X : Bag m) := (b ^ (4 * d X + 1))⁻¹
  have palette : Palette n k p := fun X => ⟨d X,min_le_right _ _,rfl⟩
  obtain ⟨A,s,r,ha,hs,legal,avg⟩ := take_move (bal p palette) u
  refine ⟨A,s,ha,hs,?_⟩
  by_contra! failed
  obtain ⟨j,bad⟩ := failed
  have js : j ≠ s := by rintro rfl; exact bad (Or.inl le_rfl)
  let X := A s
  have hi (T) (ht : Short T X) : w T < w (A j) :=
    lt_of_not_ge fun le => bad ((test_iff (apart_seat ha js)).mpr (.inr ⟨T,ht,le⟩))
  have lo (T) (ht : Short T (A j)) : w X < w T :=
    lt_of_not_ge fun le => bad ((test_iff (apart_seat ha js)).mpr (.inl ⟨T,ht,le⟩))
  have top_lt := hi _ (sh X)
  have inc : (w X).val ≤ (w (H X)).val := top X X (.inl rfl)
  have powpos : 0 < b ^ (4 * d X + 1) := pow_pos hb0 _
  have pp : 0 < p X := inv_pos.mpr powpos
  let t := max (u X) (p X * u (H X))
  have raw : u X ≤ t := le_max_left _ _
  have own : p X * u (H X) ≤ t := le_max_right _ _
  have rbound : t ≤ b * u X := by
    refine max_le (le_mul_of_one_le_left (pos X).le hb) ?_
    rw [show p X = (b ^ (4*d X+1))⁻¹ from rfl, inv_mul_le_iff₀ powpos]
    unfold u
    rw [← pow_succ',← pow_add]
    apply pow_le_pow_right₀ hb
    unfold d
    omega
  have obound : t ≤ b * (p X * u (H X)) := by
    refine max_le ?_ (le_mul_of_one_le_left (mul_nonneg pp.le (pos _).le) hb)
    rw [mul_left_comm,show p X = (b ^ (4*d X+1))⁻¹ from rfl, le_inv_mul_iff₀ powpos]
    unfold u
    rw [← pow_succ',← pow_add]
    apply pow_le_pow_right₀ hb
    unfold d
    omega
  have bound (T) (ht : Short T X) : p X * u T ≤ t := by
    have ht' : (w T).val ≤ (w (H X)).val := top X T ht
    have h : u T ≤ u (H X) := pow_le_pow_right₀ hb (Nat.mul_le_mul_left 2 ht')
    exact (mul_le_mul_of_nonneg_left h pp.le).trans own
  apply avg.not_gt
  refine row_negative s j js _ ((pos X).trans_le raw) ?_ ?_
  · intro i ne
    have hr : Legal X (A i) (r i) := legal i ne
    change price u (stepVec p X (A i) (r i)) ≤ t
    cases e : (r i).1 <;> simp [Legal,stepVec,e] at hr ⊢
    · linarith only [raw,pos (r i).2]
    rw [mul_sub]
    exact (sub_le_self _ (mul_nonneg pp.le (pos _).le)).trans (bound _ hr)
  have hr : Legal X (A j) (r j) := legal j js
  change price u (stepVec p X (A j) (r j)) ≤ t - b * t
  cases e : (r j).1 <;> simp [Legal,stepVec,e] at hr ⊢
  · have lb := (mul_le_mul_of_nonneg_left rbound hb0.le).trans (step (lo _ hr))
    linarith only [lb,raw]
  rw [mul_sub]
  apply sub_le_sub (bound _ hr)
  calc
    b * t ≤ b * (b * (p X * u (H X))) := mul_le_mul_of_nonneg_left obound hb0.le
    _ = p X * (b * (b * u (H X))) := by ring
    _ ≤ p X * u (A j) := mul_le_mul_of_nonneg_left (step top_lt) pp.le

end EfBalance

open EfBalance EfVacant EfReserve in
theorem ef1_weighted_spare_balance {m n : ℕ} (v : Fin n → Bag m → ℝ) :
    (∀ w, ∃ A s, Wins v w A s) ↔
    (∀ p, Palette n (2^m) p → Balanced v p) := by
  constructor
  · intro solve p hp
    apply necessary solve
    intro X
    obtain ⟨d,_,eq⟩ := hp X
    rw [eq]
    positivity
  intro all w
  obtain ⟨r,order⟩ := rank_function w
  obtain ⟨A,s,hf,hs,pass⟩ := suffice_ranks all r
  refine ⟨A,s,hf,hs,fun j => ?_⟩
  rcases pass j with h|⟨g,hg,h⟩
  · exact Or.inl ((order _ _).mp h)
  exact Or.inr ⟨g,hg,(order _ _).mp h⟩
