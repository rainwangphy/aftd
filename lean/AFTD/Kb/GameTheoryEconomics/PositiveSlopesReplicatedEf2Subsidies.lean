import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NearlyAdditiveEfcEnvyFreeable

/-!
# positive_slopes_replicated_ef2_subsidies

Topic: fair_division   Node: e048f65766d1

Provenance: original. Related work: OP-4563, IN-3118. Replication route for the submodular obstruction in arXiv:2610.14994 Theorem 5.1, experiments 82099 and 93010. Uses the permutation estimate from nearly_additive_efc_envy_freeable and finite stability of strict comparisons.

Let n be a positive number of agents and d any natural number of types. For each agent let V_i be a function from real d-vectors to reals with strictly positive weights w_it. At u=(1/n,...,1/n) suppose for every real vector x that k times (V_i(u+x/k) minus V_i(u)) converges to the sum of w_it x_t as natural k tends to infinity. Let c be a natural number at least two, or at least one if for every agent the map taking x to the sum of w_it x_t is injective on natural count vectors with every coordinate less than n. For all sufficiently large natural k there exist natural bundle counts B_it summing over i to k for each t, each between floor(k/n) and floor(k/n)+(k mod n) inclusive, and nonnegative real payments p_i. Every i weakly prefers V_i(B_i/k)+p_i to V_i(B_j/k)+p_j for every j. For every ordered pair i,j there is a natural vector R at most B_j coordinatewise with sum at most c such that V_i((B_j-R)/k) is at most V_i(B_i/k).
-/

namespace EfcRound
open Finset
open scoped Classical

def cnt {d r : ℕ} (S : Finset (Fin d × Fin r)) (t : Fin d) :=
  (S.filter (fun g => g.1 = t)).card

lemma countSum {d r : ℕ} (S : Finset (Fin d × Fin r)) :
    ∑ t, cnt S t = S.card := by
  exact (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)).symm

lemma countPart {n d r : ℕ} (B : Fin n → Finset (Fin d × Fin r))
    (own : ∀ g, ∃! i, g ∈ B i) (t : Fin d) :
    ∑ i, cnt (B i) t = r := by
  let F := fun i => (B i).filter (fun g => g.1 = t)
  have apart : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F := by
    intro i _ j _ ne
    change Disjoint (F i) (F j)
    refine disjoint_left.mpr ?_
    intro g hi hj
    exact ne ((own g).unique (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  have all : univ.biUnion F = ({t} : Finset (Fin d)) ×ˢ (univ : Finset (Fin r)) := by
    ext g
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2, mem_univ _⟩
    · intro h
      obtain ⟨i, hi, _⟩ := own g
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
        ⟨hi, mem_singleton.mp (mem_product.mp h).1⟩⟩
  change ∑ i, (F i).card = r
  rw [← card_biUnion apart, all,
    card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]

lemma countSub {d r : ℕ} {R S : Finset (Fin d × Fin r)}
    (h : R ⊆ S) (t : Fin d) : cnt (S \ R) t + cnt R t = cnt S t := by
  have eq : (S \ R).filter (fun g => g.1 = t) =
      S.filter (fun g => g.1 = t) \ R.filter (fun g => g.1 = t) := by
    ext g
    simp only [mem_filter, mem_sdiff]
    tauto
  unfold cnt
  rw [eq]
  apply card_sdiff_add_card_eq_card
  intro g hg
  exact mem_filter.mpr ⟨h (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩

lemma countWeight {d r : ℕ} (w : Fin d → ℝ) (S : Finset (Fin d × Fin r)) :
    (∑ g ∈ S, w g.1) = ∑ t, w t * (cnt S t : ℝ) := by
  rw [← sum_fiberwise S Prod.fst (fun g => w g.1)]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ g ∈ S with g.1 = t, w t := by
      apply sum_congr rfl
      intro g hg
      exact congrArg w (mem_filter.mp hg).2
    _ = _ := by simp only [cnt, sum_const, nsmul_eq_mul, mul_comm]

end EfcRound

namespace EfcRound
open Finset Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {n d r : ℕ} {α : Type*}

/- On a finite set all strict comparisons at the limit hold simultaneously
along the tail. Use this for comparisons of bundles and total welfare. -/
lemma strictTail {ι : Type*} [Finite ι] (f : ℕ → ι → ℝ) (a : ι → ℝ)
    (lim : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (a i))) :
    ∀ᶠ k in atTop, ∀ i j, a i < a j → f k i < f k j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : a i < a j
  · filter_upwards [Tendsto.eventually_lt (lim i) (lim j) h] with k hk
    exact fun _ => hk
  exact Eventually.of_forall fun _ bad => (h bad).elim

lemma stable [Fintype α] [DecidableEq α] (hn : 0 < n)
    (w : Fin n → α → ℝ) (hw : ∀ i g, 0 < w i g)
    (f : ℕ → Fin n → Finset α → ℝ)
    (lim : ∀ i S, Tendsto (fun k => f k i S) atTop (𝓝 (wt w i S))) (c : ℕ)
    (ties : 2 ≤ c ∨ (1 ≤ c ∧ ∀ i S T, wt w i S = wt w i T → ∀ k, f k i S = f k i T)) :
    ∀ᶠ k in atTop, ∃ (B : Fin n → Finset α) (p : Fin n → ℝ), (∀ g, ∃! i, g ∈ B i) ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i j, f k i (B j) + p j ≤ f k i (B i) + p i) ∧
      ∀ i j, ∃ R ⊆ B j, R.card ≤ c ∧ f k i (B j \ R) ≤ f k i (B i) := by
  obtain ⟨B,_,own,hB⟩ := rounds hn w hw univ
  have ordin : ∀ᶠ k in atTop, ∀ i S T, wt w i S < wt w i T → f k i S < f k i T :=
    eventually_all.mpr fun i => strictTail (fun k => f k i) _ (lim i)
  have sums := strictTail (fun k (C : Fin n → Finset α) => ∑ i, f k i (C i))
    (fun C => ∑ i, wt w i (C i)) (fun C => tendsto_finsetSum univ fun i _ => lim i (C i))
  filter_upwards [ordin,sums] with k ord total
  obtain ⟨σ,p,hp,paid⟩ := prices B (f k)
  have opt : loss w B σ ≤ 0 := by
    rw [loss,sum_sub_distrib,sub_nonpos]
    by_contra! h
    have lt := total (fun i => B (σ i)) B h
    have rev := sum_le_sum (s := univ) fun j _ => paid j (σ.symm j)
    simp only [σ.apply_symm_apply,sum_add_distrib,Equiv.sum_comp σ.symm p] at rev
    exact lt.not_ge (le_of_add_le_add_right rev)
  refine ⟨fun i => B (σ i),p,?_,hp,paid,?_⟩
  · intro g
    obtain ⟨k',hk,uk⟩ := own g (mem_univ _)
    refine ⟨σ.symm k',by simpa using hk,fun i hi => ?_⟩
    exact σ.injective ((uk _ hi).trans (σ.apply_symm_apply k').symm)
  intro i j
  obtain ⟨R,hr,hc,trim⟩ := (hB σ).2 i j
  have le := trim.trans (add_le_of_nonpos_right opt)
  rcases ties with two | ⟨one,eq⟩
  · rcases (B (σ j) \ R).eq_empty_or_nonempty with e|⟨x,hx⟩
    · refine ⟨R,hr,by omega,?_⟩
      rw [e]
      rcases (B (σ i)).eq_empty_or_nonempty with h|⟨g,hg⟩
      · simp only [h,le_refl]
      refine (ord i _ _ ?_).le
      simp only [wt,sum_empty]
      exact sum_pos (fun g _ => hw i g) ⟨g,hg⟩
    refine ⟨insert x R,insert_subset (mem_sdiff.mp hx).1 hr,
      (card_insert_le _ _).trans (by omega),?_⟩
    rw [sdiff_insert]
    apply le_of_lt
    apply ord
    refine lt_of_lt_of_le ?_ le
    unfold wt
    exact lt_of_lt_of_eq (lt_add_of_pos_right _ (hw i x))
      (sum_erase_add _ (w i) hx)
  refine ⟨R,hr,hc.trans one,?_⟩
  rcases le.eq_or_lt with e|l
  · exact (eq i _ _ e k).le
  exact (ord i _ _ l).le

def offset (n r : ℕ) (w : Fin d → ℝ) := ∑ t, w t * ((r:ℝ) / n)

def test (V : Fin n → (Fin d → ℝ) → ℝ) (w : Fin n → Fin d → ℝ)
    (k : ℕ) (i : Fin n) (S : Finset (Fin d × Fin r)) :=
  (k:ℝ) * (V i (fun t => 1 / (n:ℝ) + ((cnt S t:ℝ) - (r:ℝ) / n) / (k:ℝ)) -
    V i (fun _ => 1 / (n:ℝ))) + offset n r (w i)

def extendCounts (n k : ℕ) (S : Finset (Fin d × Fin r)) (t : Fin d) : ℕ :=
  k / n + cnt S t

lemma test_eq (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hr : r = k % n)
    (V : Fin n → (Fin d → ℝ) → ℝ) (w : Fin n → Fin d → ℝ)
    (i : Fin n) (S : Finset (Fin d × Fin r)) :
    test V w k i S = (k:ℝ) * (V i (fun t => (extendCounts n k S t : ℝ) / (k:ℝ)) -
      V i (fun _ => 1 / (n:ℝ))) + offset n r (w i) := by
  have h : (r:ℝ) + n * ((k / n : ℕ) : ℝ) = k := by
    exact_mod_cast (show r + n * (k / n) = k by rw [hr,Nat.mod_add_div])
  have ep : (fun t => 1 / (n:ℝ) + ((cnt S t:ℝ) - (r:ℝ) / n) / (k:ℝ)) =
      (fun t => (extendCounts n k S t : ℝ) / (k:ℝ)) := by
    funext t
    unfold extendCounts
    rw [Nat.cast_add]
    have h1 : (n:ℝ) ≠ 0 := by positivity
    have h2 : (k:ℝ) ≠ 0 := by positivity
    field_simp
    linarith only [h]
  unfold test
  rw [ep]

lemma approx_test (V : Fin n → (Fin d → ℝ) → ℝ) (w : Fin n → Fin d → ℝ)
    (der : ∀ i (x : Fin d → ℝ), Tendsto (fun k : ℕ => (k:ℝ) *
      (V i (fun t => 1 / (n:ℝ) + x t / (k:ℝ)) - V i (fun _ => 1 / (n:ℝ))))
      atTop (𝓝 (∑ t, w i t * x t))) (i : Fin n) (S : Finset (Fin d × Fin r)) :
    Tendsto (fun k => test V w k i S) atTop (𝓝 (wt (fun j g => w j g.1) i S)) := by
  have h := (der i (fun t => (cnt S t : ℝ) - (r:ℝ) / n)).add_const (offset n r (w i))
  unfold wt
  rw [countWeight]
  simp only [mul_sub,sum_sub_distrib,offset,sub_add_cancel] at h
  simpa only [test,mul_sub,offset] using h


lemma countBound (S : Finset (Fin d × Fin r)) (t : Fin d) : cnt S t ≤ r := by
  have h : S.filter (fun g => g.1 = t) ⊆ ({t} : Finset (Fin d)) ×ˢ (univ : Finset (Fin r)) := by
    intro g hg
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hg).2,mem_univ _⟩
  simpa [cnt] using card_le_card h

lemma testTie (hr : r < n) (V : Fin n → (Fin d → ℝ) → ℝ) (w : Fin n → Fin d → ℝ)
    (sep : ∀ i (x y : Fin d → ℕ), (∀ t, x t < n) → (∀ t, y t < n) →
      (∑ t, w i t * (x t:ℝ)) = (∑ t, w i t * (y t:ℝ)) → x = y)
    (i : Fin n) (S T : Finset (Fin d × Fin r))
    (h : wt (fun j g => w j g.1) i S = wt (fun j g => w j g.1) i T) (k : ℕ) :
    test V w k i S = test V w k i T := by
  unfold wt at h
  rw [countWeight,countWeight] at h
  have e := sep i (cnt S) (cnt T) (fun t => (countBound S t).trans_lt hr)
    (fun t => (countBound T t).trans_lt hr) h
  unfold test
  rw [e]

end
end EfcRound

open EfcRound

open Filter Topology in
theorem positive_slopes_replicated_ef2_subsidies {n d : ℕ} (hn : 0 < n)
    (V : Fin n → (Fin d → ℝ) → ℝ) (w : Fin n → Fin d → ℝ) (hw : ∀ i t, 0 < w i t)
    (der : ∀ i (x : Fin d → ℝ), Tendsto (fun k : ℕ => (k:ℝ) *
      (V i (fun t => 1 / (n:ℝ) + x t / (k:ℝ)) - V i (fun _ => 1 / (n:ℝ))))
      atTop (𝓝 (∑ t, w i t * x t))) (c : ℕ)
    (budget : 2 ≤ c ∨ (1 ≤ c ∧ ∀ i (x y : Fin d → ℕ), (∀ t, x t < n) → (∀ t, y t < n) →
      (∑ t, w i t * (x t:ℝ)) = (∑ t, w i t * (y t:ℝ)) → x = y)) :
    ∀ᶠ k : ℕ in atTop, ∃ (B : Fin n → Fin d → ℕ) (p : Fin n → ℝ),
      (∀ t, (∑ i, B i t) = k) ∧ (∀ i t, k / n ≤ B i t ∧ B i t ≤ k / n + k % n) ∧
      (∀ i, 0 ≤ p i) ∧
      (∀ i j, V i (fun t => (B j t : ℝ) / (k:ℝ)) + p j ≤
        V i (fun t => (B i t : ℝ) / (k:ℝ)) + p i) ∧
      ∀ i j, ∃ R : Fin d → ℕ, (∀ t, R t ≤ B j t) ∧ (∑ t, R t) ≤ c ∧
        V i (fun t => ((B j t - R t : ℕ):ℝ) / (k:ℝ)) ≤ V i (fun t => (B i t : ℝ) / (k:ℝ)) := by
  have tails : ∀ᶠ k : ℕ in atTop, ∀ r : Fin n,
      ∃ (B : Fin n → Finset (Fin d × Fin r.val)) (p : Fin n → ℝ), (∀ g, ∃! i, g ∈ B i) ∧
        (∀ i, 0 ≤ p i) ∧ (∀ i j, test V w k i (B j) + p j ≤ test V w k i (B i) + p i) ∧
        ∀ i j, ∃ R ⊆ B j, R.card ≤ c ∧ test V w k i (B j \ R) ≤ test V w k i (B i) := by
    refine eventually_all.mpr fun r => stable hn
      (fun i (g : Fin d × Fin r.val) => w i g.1) (fun i g => hw i g.1)
      (test V w) (approx_test V w der) c ?_
    exact budget.imp_right fun h => ⟨h.1,testTie r.isLt V w h.2⟩
  filter_upwards [tails,eventually_gt_atTop 0] with k tail hk
  obtain ⟨B,p,own,hp,paid,fair⟩ := tail ⟨k%n,Nat.mod_lt k hn⟩
  have pos : 0 < (k:ℝ) := by positivity
  refine ⟨fun i => extendCounts n k (B i),fun i => p i / (k:ℝ),?_,?_,
    fun i => div_nonneg (hp i) pos.le,?_,?_⟩
  · intro t
    simp only [extendCounts,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,countPart B own t]
    exact Nat.div_add_mod k n
  · intro i t
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (countBound (B i) t) _⟩
  · intro i j
    have h := paid i j
    rw [test_eq hn hk rfl,test_eq hn hk rfl] at h
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_add,mul_add,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
    linarith only [h]
  intro i j
  obtain ⟨R,hr,hc,h⟩ := fair i j
  refine ⟨cnt R,?_,(countSum R).trans_le hc,?_⟩
  · intro t
    change cnt R t ≤ k / n + cnt (B j) t
    have divPos := Nat.zero_le (k / n)
    have := countSub hr t
    omega
  have eq : (fun t => extendCounts n k (B j) t - cnt R t) = extendCounts n k (B j \ R) := by
    funext t
    unfold extendCounts
    have divPos := Nat.zero_le (k / n)
    have := countSub hr t
    omega
  change V i (fun t => (((fun t => extendCounts n k (B j) t - cnt R t) t):ℝ) / (k:ℝ)) ≤ _
  rw [eq]
  rw [test_eq hn hk rfl,test_eq hn hk rfl] at h
  exact (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left (le_of_add_le_add_right h) pos)
