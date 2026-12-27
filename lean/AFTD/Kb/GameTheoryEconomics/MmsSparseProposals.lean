import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseTable
import AFTD.Kb.GameTheoryEconomics.MmsBilateralMatch
import AFTD.Kb.GameTheoryEconomics.MmsSparseEndpointTests
import AFTD.Kb.GameTheoryEconomics.MmsSparseHallBound
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# mms_sparse_proposals

Topic: fair_division   Node: 805b37a75373

Provenance: helper lemma. OP-4106, IN-2811. Helper for mms_sparse_permutation, using the plan and constants from IN-2760 in state/campaigns/subadditive_half_mms/permutation.md, experiments 78997 and 79711. Adapted from the two tiers in mms_sparse_box_escape and mms_sparse_bid_packing.

For n rows and n columns take two laws per vertex on trials with a uniform opposite endpoint. An action is a list of 200 independent trials. Designate successful trials as a function of the whole profile. Under the numerical and menu hypotheses of mms_sparse_table with 2n players, n ≥ 100 and T ≤ n, applied to the loss of having fewer than 180 successful trials, there is a profile and a perfect matching in which each edge has a successful trial from one of its endpoints.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsProposals
open Finset MmsBids MmsRetryBox MmsPermRetry MmsHallCount
open scoped Classical
noncomputable section
variable {n T : ℕ} {Y : Type}

def row (i : Fin n) : Fin (n+n) := finSumFinEquiv (.inl i)
def col (i : Fin n) : Fin (n+n) := finSumFinEquiv (.inr i)
lemma row_inj : Function.Injective (@row n) :=
  fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)
lemma col_inj : Function.Injective (@col n) :=
  fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)
lemma apart (i j : Fin n) : row i ≠ col j := fun h => by
  cases (finSumFinEquiv.injective h : (Sum.inl i : Fin n ⊕ Fin n) = .inr j)

abbrev Act (Y : Type) := Fin 200 → Y
abbrev Table (n T : ℕ) (Y : Type) := Pos (n+n) T → Act Y × Act Y
abbrev Play (n : ℕ) (Y : Type) := Fin (n+n) → Bool × Act Y

def addr (i : Fin (n+n)) (u : Tag n) : Pos (n+n) T :=
  if h : (u.1:ℕ) ≠ 0 ∧ (u.1:ℕ) ≤ T then .inr (i,⟨u.1,by omega⟩) else .inl (i,u.2)

lemma own (i : Fin (n+n)) (u : Tag n) : who (addr (T:=T) i u) = i := by
  unfold addr
  split <;> rfl

def targets (d : Y → Fin n) (v : Fin n → Fin (n+n)) (z : Table n T Y)
    (i : Fin n) (u : Tag n) (t : Fin 200) := d ((z (addr (v i) u)).1 t)

def crowded (d : Y → Fin n) (v : Fin n → Fin (n+n)) (z : Table n T Y) :=
  ∃ h, 0 < h ∧ 100*h ≤ 51*n ∧ crowd (targets d v) h z

def finalPlay (z : Table n T Y) (c : State (n+n) T) (k : Fin (n+n) → Fin 160) : Play n Y :=
  fun j => offer (fun u => (z u).1) (j,c j) (k j)

lemma clear (d : Y → Fin n) (v : Fin n → Fin (n+n)) (hv : Function.Injective v)
    (z : Table n T Y) (hz : ¬ crowded d v z) (c : State (n+n) T)
    (hc : numUsed c ≤ T) (ht : T ≤ n) (k : Fin (n+n) → Fin 160)
    (G : Fin (n+n) → Fin 200 → Prop) (hg : ∀ i, 180 ≤ (univ.filter (G i)).card)
    (S A : Finset (Fin n)) (s : 0 < S.card) (hs : 100*S.card ≤ 51*n) (ha : A.card = S.card)
    (hall : ∀ i ∈ S, ∀ t, G (v i) t → d ((finalPlay z c k (v i)).2 t) ∈ A) : False := by
  let f (i : S) := v i
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hv e)
  let u (i : S) : Tag n := (⟨c (f i),by have := (c (f i)).isLt; omega⟩,k (f i))
  apply hz
  refine ⟨S.card,s,hs,S,A,rfl,ha,u,?_,fun i => ?_⟩
  · change (∑ i : S, (c (f i) : ℕ)) ≤ n
    rw [← sum_image (f:=fun j => (c j:ℕ)) hf.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
      (hc.trans ht)
  · have eq (t : Fin 200) : targets d v z i (u i) t = d ((finalPlay z c k (v i)).2 t) := by
      by_cases e : c (v i) = 0
      · simp [targets,u,f,addr,e,finalPlay,offer]
      · have np : (c (v i) : ℕ) ≠ 0 := fun h => e (Fin.ext h)
        have le : (c (v i) : ℕ) ≤ T := Nat.le_of_lt_succ (c (v i)).isLt
        simp [targets,u,f,addr,e,finalPlay,offer,np,le]
    refine (hg (v i)).trans (card_le_card ?_)
    intro t h
    simp only [mem_filter,mem_univ,true_and]
    rw [eq]
    exact hall i i.property t (mem_filter.mp h).2
end
end MmsProposals

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2500 in
open scoped Classical in
open Finset MmsBids MmsRetryBox MmsPermRetry MmsProposals MmsHallCount in
theorem mms_sparse_proposals {Y : Type} [Fintype Y] {n s T : ℕ}
    (hn : 100 ≤ n) (ht : 100 ≤ T) (htn : T ≤ n) (hi : n+n ≤ 4000000000000*T)
    (hs : 2621440000*s ≤ T) (d : Y → Fin n)
    (p : Fin (n+n) → Bool → Y → ℝ) (p0 : ∀ i a x, 0 ≤ p i a x) (pn : ∀ i a, ∑ x, p i a x = 1)
    (pd : ∀ i a (S : Finset (Fin n)), (∑ x, p i a x * ind (d x ∈ S)) ≤ (S.card:ℝ)/n)
    (G : Fin (n+n) → Play n Y → Fin 200 → Prop)
    (bad : ∀ w : Fin (n+n) → Fin 160 → Act Y, ∃ H : Finset (Fin (n+n)), H.card ≤ 4096000*s ∧
      ∀ i a, (a = true ∨ i ∉ H) → ∀ U V : Fin (n+n) → Finset (Act Y),
      (∑ j, (U j).card) ≤ 320*T → (∑ j, (V j).card) ≤ 2*T →
      ∃ D : Act Y → Prop, (∑ x, (∏ t, p i a (x t)) * ind (D x) ≤ 2/3) ∧
        ∀ y, (univ.filter (G i y)).card < 180 → (y i).1 = a →
          (∀ j, j ≠ i → (if (y j).1 then (y j).2 ∈ V j else
            ((y j).2 ∈ U j ∨ ∃ k, (y j).2 = w j k))) → D (y i).2)
    : ∃ (y : Play n Y) (σ : Equiv.Perm (Fin n)), ∀ i,
      (∃ t, G (row i) y t ∧ d ((y (row i)).2 t) = σ i) ∨
      (∃ t, G (col (σ i)) y t ∧ d ((y (col (σ i))).2 t) = i) := by
  let P (i : Fin (n+n)) (a : Bool) (x : Act Y) := ∏ t, p i a (x t)
  have hp (i a x) : 0 ≤ P i a x := prod_nonneg fun _ _ => p0 _ _ _
  have hp1 (i a) : ∑ x, P i a x = 1 := mass (fun _ : Fin 200 => p i a) (fun _ => pn _ _)
  let w (z : Table n T Y) := ∏ u, twice (P (who u) (high u)) (z u)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun _ _ => mul_nonneg (hp _ _ _) (hp _ _ _)
  have side (v : Fin n → Fin (n+n)) (hv : Function.Injective v) :
      (∑ z, w z * ind (crowded d v z)) ≤ 1/15 := by
    apply mms_sparse_hall_bound (n:=n) (by omega) w w0 (targets d v)
    intro S A u U
    let f (i : S) : Pos (n+n) T := addr (v i) (u i)
    have inj : Function.Injective f := by
      intro i j eq
      have z := congrArg who eq
      simp only [f,own] at z
      exact Subtype.ext (hv z)
    exact mms_sparse_endpoint_tests (fun b => p (who b) (high b))
      (fun _ => p0 _ _) (fun _ => pn _ _) (fun y => d y ∈ A)
      (q:=(A.card:ℝ)/n) (by positivity) (fun _ => pd _ _ A) f inj U
  let F (z : Table n T Y) := crowded d row z ∨ crowded d col z
  have hF : ∑ z, w z * ind (F z) ≤ 2/15 := by
    have sub (z : Table n T Y) : ind (F z) ≤ ind (crowded d row z) + ind (crowded d col z) := by
      by_cases r : crowded d row z <;> by_cases c : crowded d col z <;> norm_num [F,ind,r,c]
    refine le_trans (sum_le_sum (s:=univ) fun z _ => mul_le_mul_of_nonneg_left (sub z) (w0 z)) ?_
    simp only [mul_add,sum_add_distrib]
    exact (add_le_add (side row row_inj) (side col col_inj)).trans (by norm_num)
  let B (i) (y) := (univ.filter (G i y)).card < 180
  obtain ⟨z,c,k,hz,hc,hb⟩ := mms_sparse_table ht hi hs P hp hp1 B bad F hF
  let y := finalPlay z c k
  have good (i) : 180 ≤ (univ.filter (G i y)).card := le_of_not_gt (hb i)
  let R (i j : Fin n) :=
    (∃ t, G (row i) y t ∧ d ((y (row i)).2 t) = j) ∨
    (∃ t, G (col j) y t ∧ d ((y (col j)).2 t) = i)
  refine ⟨y,mms_bilateral_match hn R ?_ ?_⟩
  · intro S A s hs ha h
    exact MmsProposals.clear d row row_inj z (fun e => hz (.inl e)) c hc htn k
      (fun i => G i y) good S A s hs ha (fun i hi t g => h i hi _ (.inl ⟨t,g,rfl⟩))
  · intro S A s hs ha h
    exact MmsProposals.clear d col col_inj z (fun e => hz (.inr e)) c hc htn k
      (fun i => G i y) good S A s hs ha (fun i hi t g => h i hi _ (.inr ⟨t,g,rfl⟩))
