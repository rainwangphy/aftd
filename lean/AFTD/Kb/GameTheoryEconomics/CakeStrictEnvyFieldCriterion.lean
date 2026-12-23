import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCutRelationInterpolation
import AFTD.Kb.GameTheoryEconomics.CakeRationalIndependenceCriterion
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_strict_envy_field_criterion

Topic: fair_division   Node: 286290752ebc

Provenance: original. Related work: OP-4191, IN-2625. Strengthens cake_rational_independence_criterion by requiring strict preference over every rival on the field side. The perturbation argument preserves the entire owner sequence and every zero-width cell.

Fix a positive integer n. A deterministic bounded-query protocol on real nonatomic probability cakes giving a complete envy-free allocation into at most two intervals per agent for all legal replies exists if and only if the following holds. Consider any countable linearly ordered field K and n order automorphisms E_i of K fixing 0 and 1 with E_0 the identity. Assume this condition. For every finite nonempty set P of points strictly between 0 and 1 there are y in P and an agent c such that for every i other than c, E_i(y) is outside the rational linear span of 1 and the values E_i(x) at all the other x in P. There exist a natural number m, a map t from the naturals to K weakly increasing from t(0)=0 to t(m)=1, and owners o from Fin m to Fin n, with at most two indices per owner. For every i and every other j, the sum of E_i(t(l+1))−E_i(t(l)) over indices l owned by j is strictly less than the sum over indices l owned by i.
-/

open Finset Filter Topology
set_option maxHeartbeats 2800000
namespace CakeResolving
noncomputable section
variable {n m : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def value (o : Fin m → Fin n) (t : ℕ → K) (E : K → K) (j : Fin n) : K :=
  ∑ l : Fin m, if o l = j then E (t (l.val+1)) - E (t l.val) else 0

lemma win_cell (o : Fin m → Fin n) (t : ℕ → K) (a : t 0 = 0) (b : t m = 1)
    (mono : ∀ l < m, t l ≤ t (l+1)) (e : K ≃o K) (i : Fin n)
    (win : ∀ j, value o t e j ≤ value o t e i) :
    ∃ k : Fin m, o k = i ∧ t k.val < t (k.val+1) := by
  have pos : 0 < ∑ j, value o t e j := by
    unfold value
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true]
    have tel := Fin.sum_univ_eq_sum_range (fun l => e (t (l+1)) - e (t l)) m
    rw [tel, sum_range_sub (fun l => e (t l)),a,b]
    exact sub_pos.mpr (e.strictMono zero_lt_one)
  by_contra! no
  have zero : value o t e i = 0 := by
    apply sum_eq_zero
    intro k _
    split
    next h => rw [(mono k.val k.isLt).antisymm (no k h),sub_self]
    rfl
  exact pos.not_ge (sum_nonpos (fun j _ => (win j).trans_eq zero))

def bump (x y : K) : K := if x ≤ y then 1 else 0

lemma bonus (o : Fin m → Fin n) (t : ℕ → K) (mono : ∀ l < m, t l ≤ t (l+1))
    (k : Fin m) (gap : t k.val < t (k.val+1)) (j : Fin n) :
    value o t (bump (t (k.val+1))) j = if o k = j then 1 else 0 := by
  have ord (p q : ℕ) (pq : p ≤ q) (qm : q ≤ m) : t p ≤ t q := by
    induction q,pq using Nat.le_induction with
    | base => exact le_rfl
    | succ q h ih => exact (ih (by omega)).trans (mono q (by omega))
  unfold value
  rw [sum_eq_single k]
  · simp [bump,gap.not_ge]
  · intro l _ ne
    rcases lt_or_gt_of_ne (show l.val ≠ k.val from fun h => ne (Fin.ext h)) with lt|gt
    · have h := lt_of_le_of_lt (ord (l.val+1) k.val lt k.isLt.le) gap
      simp [bump,h.not_ge,((mono _ l.isLt).trans_lt h).not_ge]
    have h := ord (k.val+1) l.val gt l.isLt.le
    simp [bump,h,h.trans (mono _ l.isLt)]
  simp

lemma shift (o : Fin m → Fin n) (t : ℕ → K) (g : K → K) (e b : K → K)
    (L : K →ₗ[ℚ] K) (z : K) (h : ∀ l ≤ m, e (g (t l)) = L (e (t l)) + z * b (t l))
    (j : Fin n) :
    value o (g ∘ t) e j = L (value o t e j) + z * value o t b j := by
  unfold value
  rw [map_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  simp only [Function.comp_apply,h _ l.isLt.le,h _ l.isLt]
  split
  · rw [map_sub]
    ring
  simp

lemma resolve (o : Fin m → Fin n) (t : ℕ → K) (a : t 0 = 0) (b : t m = 1)
    (mono : ∀ l < m, t l ≤ t (l+1)) (E : Fin n → K ≃o K)
    (fix : ∀ i, E i 0 = 0 ∧ E i 1 = 1)
    (free : (∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K)))))
    (win : ∀ i j, value o t (E i) j ≤ value o t (E i) i) :
    ∃ s : ℕ → K, s 0 = 0 ∧ s m = 1 ∧
      (∀ l < m, s l ≤ s (l+1)) ∧ (∀ l < m, (s l = s (l+1) ↔ t l = t (l+1))) ∧
      ∀ i j, i ≠ j → value o s (E i) j < value o s (E i) i := by
  classical
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  choose k own gap using fun i => win_cell o t a b mono (E i) i (win i)
  let B (i : Fin n) := bump (t ((k i).val+1))
  have ord (p q : ℕ) (pq : p ≤ q) (qm : q ≤ m) : t p ≤ t q := by
    induction q,pq using Nat.le_induction with
    | base => exact le_rfl
    | succ q h ih => exact (ih (by omega)).trans (mono q (by omega))
  let P := ((range (m+1)).image t).filter fun x => 0 < x ∧ x < 1
  obtain ⟨u,L,u0,uc,l0,lc,l1,out,base⟩ := cake_cut_relation_interpolation E free P
    (fun x hx => (mem_filter.mp hx).2) B
  have uZ (z) : u z 0 = 0 := out z _ (by simp [P])
  have uO (z) : u z 1 = 1 := out z _ (by simp [P])
  have hw (z : K) (i : Fin n) (l : ℕ) (hl : l ≤ m) :
      E i (u z (t l)) = L z i (E i (t l)) + z * B i (t l) := by
    rcases (a.symm.trans_le (ord 0 l (by omega) hl)).eq_or_lt with e|e
    · have pos := (a.symm.trans_le (ord 0 (k i).val (by omega) (k i).isLt.le)).trans_lt (gap i)
      rw [← e,uZ,(fix i).1,map_zero]
      simp [B,bump,pos.not_ge]
    rcases ((ord l m hl le_rfl).trans_eq b).eq_or_lt with f|f
    · rw [f,uO,(fix i).2,l1,sub_add_cancel]
    exact base z i _ (mem_filter.mpr ⟨mem_image.mpr ⟨l,mem_range.mpr (by omega),rfl⟩,e,f⟩)
  have pays (z : K) (i j : Fin n) :
      value o (u z ∘ t) (E i) j =
        L z i (value o t (E i) j) + (if i=j then z else 0) := by
    rw [shift o t _ _ _ _ _ (hw z i)]
    dsimp only [B]
    rw [bonus o t mono (k i) (gap i),own]
    split <;> simp
  have safe : ∀ᶠ z in 𝓝[>] (0:K), ∀ i j, i ≠ j →
      value o (u z ∘ t) (E i) j < value o (u z ∘ t) (E i) i := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have keep : ∀ᶠ z in 𝓝 (0:K), L z i (value o t (E i) j) ≤ L z i (value o t (E i) i) := by
      rcases (win i j).eq_or_lt with e|e
      · exact Eventually.of_forall fun z => by rw [e]
      exact ((lc i _).eventually_lt (lc i _) (by simpa only [l0] using e)).mono
        (fun _ h => h.le)
    have positive : ∀ᶠ z in 𝓝[>] (0:K), 0 < z := self_mem_nhdsWithin
    filter_upwards [keep.filter_mono nhdsWithin_le_nhds,positive] with z h hz
    intro ij
    rw [pays,pays,if_neg ij,if_pos rfl,add_zero]
    exact h.trans_lt (lt_add_of_pos_right _ hz)
  have inc : ∀ᶠ z in 𝓝 (0:K), ∀ l ∈ range m,
      t l < t (l+1) → u z (t l) < u z (t (l+1)) := by
    refine (range m).eventually_all.mpr fun l _ => ?_
    by_cases h : t l < t (l+1)
    · exact ((uc _).eventually_lt (uc _) (by simpa only [u0] using h)).mono fun _ w _ => w
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨z,ok,hz⟩ := (safe.and (inc.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u z ∘ t,by simp [a,uZ],by simp [b,uO],?_,?_,ok⟩
  · intro l hl
    rcases (mono l hl).eq_or_lt with e|e
    · simp only [Function.comp_apply,e,le_refl]
    exact (hz l (mem_range.mpr hl) e).le
  intro l hl
  constructor
  · intro e
    exact (mono l hl).eq_of_not_lt (fun lt => (hz l (mem_range.mpr hl) lt).ne e)
  exact fun e => congrArg (u z) e

end
end CakeResolving

theorem cake_strict_envy_field_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K],
      ∀ E : Fin n → K ≃o K, E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K)))) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, i ≠ j → (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) <
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  rw [cake_rational_independence_criterion hn]
  constructor
  · intro h K _ _ _ _ E e f free
    obtain ⟨m,t,o,a,b,inc,cap,w⟩ := h K E e f free
    obtain ⟨s,hs,hs',mono,_,win⟩ := CakeResolving.resolve o t a b inc E f free w
    exact ⟨m,s,o,hs,hs',mono,cap,win⟩
  intro h K _ _ _ _ E e f free
  obtain ⟨m,t,o,a,b,inc,cap,w⟩ := h K E e f free
  refine ⟨m,t,o,a,b,inc,cap,fun i j => ?_⟩
  rcases eq_or_ne i j with rfl|ne
  · exact le_rfl
  exact (w i j ne).le
