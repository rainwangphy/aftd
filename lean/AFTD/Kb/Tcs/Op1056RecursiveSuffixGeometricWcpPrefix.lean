import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056SupportBoundWellCoveredProjection
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.Support

/-!
# op1056_recursive_suffix_geometric_wcp_prefix

Topic: combinatorics   Node: 649a3086f3c2

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Track every binomial support coefficient under the binomial recurrence. The first crossing of a geometric bound licenses every power at the crossing and throughout the remaining suffix.

Let a be any list of t natural alphabet sizes, j a zero-based position, and assume that a(k)≥1+sum_{i<k}(a(i)−1) for every position k>j. All subtractions of naturals are truncated at zero. Assume every positive power of the Cartesian product of the complete graphs of sizes a is well-covered. There is a natural h with j<h≤t such that every positive power of the product formed by the first h alphabets is well-covered. Furthermore for every q with j<q≤h, sum_{i<q}(a(i)−1) is at most 2^q times [sum_{i<j}(a(i)−1)+(a(j)−1)].
-/

namespace WCPEnvelope

def support (b : ℕ → ℕ) (k r : ℕ) : ℕ := ∑ i : Fin k,(k-1-i.val).choose r*b i.val

def total (b : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i : Fin k,b i.val

theorem support_zero (b : ℕ → ℕ) (k : ℕ) : support b k 0=total b k := by simp [support,total]
theorem total_succ (b : ℕ → ℕ) (k : ℕ) : total b (k+1)=total b k+b k := by
  simp [total,Fin.sum_univ_castSucc]
theorem support_succ (b : ℕ → ℕ) (k r : ℕ) :
    support b (k+1) (r+1)=support b k (r+1)+support b k r := by
  simp only [support,Fin.sum_univ_castSucc,Fin.val_last,Fin.val_castSucc,Nat.add_one_sub_one,Nat.sub_self,
    Nat.choose_zero_succ,zero_mul,add_zero,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k-i.val=(k-1-i.val)+1 by have := i.isLt; omega,Nat.choose_succ_succ']
  ring

theorem grow_clean (b : ℕ → ℕ) (k : ℕ) (clean : ∀ r,support b k r ≤ total b k)
    (rec : total b k ≤ b k) : ∀ r,support b (k+1) r ≤ total b (k+1) := by
  intro r; cases r with
  | zero => rw [support_zero]
  | succ r => rw [support_succ,total_succ]; exact Nat.add_le_add (clean _) ((clean _).trans rec)

theorem support_initial (b : ℕ → ℕ) (n r : ℕ) : support b n r ≤ 2^n*total b n := by
  unfold support total
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

end WCPEnvelope

open WCPEnvelope in
theorem op1056_geometric_envelope_crossing (b : ℕ → ℕ) (n t M : ℕ) (nt : n ≤ t)
    (initial : ∀ r,support b n r ≤ M) (rec : ∀ k,n ≤ k → k < t → total b k ≤ b k) :
    ∃ h : ℕ,n ≤ h ∧ h ≤ t ∧ (∀ k,n ≤ k → k ≤ h → total b k ≤ 2^(k-n)*M) ∧
      ∀ k,h ≤ k → k < t → ∀ r,support b k r ≤ b k := by
  classical
  let bound (k : ℕ) := 2^(k-n)*M
  have envelope (h : ℕ) (nh : n ≤ h) (ok : ∀ k,n ≤ k → k ≤ h → total b k ≤ bound k) :
      ∀ r,support b h r ≤ bound h := by
    induction h,nh using Nat.le_induction with
    | base => simpa [bound] using initial
    | succ k nk ih =>
      intro r; cases r with
      | zero => rw [support_zero]; exact ok _ (by omega) le_rfl
      | succ r =>
        have pre := ih (fun i ni hi => ok i ni (by omega))
        rw [support_succ]
        have eq : bound (k+1)=2*bound k := by
          dsimp [bound]; rw [show k+1-n=(k-n)+1 by omega,pow_succ]; ring
        rw [eq]; have := pre (r+1); have := pre r; omega
  by_cases exceed : ∃ z,n ≤ z ∧ z ≤ t ∧ bound z < total b z
  · let z := Nat.find exceed
    have prop : n ≤ z ∧ z ≤ t ∧ bound z < total b z := Nat.find_spec exceed
    have init : total b n ≤ bound n := by simpa [bound,support_zero] using initial 0
    have zn : n < z := by
      by_contra! no
      have eq : z=n := by omega
      exact (prop.2.2.not_ge (eq ▸ init))
    let h := z-1
    have hn : n ≤ h := by dsimp [h]; omega
    have hz : h+1=z := by dsimp [h]; omega
    have ok (k : ℕ) (nk : n ≤ k) (kh : k ≤ h) : total b k ≤ bound k := by
      by_contra! no
      have le : z ≤ k := Nat.find_min' exceed ⟨nk,by omega,no⟩
      omega
    have prior := envelope h hn ok
    have step : bound z=2*bound h := by
      rw [←hz]; dsimp [bound]; rw [show h+1-n=(h-n)+1 by omega,pow_succ]; ring
    have tot : total b z=total b h+b h := hz ▸ total_succ b h
    have bh : bound h ≤ b h := by have := ok h hn le_rfl; omega
    have clean : ∀ r,support b z r ≤ total b z := by
      intro r; cases r with
      | zero => rw [support_zero]
      | succ r => rw [←hz,support_succ]; have := prior r; have := prior (r+1); rw [hz]; omega
    have after (k : ℕ) (zk : z ≤ k) : k ≤ t → ∀ r,support b k r ≤ total b k := by
      induction k,zk using Nat.le_induction with
      | base => exact fun _ => clean
      | succ k zk ih =>
        intro kt
        exact grow_clean b k (ih (by omega)) (rec k (by omega) (by omega))
    refine ⟨h,hn,by omega,ok,?_⟩
    intro k hk kt r
    rcases hk.eq_or_lt with eq|lt
    · subst k; exact (prior r).trans bh
    · exact (after k (by omega) kt.le r).trans (rec k (by omega) kt)
  · exact ⟨t,nt,le_rfl,fun k nk kt => le_of_not_gt (fun h => exceed ⟨k,nk,kt,h⟩),
      fun k hk kt => (Nat.not_lt_of_ge hk kt).elim⟩

open WCPEnvelope

theorem op1056_recursive_suffix_geometric_wcp_prefix (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    ∃ h : ℕ,∃ ht : h ≤ t,j.val < h ∧
      simple_graph_has_well_covered_powers (cartesian_product_complete_graphs (fun i : Fin h => a (i.castLE ht))) ∧
      ∀ (q : ℕ) (qh : q ≤ h),j.val < q →
        (∑ i : Fin q,(a (i.castLE (qh.trans ht))-1)) ≤
          2^q*((∑ i∈Finset.Iio j,(a i-1))+(a j-1)) := by
  classical
  let b (i : ℕ) := if hi : i<t then a ⟨i,hi⟩-1 else 0
  have digit (i : Fin t) : b i.val=a i-1 := by simp [b,i.isLt]
  have total_at (i : Fin t) : total b i.val = ∑ k∈Finset.Iio i,(a k-1) := by
    unfold total
    apply Finset.sum_bij (fun k _ => k.castLE i.isLt.le)
    · intro k _; exact Finset.mem_Iio.mpr (show (k.castLE i.isLt.le) < i from k.isLt)
    · intro k _ l _ e; exact Fin.ext (congrArg (fun w : Fin t => w.val) e)
    · intro k hk; exact ⟨⟨k.val,show k < i from Finset.mem_Iio.mp hk⟩,Finset.mem_univ _,rfl⟩
    · intro k _; exact digit (k.castLE i.isLt.le)
  let n := j.val+1
  let D := total b n
  have recursive_step (k : ℕ) (ge : n ≤ k) (kt : k < t) : total b k ≤ b k := by
    let i : Fin t := ⟨k,kt⟩
    have good := tail i (show j < i from ge)
    rw [←total_at] at good
    change total b i.val ≤ b i.val
    rw [digit]; omega
  obtain ⟨h,nh,ht,cap,legal⟩ := op1056_geometric_envelope_crossing b n t (2^n*D) j.isLt
    (support_initial b n) recursive_step
  let good (k : ℕ) (kt : k ≤ t) := simple_graph_has_well_covered_powers
    (cartesian_product_complete_graphs (fun i : Fin k => a (i.castLE kt)))
  have down (v : ℕ) (hv : h ≤ v) : ∀ vt : v ≤ t, good v vt → good h ht := by
    induction v,hv using Nat.le_induction with
    | base => exact fun _ g => g
    | succ v hv ih =>
      intro vt g
      apply ih (by omega)
      intro r hr
      let A (i : Fin (v+1)) := a (i.castLE vt)
      let x : Fin t := ⟨v,vt⟩
      have bound := legal v hv vt r
      have e : support b v r = ∑ i : Fin v,(v-1-i.val).choose r*(A i.castSucc-1) :=
        Finset.sum_congr rfl (fun i _ => congrArg _ (digit (i.castSucc.castLE vt)))
      rw [e,show b v=a x-1 from digit x] at bound
      have hx := tail x (show j < x from (show j.val+1 ≤ v from nh.trans hv))
      apply op1056_support_bound_well_covered_projection v r A (by change _ < a x; omega)
      exact g (r+1) (by omega)
  refine ⟨h,ht,nh,down t ht le_rfl wc,?_⟩
  intro q qh jq
  have hq := cap q jq qh
  have et : total b q=(∑ i : Fin q,(a (i.castLE (qh.trans ht))-1)) :=
    Finset.sum_congr rfl (fun i _ => digit (i.castLE (qh.trans ht)))
  have ed : D=(∑ i∈Finset.Iio j,(a i-1))+(a j-1) := by
    dsimp only [D,n]; rw [total_succ,total_at,digit]
  rw [et,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (show n≤q from jq),ed] at hq
  exact hq
