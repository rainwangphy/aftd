import AFTD.Prelude
import AFTD.Kb.Tcs.CslibInfiniteGraphRamsey

/-!
# prioritized_borel_time_dependent_monitor_preserves_ambiguous_loops

Topic: automata   Node: 6393e0bbeeac

Provenance: helper lemma. OP-1385, experiment 44527, and the two returning walks in the lower-bound game of arXiv:2611.10136, Proposition 41. Finite transition functions and infinite homogeneous interval factorization.

At each public round an arbitrary finite monitor updates from the choice of a low or high returning walk. Even when the update can depend on the round, there are a reachable memory state and increasing cut times such that every block can return to that state either on all low walks or using at least one high walk.
-/

set_option maxHeartbeats 600000

/-- Run a memory update at successive public rounds, with the Boolean specifying which of two
same-word returning walks was taken in that round. -/
def op1385TimedMonitorRun {M : Type} (δ : ℕ → M → Bool → M) (t : ℕ) (m : M) : List Bool → M
  | [] => m
  | b :: bs => op1385TimedMonitorRun δ (t+1) (δ t m b) bs

namespace Op1385Monitor

theorem append {M : Type} (δ : ℕ → M → Bool → M) (t : ℕ) (m : M) (xs ys : List Bool) :
    op1385TimedMonitorRun δ t m (xs ++ ys) =
      op1385TimedMonitorRun δ (t+xs.length) (op1385TimedMonitorRun δ t m xs) ys := by
  induction xs generalizing t m with
  | nil => simp [op1385TimedMonitorRun]
  | cons b xs ih =>
    simp only [List.cons_append,op1385TimedMonitorRun,List.length_cons]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (t+1) (δ t m b)

def high (t u : ℕ) := true :: List.replicate (u-t-1) false

theorem high_len {t u : ℕ} (h : t < u) : (high t u).length = u-t := by simp [high]; omega

theorem high_ext {t u v : ℕ} (h : t < u) (k : u ≤ v) :
    high t v = high t u ++ List.replicate (v-u) false := by
  simp only [high,List.cons_append,← List.replicate_add]
  have : v-t-1 = u-t-1+(v-u) := by omega
  rw [this]

theorem homogeneous {K : Type} [Finite K] (col : ℕ → ℕ → K) :
    ∃ (T : ℕ → ℕ) (c : K), StrictMono T ∧ ∀ i j, i < j → col (T i) (T j) = c := by
  classical
  let clr (e : Finset ℕ) := if h : e.Nonempty then col (e.min' h) (e.max' h) else col 0 0
  obtain ⟨c,s,hs,hm⟩ := Cslib.infinite_graph_ramsey clr
  letI := hs.to_subtype
  let T (i : ℕ) : ℕ := (Nat.Subtype.orderIsoOfNat s i).val
  have ht : StrictMono T := fun _ _ h => (Nat.Subtype.orderIsoOfNat s).strictMono h
  refine ⟨T,c,ht,?_⟩
  intro i j hij
  have h := ht hij
  have hv (n : ℕ) : T n ∈ s := (Nat.Subtype.orderIsoOfNat s n).property
  have he := hm {T i,T j} (Finset.card_pair h.ne) (by
    intro z hz
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hv i
    · exact hv j)
  simpa [clr,Finset.min'_pair,Finset.max'_pair,min_eq_left h.le,max_eq_right h.le] using he

def blocks (T : ℕ → ℕ) (a : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => blocks T a k ++ high (T (a+k)) (T (a+k+1))

theorem blocks_len {T : ℕ → ℕ} (ht : StrictMono T) (a k : ℕ) :
    (blocks T a k).length = T (a+k)-T a := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks,List.length_append,ih,high_len (ht (Nat.lt_succ_self _))]
    have h₁ : T a ≤ T (a+k) := ht.monotone (by omega)
    have h₂ : T (a+k) ≤ T (a+k+1) := ht.monotone (by omega)
    change T (a+k)-T a + (T (a+k+1)-T (a+k)) = T (a+k+1)-T a
    omega

theorem blocks_effect {M : Type} {T : ℕ → ℕ} (ht : StrictMono T) (δ : ℕ → M → Bool → M) (f : M → M)
    (hf : ∀ i m, op1385TimedMonitorRun δ (T i) m (high (T i) (T (i+1))) = f m) (a k : ℕ) (m : M) :
    op1385TimedMonitorRun δ (T a) m (blocks T a k) = f^[k] m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks,append,blocks_len ht,ih]
    have h : T a + (T (a+k)-T a) = T (a+k) := by
      have := ht.monotone (Nat.le_add_right a k)
      omega
    rw [h,hf,Function.iterate_succ_apply']

end Op1385Monitor

theorem prioritized_borel_time_dependent_monitor_preserves_ambiguous_loops {M : Type} [Finite M]
    (δ : ℕ → M → Bool → M) (init : M) :
    ∃ (s : ℕ → ℕ) (m : M) (pre : List Bool), StrictMono s ∧ pre.length = s 0 ∧
      op1385TimedMonitorRun δ 0 init pre = m ∧ ∀ n, ∃ w : List Bool,
        w.length = s (n+1)-s n ∧ true ∈ w ∧
        op1385TimedMonitorRun δ (s n) m w = m ∧
        op1385TimedMonitorRun δ (s n) m (List.replicate w.length false) = m := by
  classical
  let col (t u : ℕ) : (M → M) × (M → M) :=
    (fun m => op1385TimedMonitorRun δ t m (List.replicate (u-t) false),
     fun m => op1385TimedMonitorRun δ t m (Op1385Monitor.high t u))
  obtain ⟨T,c,ht,hc⟩ := Op1385Monitor.homogeneous col
  let L := c.1
  let H := c.2
  have low (i j : ℕ) (h : i < j) (m : M) :
      op1385TimedMonitorRun δ (T i) m (List.replicate (T j - T i) false) = L m :=
    congrFun (congrArg Prod.fst (hc i j h)) m
  have high (i j : ℕ) (h : i < j) (m : M) :
      op1385TimedMonitorRun δ (T i) m (Op1385Monitor.high (T i) (T j)) = H m :=
    congrFun (congrArg Prod.snd (hc i j h)) m
  have absorb (m : M) : L (H m) = H m := by
    have h₀ := ht (show 0 < 1 by decide)
    have h₁ := ht (show 1 < 2 by decide)
    have h := high 0 2 (by decide) m
    rw [Op1385Monitor.high_ext h₀ h₁.le,Op1385Monitor.append,Op1385Monitor.high_len h₀,
      show T 0 + (T 1 - T 0) = T 1 by omega,high 0 1 (by decide),low 1 2 (by decide)] at h
    exact h
  let start := op1385TimedMonitorRun δ 0 init (List.replicate (T 0) false)
  let x (n : ℕ) := H^[n+1] start
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ x i = x j := by
    obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite x
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  let a := i+1
  let d := j-i
  let m := x i
  have hd : 0 < d := by dsimp [d]; omega
  have hmH : H^[d] m = m := by
    change H^[d] (H^[i+1] start) = x i
    rw [← Function.iterate_add_apply,show d+(i+1) = j+1 by dsimp [d]; omega]
    exact he.symm
  have hmL : L m = m := by
    change L (H^[i+1] start) = H^[i+1] start
    rw [Function.iterate_succ_apply']
    exact absorb _
  have eff := Op1385Monitor.blocks_effect ht δ H (fun n => high n (n+1) (Nat.lt_succ_self n))
  let idx (n : ℕ) := a+n*d
  have idxstep (n : ℕ) : idx (n+1) = idx n+d := by simp [idx,Nat.add_mul,Nat.add_assoc]
  have hidx : StrictMono idx := strictMono_nat_of_lt_succ (fun n => by rw [idxstep]; omega)
  let pre := List.replicate (T 0) false ++ Op1385Monitor.blocks T 0 a
  refine ⟨T ∘ idx,m,pre,ht.comp hidx,?_,?_,?_⟩
  · have hh := ht.monotone (Nat.zero_le a)
    simp [pre,Op1385Monitor.blocks_len ht,idx,Function.comp_def] <;> omega
  · simp only [pre,Op1385Monitor.append,List.length_replicate,Nat.zero_add]
    exact eff 0 a start
  · intro n
    let w := Op1385Monitor.blocks T (idx n) d
    have hlen : w.length = T (idx (n+1)) - T (idx n) := by rw [idxstep]; exact Op1385Monitor.blocks_len ht _ _
    refine ⟨w,hlen,?_,(eff _ _ m).trans hmH,?_⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp [w,hk,Op1385Monitor.blocks,Op1385Monitor.high]
    · rw [hlen]
      exact (low _ _ (hidx (Nat.lt_succ_self n)) m).trans hmL
