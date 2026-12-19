import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Support

/-!
# op3440_detour_cummerbund_bound_sharp

Topic: graphs   Node: bcf92c51a44f

Provenance: formalization of a published result. Source: arXiv:2612.14683 (Intersection of a longest path and a longest cycle), Section 3 (sharpness of Conjecture 1; the complete bipartite graph K_{k,2k+1}).

For every k ≥ 2 there are a natural number n and a simple graph G on the vertex type Fin n such that G is k-connected in the sense of simple_graph_is_k_connected G k: k < n (the number of vertices) and for every finite set s of fewer than k vertices the graph induced on the complement of s is connected, and there are a longest path P of G (a walk P : G.Walk u v that is a path, such that every path Q : G.Walk x y of G between any two vertices has Q.length ≤ P.length) and a longest cycle C of G (a closed walk C : G.Walk w w that is a cycle, such that every cycle D : G.Walk x x of G has D.length ≤ C.length) with exactly k common vertices: {x : Fin n | x ∈ P.support ∧ x ∈ C.support}.ncard = k.
-/

set_option maxHeartbeats 800000
namespace OP3440.Sharp
open SimpleGraph SimpleGraph.Walk

abbrev V (k : ℕ) := Fin (3*k+1)

def split (k : ℕ) : V k := ⟨k, by omega⟩

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj x y := x.val < k ∧ k ≤ y.val ∨ y.val < k ∧ k ≤ x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; omega⟩

variable {k : ℕ}

lemma smallCard (k : ℕ) : (Finset.Iio (split k)).card = k := by
  rw [Fin.card_Iio]; rfl

lemma connected (k : ℕ) : simple_graph_is_k_connected (graph k) k := by
  refine ⟨by simp only [V, Fintype.card_fin]; omega, ?_⟩
  intro s hs
  obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.Iio (split k)).card by rw [smallCard]; exact hs)
  obtain ⟨y, hy, hys⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.Ici (split k)).card by rw [Fin.card_Ici]; simp only [split]; omega)
  have a : x.val < k := by rw [Finset.mem_Iio] at hx; exact hx
  have b : k ≤ y.val := by rw [Finset.mem_Ici] at hy; exact hy
  let l : ↥((s : Set (V k))ᶜ) := ⟨x, hxs⟩
  let r : ↥((s : Set (V k))ᶜ) := ⟨y, hys⟩
  let D := (graph k).induce (s : Set (V k))ᶜ
  have e : D.Adj l r := Or.inl ⟨a,b⟩
  have hub (z : ↥((s : Set (V k))ᶜ)) : D.Reachable l z := by
    by_cases h : z.val.val < k
    · have f : D.Adj r z := Or.inr ⟨h,b⟩
      exact e.reachable.trans f.reachable
    · have f : D.Adj l z := Or.inl ⟨a,le_of_not_gt h⟩
      exact f.reachable
  let _ : Nonempty ↥((s : Set (V k))ᶜ) := ⟨l⟩
  exact ⟨fun u v => (hub u).symm.trans (hub v)⟩

def lower (x : V k) := decide (x.val < k)
def mark (x : V k) : ℕ := if lower x then 1 else 0

lemma step {x y : V k} (h : (graph k).Adj x y) : mark x + mark y = 1 := by
  change x.val < k ∧ k ≤ y.val ∨ y.val < k ∧ k ≤ x.val at h
  simp only [mark, lower, decide_eq_true_eq]
  split_ifs <;> omega

lemma count {x y : V k} (p : (graph k).Walk x y) :
    2 * p.support.countP lower = p.length + mark x + mark y := by
  induction p with
  | nil => simp [mark, List.countP_cons]; split <;> decide
  | @cons x y z e p ih =>
    have t := step e
    rw [support_cons, List.countP_cons, length_cons]
    unfold mark at *
    split_ifs at * <;> omega

lemma bound (l : List (V k)) (hl : l.Nodup) : l.countP lower ≤ k := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  apply le_trans _ (smallCard k).le
  apply Finset.card_le_card
  intro z hz
  rw [List.mem_toFinset, List.mem_filter] at hz
  exact Finset.mem_Iio.mpr (show z.val < k from of_decide_eq_true hz.2)

lemma pathBound {x y : V k} (p : (graph k).Walk x y) (hp : p.IsPath) : p.length ≤ 2*k := by
  have cnt := count p
  have limit := bound _ hp.support_nodup
  omega

lemma cycleBound {x : V k} (c : (graph k).Walk x x) (hc : c.IsCycle) : c.length ≤ 2*k := by
  cases c with
  | nil => simp
  | cons e p =>
    have h := (cons_isCycle_iff p e).mp hc
    have cnt := count p
    have limit := bound _ h.1.support_nodup
    have ends := step e
    rw [length_cons]
    omega

lemma strip (r : ℕ) (hr : k ≤ r) (hrk : r+k ≤ 3*k+1)
    (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∃ (x y : V k) (p : (graph k).Walk x y), k ≤ x.val ∧ y.val < k ∧
      p.IsPath ∧ p.length + 1 = 2*m ∧
      ∀ z, z ∈ p.support ↔ z.val < m ∨ r ≤ z.val ∧ z.val < r+m := by
  induction m, hm using Nat.le_induction with
  | base =>
    let x : V k := ⟨r,by omega⟩
    let y : V k := ⟨0,by omega⟩
    have e : (graph k).Adj x y := Or.inr ⟨by show 0 < k; omega,hr⟩
    refine ⟨x,y,cons e nil,hr,by show 0 < k; omega,by simp [e.ne], rfl,?_⟩
    intro z
    simp only [support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false,
      Fin.ext_iff,x,y]
    omega
  | succ m hm ih =>
    obtain ⟨x,y,p,hx,hy,hp,len,mem⟩ := ih (by omega)
    let a : V k := ⟨m,by omega⟩
    let b : V k := ⟨r+m,by omega⟩
    have e : (graph k).Adj a x := Or.inl ⟨hmk,hx⟩
    have f : (graph k).Adj b a := Or.inr ⟨hmk,by show k ≤ r+m; omega⟩
    refine ⟨b,y,cons f (cons e p),by show k ≤ r+m; omega,hy,?_,?_,?_⟩
    · rw [cons_isPath_iff,cons_isPath_iff,support_cons,List.mem_cons,mem,mem]
      simp only [hp,Fin.ext_iff,a,b,true_and]
      omega
    · rw [length_cons,length_cons]; omega
    · intro z
      rw [support_cons,support_cons,List.mem_cons,List.mem_cons,mem]
      simp only [Fin.ext_iff,a,b]
      omega

end OP3440.Sharp

theorem op3440_detour_cummerbund_bound_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), simple_graph_is_k_connected G k ∧
      ∃ (u v w : Fin n) (P : G.Walk u v) (C : G.Walk w w),
        P.IsPath ∧ (∀ (x y : Fin n) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length) ∧
        C.IsCycle ∧ (∀ (x : Fin n) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) ∧
        {x : Fin n | x ∈ P.support ∧ x ∈ C.support}.ncard = k := by
  open OP3440.Sharp SimpleGraph SimpleGraph.Walk in
    obtain ⟨x,y,p,hx,hy,hp,len,sp⟩ := strip (k:=k) k le_rfl (by omega) k (by omega) le_rfl
    obtain ⟨z,w,c,hz,hw,hc,cl,sc⟩ := strip (k:=k) (2*k+1) (by omega) (by omega) k (by omega) le_rfl
    let t : V k := ⟨2*k, by omega⟩
    have e : (graph k).Adj y t := Or.inl ⟨hy, by show k ≤ 2*k; omega⟩
    have f : (graph k).Adj w z := Or.inl ⟨hw,hz⟩
    refine ⟨3*k+1,graph k,connected k,x,t,w,p.concat e,cons f c,?_,?_,?_,?_,?_⟩
    · apply hp.concat _ e
      rw [sp]
      simp only [t]; omega
    · intro i j q hq
      have := pathBound q hq
      rw [length_concat]; omega
    · apply isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa only [getVert_cons_succ,tail_cons,isPath_copy] using hc,by rw [length_cons]; omega⟩
    · intro i q hq
      have := cycleBound q hq
      rw [length_cons]; omega
    · have eq : {i : V k | i ∈ (p.concat e).support ∧ i ∈ (cons f c).support} =
          (↑(Finset.Iio (split k)) : Set (V k)) := by
        ext i
        simp only [Set.mem_ofPred_eq,support_concat,support_cons,List.mem_append,List.mem_cons,
          List.not_mem_nil,or_false,sp,sc,Finset.mem_coe,Finset.mem_Iio,Fin.ext_iff,Fin.lt_def,split,t]
        omega
      rw [eq,Set.ncard_coe_finset,smallCard]
