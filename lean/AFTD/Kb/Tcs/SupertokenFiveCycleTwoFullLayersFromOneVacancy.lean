import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraphPartitionWalkLengths
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# supertoken_five_cycle_two_full_layers_from_one_vacancy

Topic: graphs   Node: 98b9308e48cb

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On the five-cycle, assume every capacity-two pair of configurations with nine labels admits a walk in at most eighteen moves. Then every pair with ten labels and two per site at both endpoints admits a walk of at most twenty moves when only a fixed designated site has a third place.
-/

open SimpleGraph Finset TokenCycleBalanced DenseCapacityJoin SupertokenRooted
namespace SupertokenRooted
theorem nearby {n k : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (D : ℕ) (r : Fin n)
    (bound : ∀ X Y : C n (k-1) 2,∃ p : (supertoken_graph G (k-1) 2).Walk X Y,p.length ≤ D)
    (x y : region k r) (cx : ∀ v,pop univ x.val.val v ≤ 2) (cy : ∀ v,pop univ y.val.val v ≤ 2)
    (i : Fin k) (hx : x.val.val i=r ∨ G.Adj (x.val.val i) r)
    (hy : y.val.val i=r ∨ G.Adj (y.val.val i) r) :
    ∃ w : ((supertoken_graph G k 3).induce (region k r)).Walk x y,w.length ≤ D+2 := by
  classical
  let F := (univ : Finset (Fin k)).erase i
  have fc : F.card=k-1 := by simp [F]
  have rem : univ \ F={i} := by ext j; simp [F]
  let home (_ : Fin k) := r
  have popR (v : Fin n) : pop (univ \ F) home v=(if v=r then 1 else 0) := by
    rw [rem]; by_cases eq : v=r
    · subst v; simp [pop,home]
    · simp [pop,home,eq,Ne.symm eq]
  let H := liftHom G F home 2 1 (fun v => by rw [popR]; split <;> decide)
  let K : supertoken_graph G F.card 2 →g (supertoken_graph G k 3).induce (region k r) :=
    { toFun := fun z => ⟨H z,fun v => by
        change pop univ (fill F home z.val) v ≤ _
        rw [fullCount,popR]
        exact Nat.add_le_add_right (z.property v) _⟩
      map_rel' := fun a => H.map_adj a }
  let T (z : region k r) (cap : ∀ v,pop univ z.val.val v ≤ 2) :=
    trim F z.val.val 2 (fun v => (card_le_card (filter_subset_filter _ (subset_univ F))).trans (cap v))
  have coord (z : region k r) (cap : ∀ v,pop univ z.val.val v ≤ 2) (j : Fin k) :
      (K (T z cap)).val.val j=if j=i then r else z.val.val j := by
    change fill F home (T z cap).val j=_
    by_cases h : j=i
    · subst j; simp [F,fill,home]
    · have mem : j∈F := by simp [F,h]
      simp [fill,mem,T,trim,reconstruct F z.val.val,h]
  have start (z : region k r) (cap : ∀ v,pop univ z.val.val v ≤ 2)
      (near : z.val.val i=r ∨ G.Adj (z.val.val i) r) :
      ∃ p : ((supertoken_graph G k 3).induce (region k r)).Walk z (K (T z cap)),p.length ≤ 1 := by
    rcases near with eq|ad
    · have same : z=K (T z cap) := by
        apply Subtype.ext; apply Subtype.ext; funext j
        rw [coord z cap j]; by_cases e : j=i <;> simp [e,eq]
      exact ⟨Walk.nil.copy rfl same,by simp⟩
    · have edge : ((supertoken_graph G k 3).induce (region k r)).Adj z (K (T z cap)) := by
        refine ⟨i,?_,?_⟩
        · change G.Adj _ ((K (T z cap)).val.val i); rw [coord z cap i,if_pos rfl]; exact ad
        · intro j ne; change z.val.val j=(K (T z cap)).val.val j; rw [coord z cap j,if_neg ne]
      exact ⟨Walk.cons edge Walk.nil,by simp⟩
  obtain ⟨a,ha⟩ := start x cx hx
  obtain ⟨b,hb⟩ := start y cy hy
  have reduced : ∀ X Y : C n F.card 2,∃ p : (supertoken_graph G F.card 2).Walk X Y,p.length ≤ D := by rwa [fc]
  obtain ⟨p,hp⟩ := reduced (T x cx) (T y cy)
  exact ⟨(a.append (p.map K)).append b.reverse,by simp; omega⟩
end SupertokenRooted

theorem supertoken_graph_two_full_layers_from_local_one_vacancy {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (m : ℕ) (hm : 2 ≤ m)
    (cover : ∀ r : Fin n,∃ N : Finset (Fin n),n<2*N.card ∧ ∀ v∈N,v=r ∨ G.Adj v r)
    (base : ∀ x y : C n (n*2-1) 2,∃ p : (supertoken_graph G (n*2-1) 2).Walk x y,p.length ≤ (n*2-1)*m) :
    SupertokenRooted.doubleRoute G m := by
  classical
  intro r X Y xu yu
  obtain ⟨N,size,close⟩ := cover r
  let labels (f : Fin (n*2)→Fin n) := univ.filter fun i => f i∈N
  have count (f : Fin (n*2)→Fin n) (same : ∀ v,pop univ f v=2) : (labels f).card=N.card*2 := by
    have eq : (labels f).card=∑ v∈N,pop univ f v := by
      simp only [labels,pop,card_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      by_cases hit : f i∈N <;> simp [hit,eq_comm]
    rw [eq]; simp [same]
  have xct := count X.val.val xu
  have yct := count Y.val.val yu
  have hit : ∃ i,i∈labels X.val.val ∧ i∈labels Y.val.val := by
    by_contra! no
    have dis : Disjoint (labels X.val.val) (labels Y.val.val) := disjoint_left.mpr no
    have ub := card_le_univ ((labels X.val.val)∪(labels Y.val.val))
    rw [card_union_of_disjoint dis,xct,yct,Fintype.card_fin] at ub; omega
  obtain ⟨i,ix,iy⟩ := hit
  obtain ⟨p,hp⟩ := nearby G _ r base X Y (fun v => (xu v).le) (fun v => (yu v).le) i
    (close _ (mem_filter.mp ix).2) (close _ (mem_filter.mp iy).2)
  have eq : n*2=(n*2-1)+1 := by have := NeZero.pos n; omega
  have budget := congrArg (·*m) eq; rw [Nat.add_mul,one_mul] at budget
  exact ⟨p,by omega⟩

theorem supertoken_five_cycle_two_full_layers_from_one_vacancy
    (base : ∀ x y : C 5 9 2,∃ p : (supertoken_graph (cycleGraph 5) 9 2).Walk x y,p.length ≤ 18) :
    SupertokenRooted.doubleRoute (cycleGraph 5) 2 := by
  apply supertoken_graph_two_full_layers_from_local_one_vacancy (cycleGraph 5) 2 (by decide) _ base
  intro r
  refine ⟨{r,r+1,r-1},by fin_cases r <;> decide,?_⟩
  intro v mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with eq|eq|eq
  · exact Or.inl eq
  · exact Or.inr ((cycleGraph 5).adj_symm ((SupertokenBarriers.step_cases (by decide) _ _).mpr (Or.inl eq)))
  · exact Or.inr ((cycleGraph 5).adj_symm ((SupertokenBarriers.step_cases (by decide) _ _).mpr (Or.inr eq)))
