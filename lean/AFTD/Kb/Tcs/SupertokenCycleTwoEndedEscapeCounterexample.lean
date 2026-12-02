import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_two_ended_escape_counterexample

Topic: graphs   Node: c884f682ebd7

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

On the seven-cycle with capacity two there are four-label endpoints whose only full sites can each be cleared immediately by a shortest-direction move, in both forward and reverse time. The coordinate distances sum to six and the graph distance is seven.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace SupertokenBarriers
variable {n k s : ℕ} [NeZero n]
abbrev load (x : Fin k → Fin n) (v : Fin n) := (univ.filter fun i => x i=v).card
abbrev C (n k s : ℕ) := {x : Fin k → Fin n // ∀ v, load x v ≤ s}
def coord (u v : Fin n) := min (u-v).val (v-u).val

private theorem step_count (x : Fin k → Fin n) (i : Fin k) (w v : Fin n) :
    load (Function.update x i w) v + (if x i = v then 1 else 0) =
    load x v + (if w = v then 1 else 0) := by
  classical
  simp only [load,card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) = (if x j = v then 1 else 0) := by
    intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

theorem step_cases (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ v=u+1 ∨ v=u-1 := by
  have one : (1 : Fin n).val = 1 := by simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [cycleGraph_adj']
  constructor
  · rintro (h|h)
    · exact Or.inr (eq_sub_iff_add_eq.mpr (by
        have hh := sub_eq_iff_eq_add'.mp (Fin.ext (h.trans one.symm))
        simpa [add_comm] using hh.symm))
    · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (h.trans one.symm)))
  · rintro (rfl|rfl)
    · exact Or.inr (by simpa only [add_sub_cancel_left] using one)
    · exact Or.inl (by simpa only [sub_sub_cancel] using one)

theorem unroll {x z : C n k s} (h : (supertoken_graph (cycleGraph n) k s).Adj x z) :
    ∃ i, (cycleGraph n).Adj (x.val i) (z.val i) ∧
      z.val=Function.update x.val i (z.val i) ∧ load x.val (z.val i) < s := by
  classical
  obtain ⟨i,adj,rest⟩ := h
  have eq : z.val=Function.update x.val i (z.val i) := by
    funext j
    by_cases ji : j=i
    · subst j; simp
    · simp [Function.update_of_ne ji,rest j ji]
  have hh := step_count x.val i (z.val i) (z.val i)
  rw [←eq,if_neg adj.ne,if_pos rfl] at hh
  have cap := z.property (z.val i)
  exact ⟨i,adj,eq,by omega⟩

private theorem sum_step (f : Fin k → Fin n → ℕ) (x z : C n k s)
    (h : (supertoken_graph (cycleGraph n) k s).Adj x z)
    (lip : ∀ i u v, (cycleGraph n).Adj u v → f i u ≤ f i v+1) :
    ∑ j, f j (x.val j) ≤ (∑ j, f j (z.val j))+1 := by
  classical
  obtain ⟨i,ha,eq⟩ := h
  have dec (g : Fin k→ℕ) : (∑ j, g j)=(∑ j ∈ univ.erase i, g j)+g i :=
    (sum_erase_add _ g (mem_univ i)).symm
  rw [dec (fun j => f j (x.val j)),dec (fun j => f j (z.val j))]
  have e : ∑ j ∈ univ.erase i, f j (x.val j)=∑ j ∈ univ.erase i, f j (z.val j) :=
    sum_congr rfl (fun j hj => congrArg (f j) (eq j (ne_of_mem_erase hj)))
  rw [e]
  have := lip i _ _ ha
  omega

theorem low (f : Fin k → Fin n → ℕ) (y : C n k s)
    (atEnd : ∀ i, f i (y.val i)=0) (lip : ∀ i u v, (cycleGraph n).Adj u v → f i u ≤ f i v+1)
    {x : C n k s} (p : (supertoken_graph (cycleGraph n) k s).Walk x y) :
    ∑ j, f j (x.val j) ≤ p.length := by
  induction p with
  | nil => simp [atEnd]
  | cons h p ih =>
    have bound := ih atEnd
    have := sum_step f _ _ h lip
    simp only [Walk.length_cons]
    omega

private def search (s : ℕ) (f : Fin k → Fin n → ℕ) (y : Fin k → Fin n) :
    ℕ → (Fin k → Fin n) → Bool
  | 0, x => decide (x=y)
  | b+1, x =>
      decide ((∑ j, f j (x j)) ≤ b+1) &&
      (decide (x=y) || (List.finRange k).any (fun i =>
        [x i+1,x i-1].any (fun w => decide (load x w < s) && search s f y b (Function.update x i w))))

private theorem search_walk (hn : 2 ≤ n) (f : Fin k → Fin n → ℕ) (y : C n k s)
    (atEnd : ∀ i, f i (y.val i)=0) (lip : ∀ i u v, (cycleGraph n).Adj u v → f i u ≤ f i v+1)
    (B : ℕ) (x : C n k s) (p : (supertoken_graph (cycleGraph n) k s).Walk x y) (h : p.length ≤ B) :
    search s f y.val B x.val=true := by
  induction B generalizing x with
  | zero =>
    cases p with
    | nil => simp [search]
    | cons _ _ => simp at h
  | succ B ih =>
    have lb := (low f y atEnd lip p).trans h
    simp only [search,decide_eq_true lb,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    cases p with
    | nil => exact Or.inl rfl
    | @cons z t q a w =>
      obtain ⟨i,adj,eq,free⟩ := unroll a
      apply Or.inr
      rw [List.any_eq_true]
      refine ⟨i,by simp,?_⟩
      rw [List.any_eq_true]
      refine ⟨t.val i,?_,?_⟩
      · simpa using (step_cases hn _ _).mp adj
      · simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨free,by rw [←eq]; exact ih t w (by simpa using h)⟩

private theorem walk_search (hn : 2 ≤ n) (f : Fin k → Fin n → ℕ) (y : C n k s)
    (B : ℕ) (x : C n k s) (h : search s f y.val B x.val=true) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y, p.length ≤ B := by
  induction B generalizing x with
  | zero =>
    have eq : x=y := Subtype.ext (by simpa [search] using h)
    subst y; exact ⟨.nil,by simp⟩
  | succ B ih =>
    simp only [search,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
    rcases h.2 with e|⟨i,_,w,ww,free,rec⟩
    · have eq : x=y := Subtype.ext e
      subst y; exact ⟨.nil,by simp⟩
    · let z : C n k s := ⟨Function.update x.val i w,by
        intro v
        have hh := step_count x.val i w v
        have hv := x.property v
        split_ifs at hh with a b b <;> subst_vars <;> omega⟩
      have ha : (cycleGraph n).Adj (x.val i) w := (step_cases hn _ _).mpr (by simpa using ww)
      have ad : (supertoken_graph (cycleGraph n) k s).Adj x z := ⟨i,by simpa [z] using ha,
        fun j ji => by simp [z,Function.update_of_ne ji]⟩
      obtain ⟨p,hp⟩ := ih z rec
      exact ⟨.cons ad p,by simp; omega⟩

theorem witness (hn : 2 ≤ n) (x y : C n k s) (b : ℕ)
    (unit : ∀ i (u : Fin n), coord u (y.val i) ≤ coord (u+1) (y.val i)+1 ∧
                              coord u (y.val i) ≤ coord (u-1) (y.val i)+1)
    (no : search s (fun i u => coord u (y.val i)) y.val b x.val=false)
    (yes : search s (fun i u => coord u (y.val i)) y.val (b+1) x.val=true) :
    (∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y, p.length=b+1) ∧
      ∀ p : (supertoken_graph (cycleGraph n) k s).Walk x y, b < p.length := by
  have lower (p : (supertoken_graph (cycleGraph n) k s).Walk x y) : b < p.length := by
    by_contra! h
    have e := search_walk hn (fun i u => coord u (y.val i)) y (fun i => by simp [coord]) (by
      intro i u v ha
      rcases (step_cases hn _ _).mp ha with rfl|rfl
      · exact (unit i u).1
      · exact (unit i u).2) b x p h
    simp [no] at e
  obtain ⟨p,hp⟩ := walk_search hn _ y (b+1) x yes
  exact ⟨⟨p,by have := lower p; omega⟩,lower⟩

end SupertokenBarriers

theorem supertoken_cycle_two_ended_escape_counterexample :
    let x : {g : Fin 4→Fin 7 // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![1,1,0,6],by decide⟩
    let y : {g : Fin 4→Fin 7 // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,0,1,2],by decide⟩
    let gap (a b : Fin 7) := min (a-b).val (b-a).val
    let clear (a b : Fin 4→Fin 7) := ∀ v, (Finset.univ.filter fun i => a i=v).card=2 →
      ∃ i w, a i=v ∧ (w=v+1 ∨ w=v-1) ∧ (Finset.univ.filter fun j => a j=w).card < 2 ∧
        gap w (b i)+1=gap v (b i)
    clear x.val y.val ∧ clear y.val x.val ∧ (∑ i, gap (x.val i) (y.val i))=6 ∧
      (supertoken_graph (SimpleGraph.cycleGraph 7) 4 2).dist x y=7 := by
  dsimp only
  refine ⟨by decide,by decide,by decide,?_⟩
  let x : SupertokenBarriers.C 7 4 2 := ⟨![1,1,0,6],by decide⟩
  let y : SupertokenBarriers.C 7 4 2 := ⟨![0,0,1,2],by decide⟩
  obtain ⟨⟨p,hp⟩,all⟩ := SupertokenBarriers.witness (by decide) x y 6 (by decide) (by decide) (by decide)
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have := all q
  have := SimpleGraph.dist_le p
  change (supertoken_graph (cycleGraph 7) 4 2).dist x y=7
  omega
