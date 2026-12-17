import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# ordered_changes_teaching_and_stable

Topic: learning   Node: 505f4b9969d5

Provenance: original. Related work: OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. ALT 2023, Tournaments, Johnson Graphs and NC-Teaching, Theorems 20 and 21 and Open Problem 2 (arXiv:2205.02792), asks for better bounds on the maximum class size. Count distinct words obtained by toggling at p selected positions with either starting bit. Teach the earliest appearance of each rank, omitting rank zero only when the last rank appears and determines the initial bit. The learner repeats the latest observed label and retains one first example per observed rank.

For p ≥ 1 on any finite linearly ordered domain X of size n, let H contain exactly the binary functions w of the following form. There is a starting bit b and a nondecreasing integer rank r(x) between 0 and p, with w(x) equal to b for even rank and its complement for odd rank. Then H has at least 2 C(n,p) members, has projected no-clash teaching with budget p and admits stable compression of size p+1. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each sample consistent with some member of the class. Some subset of at most k labeled examples preserves this prediction under every deletion of other examples. The prediction may lie outside the class.
-/

open Finset
namespace ChangeClass
open scoped Classical
noncomputable section
variable {X : Type*} [LinearOrder X] {p : ℕ}
def valAt (b : Bool) (n : ℕ) : Bool := if Even n then b else !b
def words (X : Type*) [LinearOrder X] (p : ℕ) : Set (X → Bool) :=
  {w | ∃ (b : Bool) (r : X → ℕ), Monotone r ∧ (∀ x, r x ≤ p) ∧ ∀ x, w x=valAt b (r x)}
def level (B : Finset X) (x : X) := (B.filter fun y => y≤x).card
lemma mono (B : Finset X) : Monotone (level B) := by
  intro x y h
  exact card_le_card (fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,((mem_filter.mp e).2).trans h⟩)
lemma read_le {B D : Finset X} {b : Bool} (eq : ∀ x, valAt b (level B x)=valAt b (level D x)) :
    B ⊆ D := by
  by_contra t
  let U := (B \ D) ∪ (D \ B)
  have ne : U.Nonempty := by
    obtain ⟨x,hx,gx⟩ := not_subset.mp t
    exact ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨hx,gx⟩)⟩
  let m := U.min' ne
  have u : m∈U := min'_mem _ _
  have e : B.filter (· < m)=D.filter (· < m) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨by
        by_contra n
        exact (not_le.mpr h.2) (min'_le U i (mem_union_left _ (mem_sdiff.mpr ⟨h.1,n⟩))),h.2⟩,
      fun h => ⟨by
        by_contra n
        exact (not_le.mpr h.2) (min'_le U i (mem_union_right _ (mem_sdiff.mpr ⟨h.1,n⟩))),h.2⟩⟩
  have c (A : Finset X) : level A m=(A.filter (· < m)).card+if m∈A then 1 else 0 := by
    by_cases h : m∈A
    · have z : A.filter (· ≤ m)=insert m (A.filter (· < m)) := by
        ext j
        by_cases q : j=m
        · simp [q,h]
        simp [q,le_iff_lt_or_eq]
      rw [level,z,card_insert_of_notMem (by simp),if_pos h]
    have z : A.filter (· ≤ m)=A.filter (· < m) := by
      ext j
      by_cases q : j=m
      · simp [q,h]
      simp [q,le_iff_lt_or_eq]
    rw [level,z,if_neg h,add_zero]
  have z := eq m
  rw [c B,c D,e] at z
  have d (n : ℕ) : valAt b (n+1) ≠ valAt b n := by
    unfold valAt
    simp only [Nat.even_add_one]
    by_cases q : Even n <;> cases b <;> simp [q]
  rcases mem_union.mp u with h|h
  · obtain ⟨a,t⟩ := mem_sdiff.mp h
    rw [if_pos a,if_neg t,add_zero] at z
    exact d _ z
  obtain ⟨a,t⟩ := mem_sdiff.mp h
  rw [if_neg t,if_pos a,add_zero] at z
  exact d _ z.symm

lemma many [Fintype X] (hp : 1≤p) : 2*(Fintype.card X).choose p ≤ (words X p).ncard := by
  let F : Bool × Finset X → X → Bool := fun d x => valAt d.1 (level d.2 x)
  let B := (univ : Finset Bool) ×ˢ (univ : Finset X).powersetCard p
  have e : B.card=2*(Fintype.card X).choose p := by
    rw [card_product,card_powersetCard,card_univ,card_univ,Fintype.card_bool]
  rw [←e,←Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (Set.toFinite _)
  · rintro ⟨b,A⟩ h
    have s := (mem_powersetCard.mp (mem_product.mp h).2).2
    exact ⟨b,level A, mono A,fun x => (card_filter_le _ _).trans s.le,fun x => rfl⟩
  rintro ⟨b,A⟩ h ⟨c,D⟩ g q
  have s : A.card=p := (mem_powersetCard.mp (mem_product.mp h).2).2
  have t : D.card=p := (mem_powersetCard.mp (mem_product.mp g).2).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  let m := (univ : Finset X).max' ⟨x,mem_univ _⟩
  have v (Y : Finset X) : level Y m=Y.card := by
    exact congrArg Finset.card (filter_true_of_mem (fun j _ => le_max' univ j (mem_univ _)))
  have eq : ∀ y, valAt b (level A y)=valAt c (level D y) := congrFun q
  have r := eq m
  rw [v,v,s,t] at r
  have en : b=c := by
    unfold valAt at r
    split at r <;> simpa using r
  subst c
  rw [eq_of_subset_of_card_le (read_le eq) (by omega)]

variable [Fintype X]
def marks (r : X → ℕ) (p : ℕ) : Finset X :=
  univ.filter fun x => (∀ y, y < x → r y < r x) ∧ (r x≠0 ∨ ¬∃ y, r y=p)
lemma mark_count {r : X → ℕ} (l : ∀ x, r x ≤ p) : (marks r p).card≤p := by
  let bad := if ∃ y, r y=p then 0 else p
  have e : (range (p+1) |>.erase bad).card=p := by
    rw [card_erase_of_mem (by simp [bad];split <;> omega),card_range,Nat.add_sub_cancel]
  apply le_trans _ e.le
  apply card_le_card_of_injOn r
  · intro x hx
    have g := (mem_filter.mp hx).2.2
    exact mem_erase.mpr ⟨by
      unfold bad
      split
      · exact g.resolve_right (not_not.mpr (by assumption))
      · rename_i t
        exact fun q => t ⟨x,q⟩,mem_range.mpr (Nat.lt_succ_of_le (l x))⟩
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((ne_of_lt ((mem_filter.mp hy).2.1 x h)) eq)
  · exact h
  exact False.elim ((ne_of_lt ((mem_filter.mp hx).2.1 y h)) eq.symm)

lemma locate {r : X → ℕ} (m : Monotone r) {x : X} (g : r x≠0 ∨ ¬∃ y, r y=p) :
    ∃ i ∈ marks r p, i≤x ∧ r i=r x := by
  let S := univ.filter fun y => r y=r x
  have ne : S.Nonempty := ⟨x,by simp [S]⟩
  let i := S.min' ne
  have e : r i=r x := (mem_filter.mp (min'_mem S ne)).2
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_,by rwa [e]⟩,min'_le S x (by simp [S]),e⟩
  intro y hy
  refine lt_of_le_of_ne (m hy.le) ?_
  intro q
  exact (not_le.mpr hy) (min'_le S y (mem_filter.mpr ⟨mem_univ _,q.trans e⟩))

lemma determine (hp : 1≤p) {r s : X → ℕ} (m : Monotone r) (n : Monotone s)
    (l : ∀ x, r x≤p) (k : ∀ x, s x≤p) {b c : Bool}
    (e : ∀ i ∈ marks r p ∪ marks s p, valAt b (r i)=valAt c (s i)) (x : X) :
    valAt b (r x)=valAt c (s x) := by
  let U := (marks r p ∪ marks s p).filter (· ≤ x)
  have const {a : X → ℕ} (o : Monotone a) (h : marks a p ⊆ marks r p ∪ marks s p)
      (i : X) (hi : i≤x) (mx : ∀ j ∈ U, j ≤ i) : a i=a x := by
    apply le_antisymm (o hi)
    by_cases z : a x=0
    · rw [z];exact Nat.zero_le _
    obtain ⟨j,hj,jx,q⟩ := locate (p:=p) o (Or.inl z)
    rw [←q]
    exact o (mx j (mem_filter.mpr ⟨h hj,jx⟩))
  by_cases v : U.Nonempty
  · let i := U.max' v
    obtain ⟨j,t⟩ := mem_filter.mp (max'_mem U v)
    have y := e i j
    rwa [const m subset_union_left i t (fun _ hj => le_max' _ _ hj),
      const n subset_union_right i t (fun _ hj => le_max' _ _ hj)] at y
  have absent {a : X → ℕ} (o : Monotone a) (h : marks a p ⊆ marks r p ∪ marks s p) :
      a x=0 ∧ ∃ y,a y=p := by
    have z : ¬ (a x≠0 ∨ ¬∃ y, a y=p) := by
      intro q
      obtain ⟨i,hi,ix,_⟩ := locate o q
      exact v ⟨i,mem_filter.mpr ⟨h hi,ix⟩⟩
    push Not at z
    exact z
  obtain ⟨a,i,ri⟩ := absent m subset_union_left
  obtain ⟨d,j,sj⟩ := absent n subset_union_right
  obtain ⟨u,hu,_,ru⟩ := locate (p:=p) m (x:=i) (Or.inl (by omega))
  obtain ⟨v,hv,_,sv⟩ := locate (p:=p) n (x:=j) (Or.inl (by omega))
  have g : valAt b p=valAt c p := by
    rcases le_total u v with t|t
    · have q := e v (mem_union_right _ hv)
      rwa [show r v=p by have := m t;have := l v;omega,sv,sj] at q
    have q := e u (mem_union_left _ hu)
    rwa [show s u=p by have := n t;have := k u;omega,ru,ri] at q
  have bc : b=c := by unfold valAt at g;split at g <;> simpa using g
  rw [a,d,bc]

lemma projected (hp : 1≤p) : has_trace_no_clash_teaching (words X p) p := by
  intro U
  have key (w : U → Bool) : ∃ (b : Bool) (r : U → ℕ), w ∈ U.restrict '' words X p →
      Monotone r ∧ (∀ x, r x ≤ p) ∧ ∀ x, w x=valAt b (r x) := by
    by_cases h : w∈U.restrict '' words X p
    · obtain ⟨g,⟨b,r,m,l,e⟩,rfl⟩ := h
      exact ⟨b,fun x => r x.1,fun _ => ⟨fun _ _ t => m t,fun x => l x.1,fun x => e x.1⟩⟩
    exact ⟨false,fun _ => 0,fun q => absurd q h⟩
  choose b r h using key
  refine ⟨fun w => marks (r w) p,fun w hw => mark_count (h w hw).2.1,?_⟩
  intro v hv w hw ne
  by_contra! z
  apply ne
  funext x
  rw [(h v hv).2.2,(h w hw).2.2]
  apply determine hp (h v hv).1 (h w hw).1 (h v hv).2.1 (h w hw).2.1
  intro i hi
  rw [←(h v hv).2.2,←(h w hw).2.2]
  exact z i (mem_union.mp hi)

def predicted (S : Finset (X × Bool)) (x : X) : Bool :=
  decide (∃ e ∈ S, e.1≤x ∧ e.2=true ∧ ∀ d ∈ S, d.1≤x → d.1≤e.1)
lemma stable : has_stable_sample_compression (words X p) (p+1) := by
  refine ⟨predicted,?_⟩
  rintro S ⟨w,⟨b,r,m,l,v⟩,fit⟩
  have eq {e d : X × Bool} (he : e∈S) (hd : d∈S) (t : r e.1=r d.1) : e.2=d.2 := by
    rw [←fit e he,←fit d hd,v,v,t]
  constructor
  · intro e he
    apply Bool.eq_iff_iff.mpr
    rw [predicted,decide_eq_true_eq]
    constructor
    · rintro ⟨d,hd,le,d2,q⟩
      exact (eq he hd (congrArg r (le_antisymm (q e he le_rfl) le))).trans d2
    intro u
    exact ⟨e,he,le_rfl,u,fun _ _ z => z⟩
  let C := S.filter fun e => ∀ d∈S, r d.1=r e.1 → e.1≤d.1
  have small : C.card≤p+1 := by
    calc
      _ ≤ (range (p+1)).card := by
        apply card_le_card_of_injOn (fun d => r d.1)
        · intro d _
          exact mem_range.mpr (Nat.lt_succ_of_le (l _))
        intro d hd e he u
        obtain ⟨ds,dm⟩ := mem_filter.mp hd
        obtain ⟨es,em⟩ := mem_filter.mp he
        exact Prod.ext (le_antisymm (dm e es (Eq.symm u)) (em d ds u)) (eq ds es u)
      _ = _ := card_range _
  refine ⟨C, filter_subset _ _, small,?_⟩
  intro R low high
  funext x
  let M := S.filter fun d => d.1 ≤ x
  by_cases t : M.Nonempty
  · obtain ⟨d,hd,best⟩ := exists_max_image M Prod.fst t
    obtain ⟨ds,dx⟩ := mem_filter.mp hd
    let L := S.filter fun e => r e.1=r d.1
    obtain ⟨e,he,u⟩ := exists_min_image L Prod.fst ⟨d,mem_filter.mpr ⟨ds,rfl⟩⟩
    obtain ⟨es,tie⟩ := mem_filter.mp he
    have ec : e∈C := mem_filter.mpr ⟨es,fun j js jr => u j (mem_filter.mpr ⟨js,jr.trans tie⟩)⟩
    have ex : e.1≤x := (u d (mem_filter.mpr ⟨ds,rfl⟩)).trans dx
    have answer (V : Finset (X × Bool)) (ev : e ∈ V) (sub : V⊆S) : predicted V x=d.2 := by
      let N := V.filter fun j => j.1≤x
      obtain ⟨a,ha,z⟩ := exists_max_image N Prod.fst ⟨e,mem_filter.mpr ⟨ev,ex⟩⟩
      obtain ⟨av,ax⟩ := mem_filter.mp ha
      have outEq {c : X × Bool} (cv : c∈V) (cx : c.1≤x) (q : e.1≤c.1) : c.2=d.2 := by
        refine eq (sub cv) ds (le_antisymm (m (best c (mem_filter.mpr ⟨sub cv,cx⟩))) ?_)
        exact tie.symm.le.trans (m q)
      apply Bool.eq_iff_iff.mpr
      rw [predicted,decide_eq_true_eq]
      constructor
      · rintro ⟨c,cv,cx,v,q⟩
        exact (outEq cv cx (q e ev ex)).symm.trans v
      intro g
      exact ⟨a,av,ax,(outEq av ax (z e (mem_filter.mpr ⟨ev,ex⟩))).trans g,
        fun j jv jx => z j (mem_filter.mpr ⟨jv,jx⟩)⟩
    exact (answer R (low ec) high).trans (answer S es Subset.rfl).symm
  have empty (V : Finset (X × Bool)) (sub : V⊆S) : predicted V x=false := by
    rw [predicted,decide_eq_false_iff_not]
    rintro ⟨e,he,ex,_⟩
    exact t ⟨e,mem_filter.mpr ⟨sub he,ex⟩⟩
  exact (empty R high).trans (empty S Subset.rfl).symm
end
end ChangeClass

open ChangeClass in

theorem ordered_changes_teaching_and_stable (X : Type*) [LinearOrder X] [Fintype X]
    (p : ℕ) (hp : 1≤p) :
    let H := {w : X → Bool | ∃ (b : Bool) (r : X → ℕ), Monotone r ∧ (∀ x, r x ≤ p) ∧
      ∀ x, w x=(if Even (r x) then b else !b)}
    2*(Fintype.card X).choose p ≤ H.ncard ∧ has_trace_no_clash_teaching H p ∧
      has_stable_sample_compression H (p+1) := by
  exact ⟨many hp,projected hp,stable⟩
