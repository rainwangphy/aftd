import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeAttachPendantPathIsTree

/-!
# terminal_graft_metric_hull_exact_decomposition

Topic: graphs   Node: 586178a7845f

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

After attaching arbitrary labelled pendant leaves to any finite connected graph, the metric interval hull of at least two points consists exactly of the old hull of their projections together with the selected new leaves.
-/

open Finset SimpleGraph
namespace GraftLeaves
variable {V I : Type*}
def graph (G : SimpleGraph V) (f : I → V) : SimpleGraph (V ⊕ I) where
  Adj
    | .inl x,.inl y => G.Adj x y
    | .inl x,.inr j => x=f j
    | .inr i,.inl y => f i=y
    | .inr _,.inr _ => False
  symm := ⟨by rintro (x|i) (y|j) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (x|i); exacts [G.loopless.irrefl x,id]⟩

def foot (f : I → V) : V ⊕ I → V := Sum.elim id f
def height : V ⊕ I → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

noncomputable def metric [DecidableEq I] (G : SimpleGraph V) (f : I → V) :
    V ⊕ I → V ⊕ I → ℕ
  | .inl x,.inl y => G.dist x y
  | .inl x,.inr j => G.dist x (f j)+1
  | .inr i,.inl y => G.dist (f i) y+1
  | .inr i,.inr j => if i=j then 0 else G.dist (f i) (f j)+2

private theorem lower {U} {H : SimpleGraph U} {y : U} (d : U → ℕ) (dz : d y=0)
    (lip : ∀ i j,H.Adj i j → d i≤d j+1) {x : U} (w : H.Walk x y) : d x≤w.length := by
  generalize hy : y=z at w
  induction w with
  | nil => subst_vars; simpa using dz.le
  | cons h p ih =>
    have := lip _ _ h
    have := ih hy
    simp only [Walk.length_cons]; omega

private theorem realize {U} {H : SimpleGraph U} (d : U → U → ℕ)
    (zero_ : ∀ y,d y y=0) (lip : ∀ i j,H.Adj i j → ∀ y,d i y≤d j y+1)
    (step : ∀ i y,i≠y → ∃ j,H.Adj i j ∧ d j y<d i y) :
    H.Preconnected ∧ ∀ i y,H.dist i y=d i y := by
  have paths (i y : U) : ∃ w : H.Walk i y,w.length≤d i y := by
    generalize eq : d i y=n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases e : i=y
      · subst i; exact ⟨.nil,Nat.zero_le _⟩
      obtain ⟨j,hj,lt⟩ := step i y e
      obtain ⟨p,hp⟩ := ih (d j y) (eq ▸ lt) j rfl
      exact ⟨.cons hj p,by simp only [Walk.length_cons]; omega⟩
  have pre : H.Preconnected := fun x y => ⟨(paths x y).choose⟩
  refine ⟨pre,fun i y => le_antisymm ?_ ?_⟩
  · obtain ⟨p,h⟩:=paths i y
    exact (SimpleGraph.dist_le p).trans h
  · obtain ⟨p,h⟩:=(pre i y).exists_walk_length_eq_dist
    rw [←h]; exact lower (fun v => d v y) (zero_ y) (fun v w h => lip v w h y) p

theorem geometry [DecidableEq I] (G : SimpleGraph V) (f : I → V) (hc : G.Connected) :
    (graph G f).Connected ∧ ∀ x y,(graph G f).dist x y=metric G f x y := by
  have triangle (i j y : V) (h : G.Adj i j) : G.dist i y≤G.dist j y+1 := by
    have eq := dist_eq_one_iff_adj.mpr h
    have := @SimpleGraph.Connected.dist_triangle _ G i j y hc
    omega
  have next (x y : V) (h : x≠y) : ∃ z,G.Adj x z ∧ G.dist z y<G.dist x y := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
    cases p with
    | nil => exact False.elim (h rfl)
    | cons adj p =>
      exact ⟨_,adj,by have := SimpleGraph.dist_le p; simp only [Walk.length_cons] at hp; omega⟩
  have spec : (graph G f).Preconnected ∧ ∀ x y,(graph G f).dist x y=metric G f x y := by
    apply realize
    · rintro (x|i) <;> simp [metric]
    · rintro (x|i) (z|j) h (y|k)
      all_goals dsimp [graph] at h <;> dsimp [metric]
      · exact triangle x z y h
      · have := triangle x z (f k) h; omega
      · subst x; omega
      · subst x; split_ifs with e
        · subst k; simp
        · omega
      · subst z; omega
      · subst z; split_ifs <;> omega
    · rintro (x|i) (y|j) ne
      · obtain ⟨z,h,l⟩:=next x y (fun e => ne (congrArg Sum.inl e))
        exact ⟨.inl z,h,l⟩
      · by_cases e:x=f j
        · subst x; exact ⟨.inr j,rfl,by simp [metric]⟩
        · obtain ⟨z,h,l⟩:=next x (f j) e
          exact ⟨.inl z,h,by dsimp [metric]; omega⟩
      · exact ⟨.inl (f i),rfl,by dsimp [metric]; omega⟩
      · have e : i≠j := fun h => ne (congrArg Sum.inr h)
        exact ⟨.inl (f i),rfl,by simp [metric,e]⟩
  letI : Nonempty V := hc.nonempty
  exact ⟨⟨spec.1⟩,spec.2⟩

theorem isTree [Fintype V] [Fintype I] (G : SimpleGraph V) (f : I → V) (ht : G.IsTree) :
    (graph G f).IsTree := by
  classical
  let H:=graph G f
  have hc : H.Connected := (geometry G f ht.connected).1
  let core:=G.edgeFinset.image (Sym2.map (Sum.inl : V → V⊕I))
  let extra:=univ.image (fun i : I => s(Sum.inl (f i),Sum.inr i))
  have sub : H.edgeFinset ⊆ core∪extra := by
    intro e h
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at h
      rcases x with x|i <;> rcases y with y|j
      · exact mem_union_left _ (mem_image.mpr ⟨s(x,y),SimpleGraph.mem_edgeFinset.mpr (show G.Adj x y from h),rfl⟩)
      · obtain rfl : x=f j := h
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
      · obtain rfl : f i=y := h
        apply mem_union_right
        simpa only [Sym2.eq_swap] using (mem_image_of_mem (fun j : I => s(Sum.inl (f j),Sum.inr j)) (mem_univ i))
      · exact False.elim h
  have ub : H.edgeFinset.card≤G.edgeFinset.card+Fintype.card I :=
    (card_le_card sub).trans ((card_union_le core extra).trans (Nat.add_le_add card_image_le (by simpa [extra] using (card_image_le (s:=univ) (f:=fun i : I => s(Sum.inl (f i),Sum.inr i))))))
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have := ht.card_edgeFinset
  rw [Nat.card_eq_fintype_card,←H.edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_sum]
  omega

end GraftLeaves

open Finset SimpleGraph
namespace GraftLeaves
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

private theorem old_dist (G : SimpleGraph V) (f : I → V) (hc : G.Connected) (u : V⊕I) (y : V) :
    (graph G f).dist u (.inl y)=height u+G.dist (foot f u) y := by
  rw [(geometry G f hc).2]
  cases u <;> simp [metric,foot,height,Nat.add_comm]

private theorem distinct_dist (G : SimpleGraph V) (f : I → V) (hc : G.Connected) {u v : V⊕I} (ne:u≠v) :
    (graph G f).dist u v=height u+G.dist (foot f u) (foot f v)+height v := by
  rw [(geometry G f hc).2]
  rcases u with u|i <;> rcases v with v|j
  all_goals simp [metric,foot,height,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at ne ⊢
  simp [ne]; omega

private theorem to_leaf (G : SimpleGraph V) (f : I → V) (hc : G.Connected) (u : V⊕I) (i : I)
    (ne : u≠.inr i) :
    (graph G f).dist u (.inr i)=(graph G f).dist u (.inl (f i))+1 := by
  rw [distinct_dist G f hc ne,old_dist G f hc]
  rfl

theorem hull_leaf (G : SimpleGraph V) (f : I → V) (hc : G.Connected) (S : Finset (V⊕I)) (i : I) :
    .inr i∈tree_metric_hull (graph G f) S ↔ .inr i∈S := by
  classical
  refine ⟨fun h => ?_,fun hi => tree_metric_hull_extensive _ _ hi⟩
  obtain ⟨u,hu,v,hv,he⟩:=tree_metric_hull_mem.mp h
  by_contra bad
  have n1 : u≠.inr i := fun h => bad (h ▸ hu)
  have n2 : v≠.inr i := fun h => bad (h ▸ hv)
  rw [to_leaf G f hc u i n1,@SimpleGraph.dist_comm _ (graph G f) (.inr i) v,to_leaf G f hc v i n2,
      @SimpleGraph.dist_comm _ (graph G f) v (.inl (f i))] at he
  have := @SimpleGraph.Connected.dist_triangle _ (graph G f) u (.inl (f i)) v (geometry G f hc).1
  omega

theorem hull_core [DecidableEq V] (G : SimpleGraph V) (f : I → V) (hc : G.Connected)
    (S : Finset (V⊕I)) (size : 2≤S.card) (y : V) :
    .inl y∈tree_metric_hull (graph G f) S ↔ y∈tree_metric_hull G (S.image (foot f)) := by
  classical
  have paths {u v : V⊕I} (ne : u≠v) :
      ((graph G f).dist u (.inl y)+(graph G f).dist (.inl y) v=(graph G f).dist u v) ↔
      G.dist (foot f u) y+G.dist y (foot f v)=G.dist (foot f u) (foot f v) := by
    rw [distinct_dist G f hc ne,@SimpleGraph.dist_comm _ (graph G f) (.inl y) v,
      old_dist G f hc,old_dist G f hc,@SimpleGraph.dist_comm _ G (foot f v) y]
    omega
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,e⟩:=tree_metric_hull_mem.mp h
    apply tree_metric_hull_mem.mpr
    refine ⟨foot f u,mem_image_of_mem _ hu,foot f v,mem_image_of_mem _ hv,?_⟩
    by_cases ne:u=v
    · subst v
      rw [SimpleGraph.dist_self,@SimpleGraph.dist_comm _ (graph G f) (.inl y) u,old_dist G f hc] at e
      rw [SimpleGraph.dist_self,@SimpleGraph.dist_comm _ G y (foot f u)]
      omega
    · exact (paths ne).mp e
  · intro h
    obtain ⟨p,hp,q,hq,e⟩:=tree_metric_hull_mem.mp h
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hp
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hq
    by_cases ne:u=v
    · subst v
      have z : G.dist (foot f u) y=0 := by rw [SimpleGraph.dist_self] at e; omega
      have ey : foot f u=y := (hc.dist_eq_zero_iff).mp z
      have ex : ∃ v∈S,u≠v := by
        by_contra! none
        have sub : S⊆{u} := fun v hv => by simpa using (none v hv).symm
        have le:=card_le_card sub
        simp at le; omega
      obtain ⟨v,hv,ne⟩:=ex
      exact tree_metric_hull_mem.mpr ⟨u,hu,v,hv,(paths ne).mpr (by simp [←ey])⟩
    · exact tree_metric_hull_mem.mpr ⟨u,hu,v,hv,(paths ne).mpr e⟩

end GraftLeaves

open GraftLeaves Finset in
theorem terminal_graft_metric_hull_exact_decomposition {V I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq I] (G : SimpleGraph V) (f : I → V) (hc : G.Connected)
    (S : Finset (V⊕I)) (size : 2≤S.card) :
    tree_metric_hull (graph G f) S =
      (tree_metric_hull G (S.image (foot f))).disjSum (S.toRight) := by
  ext y
  rcases y with y|i
  · simpa using hull_core G f hc S size y
  · simpa using hull_leaf G f hc S i
