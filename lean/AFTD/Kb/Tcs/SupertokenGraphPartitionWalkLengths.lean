import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# supertoken_graph_partition_walk_lengths

Topic: graphs   Node: ab0f188f26f5

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

On any finite-site graph, suppose a partition of the labels fits capacities a and b at both endpoints. A walk of each group at its own capacity lifts to a full capacity-(a+b) walk of exactly the sum of their lengths.
-/

open SimpleGraph Finset TokenCycleBalanced
namespace DenseCapacityJoin
variable {k n : ℕ} [NeZero n]
abbrev ix (T : Finset (Fin k)) := T.orderEmbOfFin rfl
theorem subCount (T : Finset (Fin k)) (x : Fin k→Fin n) (v : Fin n) :
    TokenCycleBalanced.pop univ (fun i => x (ix T i)) v = TokenCycleBalanced.pop T x v := by
  classical
  let F := univ.filter fun i => x (ix T i)=v
  have e : F.map (ix T).toEmbedding=T.filter (fun i => x i=v) := by
    ext j
    constructor
    · intro hj; obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨T.orderEmbOfFin_mem rfl i,(mem_filter.mp hi).2⟩
    · intro hj
      let i := (T.orderIsoOfFin rfl).symm ⟨j,(mem_filter.mp hj).1⟩
      have eq : ix T i=j := by simp [ix,i,←Finset.coe_orderIsoOfFin_apply]
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp hj).2⟩,eq⟩
  exact (card_map _).symm.trans (congrArg card e)

def fill (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (i : Fin k) :=
  if h : i∈T then u ((T.orderIsoOfFin rfl).symm ⟨i,h⟩) else y i
theorem onIx (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (i : Fin T.card) :
    fill T y u (ix T i)=u i := by simp [fill,ix,←Finset.coe_orderIsoOfFin_apply]
theorem fullCount (T : Finset (Fin k)) (y : Fin k→Fin n) (u : Fin T.card→Fin n) (v : Fin n) :
    TokenCycleBalanced.pop univ (fill T y u) v =
      TokenCycleBalanced.pop univ u v+TokenCycleBalanced.pop (univ\T) y v := by
  rw [←TokenCycleBalanced.splitPop univ T (subset_univ T),←subCount T]
  simp only [onIx]
  apply congrArg (_ + ·)
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_sdiff,mem_univ,true_and]
  by_cases h : i∈T <;> simp [fill,h]
def liftHom (G : SimpleGraph (Fin n)) (T : Finset (Fin k)) (y : Fin k→Fin n)
    (a b : ℕ) (once : ∀v,TokenCycleBalanced.pop (univ\T) y v ≤ b) :
    supertoken_graph G T.card a →g supertoken_graph G k (a+b) where
  toFun u := ⟨fill T y u.val,fun v => by
    have e := fullCount T y u.val v; have hb := once v
    have cap : TokenCycleBalanced.pop univ u.val v ≤ a := u.property v
    change TokenCycleBalanced.pop univ (fill T y u.val) v ≤ a+b
    omega⟩
  map_rel' := by
    rintro x z ⟨i,adj,rest⟩
    refine ⟨ix T i,by simpa [onIx] using adj,?_⟩
    intro j ne
    by_cases hj : j∈T
    · let l := (T.orderIsoOfFin rfl).symm ⟨j,hj⟩
      have eq : ix T l=j := by simp [ix,l,←Finset.coe_orderIsoOfFin_apply]
      have li : l≠i := fun h => ne (eq.symm.trans (congrArg (ix T) h))
      change fill T y x.val j=fill T y z.val j
      simpa [fill,hj,l] using rest l li
    · simp [fill,hj]
end DenseCapacityJoin
open DenseCapacityJoin

theorem supertoken_graph_partition_walk_lengths {n k s : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (a b : ℕ) (cap : a+b=s) (x y : C n k s) (F : Finset (Fin k))
    (cx : ∀ v,pop F x.val v ≤ a ∧ pop (univ \ F) x.val v ≤ b)
    (cy : ∀ v,pop F y.val v ≤ a ∧ pop (univ \ F) y.val v ≤ b) :
    let R := univ \ F
    ∃ (x₁ y₁ : C n F.card a) (x₂ y₂ : C n R.card b),
      (∀ j,x₁.val j=x.val (F.orderEmbOfFin rfl j) ∧ y₁.val j=y.val (F.orderEmbOfFin rfl j)) ∧
      (∀ j,x₂.val j=x.val (R.orderEmbOfFin rfl j) ∧ y₂.val j=y.val (R.orderEmbOfFin rfl j)) ∧
      ∀ (p : (supertoken_graph G F.card a).Walk x₁ y₁) (q : (supertoken_graph G R.card b).Walk x₂ y₂),
        ∃ w : (supertoken_graph G k s).Walk x y,w.length=p.length+q.length := by
  classical
  subst s
  let R := univ \ F
  have comp : univ \ R=F := by ext i; simp [R]
  let trim (T : Finset (Fin k)) (p : Fin k→Fin n) (a : ℕ) (hp : ∀ v,pop T p v ≤ a) : C n T.card a :=
    ⟨fun j => p (ix T j),fun v => by change pop univ (fun j => p (ix T j)) v ≤ a; rw [subCount]; exact hp v⟩
  let x₁ := trim F x.val a (fun v => (cx v).1)
  let y₁ := trim F y.val a (fun v => (cy v).1)
  let x₂ := trim R x.val b (fun v => (cx v).2)
  let y₂ := trim R y.val b (fun v => (cy v).2)
  refine ⟨x₁,y₁,x₂,y₂,by intro j; exact ⟨rfl,rfl⟩,by intro j; exact ⟨rfl,rfl⟩,?_⟩
  intro p q
  let H := liftHom G F x.val a b (fun v => (cx v).2)
  let K' := liftHom G R y.val b a (fun v => by rw [comp]; exact (cy v).1)
  let K : supertoken_graph G R.card b →g supertoken_graph G k (a+b) :=
    { toFun := fun z => ⟨(K' z).val,fun v => (K' z).property v |>.trans (by omega)⟩
      map_rel' := fun h => K'.map_adj h }
  have pick (T : Finset (Fin k)) (i : Fin k) (h : i∈T) :
      ix T ((T.orderIsoOfFin rfl).symm ⟨i,h⟩)=i := by simp [ix,←Finset.coe_orderIsoOfFin_apply]
  have start : H x₁=x := by
    apply Subtype.ext; funext i; change fill F _ x₁.val i=x.val i
    by_cases fi : i∈F <;> simp [fill,fi,x₁,trim,pick]
  have mid : H y₁=K x₂ := by
    apply Subtype.ext; funext i; change fill F _ y₁.val i=fill R _ x₂.val i
    by_cases fi : i∈F
    · have nr : i∉R := by simp [R,fi]
      simp [fill,fi,nr,y₁,trim,pick]
    · have ri : i∈R := by simp [R,fi]
      simp [fill,fi,ri,x₂,trim,pick]
  have finish : K y₂=y := by
    apply Subtype.ext; funext i; change fill R _ y₂.val i=y.val i
    by_cases ri : i∈R <;> simp [fill,ri,y₂,trim,pick]
  exact ⟨((p.map H).copy start mid).append ((q.map K).copy rfl finish),by simp⟩
