import AFTD.Prelude
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibURMStateInit

/-!
# cut_terminal_core_presentation_from_intrinsic_fibers

Topic: graphs   Node: 5853ac812f3f

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

If an embedded core partitions a connected graph into rooted fibers with every cross-fiber edge confined to the core, and all nontrivial fibers are the specified terminal arms and one exterior, the whole graph is isomorphic to the concrete terminal-block gluing.
-/

section
namespace BlockGraft1491
open CycleCut1491.Word TerminalCore1491
variable {V W Y : Type} [Fintype V] [DecidableEq V]

def glueMap {H : SimpleGraph W} {K : SimpleGraph Y} {G : SimpleGraph V}
    (f : H ↪g G) (g : K ↪g G) (r : Y) : W ⊕ {y : Y // y≠r} → V
  | .inl z => f z
  | .inr z => g z.val

def glueEmb [DecidableEq W] [DecidableEq Y] {H : SimpleGraph W} {K : SimpleGraph Y} {G : SimpleGraph V}
    (f : H ↪g G) (g : K ↪g G) (x : W) (r : Y) (hr : f x=g r)
    (sep : ∀ a b, f a=g b → a=x ∧ b=r)
    (noedge : ∀ a b, a≠x → b≠r → ¬ G.Adj (f a) (g b)) :
    graph_glue_at_root H K x r ↪g G := by
  let J := graph_glue_at_root H K x r
  have inj : Function.Injective (glueMap f g r) := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (b.property (sep _ _ h).2).elim
    · exact (a.property (sep _ _ h.symm).2).elim
    · exact congrArg Sum.inr (Subtype.ext (g.injective h))
  have l (a b : W) : J.Adj (.inl a) (.inl b) ↔ G.Adj (f a) (f b) := by
    change (Sum.inl a ≠ (Sum.inl b : W ⊕ {y:Y // y≠r}) ∧ (H.Adj a b ∨ H.Adj b a)) ↔ _
    rw [f.map_rel_iff]
    exact ⟨fun h => h.2.elim id (fun hh => hh.symm),fun h => ⟨fun e => h.ne (Sum.inl.inj e),Or.inl h⟩⟩
  have rr (a b : {y:Y // y≠r}) : J.Adj (.inr a) (.inr b) ↔ G.Adj (g a.val) (g b.val) := by
    change (Sum.inr a ≠ (Sum.inr b : W ⊕ _) ∧ (K.Adj a.val b.val ∨ K.Adj b.val a.val)) ↔ _
    rw [g.map_rel_iff]
    exact ⟨fun h => h.2.elim id (fun hh => hh.symm),fun h => ⟨fun e => h.ne (congrArg Subtype.val (Sum.inr.inj e)),Or.inl h⟩⟩
  have lr (a : W) (b : {y:Y // y≠r}) : J.Adj (.inl a) (.inr b) ↔ G.Adj (f a) (g b.val) := by
    change (Sum.inl a ≠ (Sum.inr b : W ⊕ _) ∧ ((a=x ∧ K.Adj r b.val) ∨ (a=x ∧ K.Adj b.val r))) ↔ _
    constructor
    · rintro ⟨_,⟨rfl,hh⟩|⟨rfl,hh⟩⟩
      · rw [hr]; exact g.map_rel_iff.mpr hh
      · rw [hr]; exact g.map_rel_iff.mpr hh.symm
    · intro h
      have hx : a=x := by by_contra he; exact noedge _ _ he b.property h
      subst a; rw [hr] at h
      exact ⟨by simp,Or.inl ⟨rfl,g.map_rel_iff.mp h⟩⟩
  refine {toFun:=glueMap f g r,inj':=inj,map_rel_iff':=?_}
  rintro (a|a) (b|b)
  · exact (l _ _).symm
  · exact (lr _ _).symm
  · exact (G.adj_comm ..).trans ((lr _ _).symm.trans (J.adj_comm ..))
  · exact (rr _ _).symm

structure System {k : ℕ} (G : SimpleGraph V) (B : SimpleGraph (Fin k)) where
  core : B ↪g G
  label : V → Fin k
  fixed : ∀ i,label (core i)=i
  cross : ∀ x y, G.Adj x y → label x≠label y → x=core (label x) ∧ y=core (label y)

structure OnPort {k : ℕ} {G : SimpleGraph V} {B : SimpleGraph (Fin k)} (F : System G B)
    (i : Fin k) (A : RootedGraph) where
  incl : A.graph ↪g G
  root_eq : incl A.root=F.core i
  covers : ∀ v, (∃ w,incl w=v) ↔ F.label v=i

structure Partial {k : ℕ} {G : SimpleGraph V} {B : SimpleGraph (Fin k)} (F : System G B)
    (D : State k) (sites : List (Fin k)) where
  incl : D.rooted.graph ↪g G
  roots : ∀ i,incl (D.embed i)=F.core i
  covers : ∀ v, (∃ w,incl w=v) ↔ v=F.core (F.label v) ∨ F.label v∈sites

end BlockGraft1491
end

section
namespace BlockGraft1491
open CycleCut1491.Word TerminalCore1491
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {B : SimpleGraph (Fin k)}

def init (F : System G B) (u : Fin k) : Partial F (start B u) [] where
  incl := F.core
  roots := fun _ => rfl
  covers := by
    intro v
    constructor
    · rintro ⟨i,rfl⟩; exact Or.inl (congrArg F.core (F.fixed i).symm)
    · rintro (h|h)
      · exact ⟨F.label v,h.symm⟩
      · simp at h

noncomputable def next (F : System G B) {D : State k} {sites : List (Fin k)} (P : Partial F D sites)
    (i : Fin k) (hi : i∉sites) {A : RootedGraph} (Q : OnPort F i A) : Partial F (graft D i A) (i::sites) := by
  let x := D.embed i
  have hr : P.incl x=Q.incl A.root := (P.roots i).trans Q.root_eq.symm
  have qlabel (b : A.V) : F.label (Q.incl b)=i := (Q.covers _).1 ⟨b,rfl⟩
  have pcore (a : D.rooted.V) (h : F.label (P.incl a)=i) : a=x := by
    have h' := (P.covers _).1 ⟨a,rfl⟩
    rcases h' with hh|hh
    · rw [h] at hh; exact P.incl.injective (hh.trans (P.roots _).symm)
    · exact (hi (h ▸ hh)).elim
  have sep (a : D.rooted.V) (b : A.V) (h : P.incl a=Q.incl b) : a=x ∧ b=A.root := by
    have h1 : a=x := pcore a (by rw [h,qlabel])
    exact ⟨h1,Q.incl.injective (h.symm.trans (h1 ▸ hr))⟩
  have edge (a : D.rooted.V) (b : A.V) (ha : a≠x) (hb : b≠A.root) (h : G.Adj (P.incl a) (Q.incl b)) : False := by
    have hh : F.label (P.incl a)≠F.label (Q.incl b) := by rw [qlabel]; exact fun he => ha (pcore _ he)
    have he := (F.cross _ _ h hh).2
    rw [qlabel] at he
    exact hb (Q.incl.injective (he.trans Q.root_eq.symm))
  let e := glueEmb P.incl Q.incl x A.root hr sep edge
  refine ⟨e,fun j => P.roots j,?_⟩
  intro v
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a =>
      change P.incl a=F.core (F.label (P.incl a)) ∨ F.label (P.incl a)∈i::sites
      rcases (P.covers _).1 ⟨a,rfl⟩ with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | inr a =>
      change Q.incl a.val=F.core (F.label (Q.incl a.val)) ∨ F.label (Q.incl a.val)∈i::sites
      exact Or.inr (List.mem_cons.mpr (Or.inl (qlabel _)))
  · rintro (h|h)
    · exact ⟨Sum.inl (D.embed (F.label v)),(P.roots _).trans h.symm⟩
    · rcases List.mem_cons.mp h with h|h
      · obtain ⟨a,ha⟩ := (Q.covers v).2 h
        by_cases hroot : a=A.root
        · exact ⟨Sum.inl x,hr.trans (hroot ▸ ha)⟩
        · exact ⟨Sum.inr ⟨a,hroot⟩,ha⟩
      · obtain ⟨a,ha⟩ := (P.covers v).2 (Or.inr h)
        exact ⟨Sum.inl a,ha⟩

noncomputable def asIso (F : System G B) {D : State k} {sites : List (Fin k)} (P : Partial F D sites)
    (h : ∀ v, v=F.core (F.label v) ∨ F.label v∈sites) : D.rooted.graph ≃g G :=
  {toEquiv := Equiv.ofBijective P.incl ⟨P.incl.injective,fun v => (P.covers v).2 (h v)⟩
   map_rel_iff' := P.incl.map_rel_iff}
end BlockGraft1491
end

section
namespace BlockGraft1491
open CycleCut1491.Word TerminalCore1491
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {B : SimpleGraph (Fin k)}
theorem peripheral (F : System G B) (u : Fin k) (ps : List (Branch k)) (hn : (ps.map Branch.site).Nodup)
    (arms : ∀ p∈ps, Nonempty (OnPort F p.site (along (first p.size p.hsize) p.len))) :
    Nonempty (Partial F (branches B u ps) (ps.map Branch.site)) := by
  induction ps with
  | nil => exact ⟨init F u⟩
  | cons p ps ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨P⟩ := ih ht (fun a h => arms a (List.mem_cons_of_mem _ h))
    obtain ⟨Q⟩ := arms p (List.mem_cons_self ..)
    exact ⟨next F P p.site hi Q⟩

theorem recognize (F : System G B) (u : Fin k) (ps : List (Branch k)) (A : RootedGraph) (len : ℕ)
    (hn : (ps.map Branch.site).Nodup) (hu : u∉ps.map Branch.site)
    (arms : ∀ p∈ps, Nonempty (OnPort F p.site (along (first p.size p.hsize) p.len)))
    (ext : Nonempty (OnPort F u (along A len)))
    (cover : ∀ v, v≠F.core (F.label v) → F.label v=u ∨ F.label v∈ps.map Branch.site) :
    Nonempty (G ≃g (cut_multiroot_core_with_terminal_paths B u ps A len).graph) := by
  classical
  obtain ⟨P⟩ := peripheral F u ps hn arms
  obtain ⟨Q⟩ := ext
  let Z := next F P u hu Q
  refine ⟨(asIso F Z (fun v => ?_)).symm⟩
  by_cases h : v=F.core (F.label v)
  · exact Or.inl h
  · exact Or.inr (List.mem_cons.mpr (cover v h))

/-- A rooted isomorphism to the concrete induced fiber gives the required port embedding. -/
def portOfIso (F : System G B) (i : Fin k) (A : RootedGraph)
    (e : A.graph ≃g G.induce {x | F.label x=i}) (hr : (e A.root).val=F.core i) : OnPort F i A where
  incl :=
    {toFun := fun a => (e a).val
     inj' := fun _ _ h => e.injective (Subtype.ext h)
     map_rel_iff' := e.map_rel_iff}
  root_eq := hr
  covers := by
    intro v
    constructor
    · rintro ⟨a,rfl⟩; exact (e a).property
    · intro h
      obtain ⟨a,ha⟩ := e.surjective (⟨v,h⟩ : {x | F.label x=i})
      exact ⟨a,congrArg Subtype.val ha⟩
end BlockGraft1491
end

theorem cut_terminal_core_presentation_from_intrinsic_fibers {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {B : SimpleGraph (Fin k)} (F : BlockGraft1491.System G B) (u : Fin k) (ps : List (TerminalCore1491.Branch k)) (A : CycleCut1491.Word.RootedGraph) (len : ℕ)
    (hn : (ps.map TerminalCore1491.Branch.site).Nodup) (hu : u∉ps.map TerminalCore1491.Branch.site)
    (arms : ∀ p∈ps, Nonempty (BlockGraft1491.OnPort F p.site (TerminalCore1491.along (CycleCut1491.Word.first p.size p.hsize) p.len)))
    (ext : Nonempty (BlockGraft1491.OnPort F u (TerminalCore1491.along A len)))
    (cover : ∀ v, v≠F.core (F.label v) → F.label v=u ∨ F.label v∈ps.map TerminalCore1491.Branch.site) :
    Nonempty (G ≃g (cut_multiroot_core_with_terminal_paths B u ps A len).graph) := by exact BlockGraft1491.recognize F u ps A len hn hu arms ext cover
