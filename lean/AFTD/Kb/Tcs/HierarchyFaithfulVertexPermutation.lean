import AFTD.Prelude
import AFTD.Kb.Tcs.FixedTreeAntichainOrbitSeparation
import AFTD.Kb.Tcs.RootedTreeAntichainProbeSeparation
import AFTD.Kb.Tcs.C

/-!
# hierarchy_faithful_vertex_permutation

Topic: graphs   Node: 00441f229568

Provenance: helper lemma. Antichain separating invariants for the fixed-core question in arXiv:2612.02091v1; compare https://doi.org/10.1093/qmathj/50.1.93.

On an indexed rooted hierarchy containing every label in a finite type precisely once, equal unordered rationally marked hierarchies give a permutation of the labels preserving the entire unordered labelled hierarchy and carrying the first marking to the second.
-/

open Finset

def labelledHierarchy (V : Type*) : ℕ → Type _
  | 0 => V
  | h+1 => V × Multiset (labelledHierarchy V h)

def hierarchyUnordered {V : Type*} : (h : ℕ) → hierarchySites V h → labelledHierarchy V h
  | 0,x => x
  | h+1,s => (s.1, s.2.map (hierarchyUnordered h))

def hierarchyMap {V W : Type*} (f : V → W) : (h : ℕ) → labelledHierarchy V h → labelledHierarchy W h
  | 0,x => f x
  | h+1,s => (f s.1,s.2.map (hierarchyMap f h))

def hierarchyAtoms {V : Type*} : (h : ℕ) → labelledHierarchy V h → Multiset V
  | 0,x => {x}
  | h+1,s => s.1 ::ₘ s.2.bind (hierarchyAtoms h)

def hierarchyRoot {V : Type*} : (h : ℕ) → labelledHierarchy V h → V
  | 0,x => x
  | _+1,s => s.1

def hierarchyEdges {V : Type*} : (h : ℕ) → labelledHierarchy V h → Multiset (V × V)
  | 0,_ => 0
  | h+1,s => (s.2.map fun c => (s.1,hierarchyRoot h c)) + s.2.bind (hierarchyEdges h)

theorem hierarchy_map_comp {U V W : Type*} (f : U → V) (g : V → W) (h : ℕ) (s : labelledHierarchy U h) :
    hierarchyMap g h (hierarchyMap f h s) = hierarchyMap (g ∘ f) h s := by
  induction h with
  | zero => rfl
  | succ h ih => simp [hierarchyMap,Multiset.map_map,Function.comp_def,ih] <;> rfl

theorem hierarchy_atoms_map {V W : Type*} (f : V → W) (h : ℕ) (s : labelledHierarchy V h) :
    hierarchyAtoms h (hierarchyMap f h s) = (hierarchyAtoms h s).map f := by
  induction h with
  | zero => exact (Multiset.map_singleton f (s : V)).symm
  | succ h ih => simp [hierarchyMap,hierarchyAtoms,Multiset.bind_map,Multiset.map_bind,Function.comp_def,ih]

theorem hierarchy_root_map {V W : Type*} (f : V → W) (h : ℕ) (s : labelledHierarchy V h) :
    hierarchyRoot h (hierarchyMap f h s)=f (hierarchyRoot h s) := by cases h <;> rfl

theorem hierarchy_edges_map {V W : Type*} (f : V → W) (h : ℕ) (s : labelledHierarchy V h) :
    hierarchyEdges h (hierarchyMap f h s) = (hierarchyEdges h s).map (Prod.map f f) := by
  induction h with
  | zero => simp [hierarchyMap,hierarchyEdges]
  | succ h ih =>
    simp [hierarchyMap,hierarchyEdges,Multiset.bind_map,Multiset.map_bind,Multiset.map_map,
      Function.comp_def,ih,hierarchy_root_map]

theorem hierarchy_map_congr_atoms {V W : Type*} (f g : V → W) (h : ℕ) (s : labelledHierarchy V h)
    (hh : ∀ x ∈ hierarchyAtoms h s, f x=g x) : hierarchyMap f h s=hierarchyMap g h s := by
  induction h with
  | zero => exact hh s (Multiset.mem_singleton_self _)
  | succ h ih =>
    apply Prod.ext (hh _ (Multiset.mem_cons_self ..))
    apply Multiset.map_congr rfl
    intro u hu
    apply ih
    intro x hx
    exact hh x (Multiset.mem_cons_of_mem (Multiset.mem_bind.mpr ⟨u,hu,hx⟩))

theorem multiset_relation_coupling {A B C D E : Type*} (r : A → B → Prop)
    (f : A → C) (g : B → D) (m : E → C) (n : E → D)
    (lift_ : ∀ a b, r a b → ∃ e, m e=f a ∧ n e=g b)
    {s : Multiset A} {t : Multiset B} (hr : Multiset.Rel r s t) :
    ∃ w : Multiset E, w.map m=s.map f ∧ w.map n=t.map g := by
  induction hr with
  | zero => exact ⟨0,rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨z,hz,jz⟩ := lift_ _ _ h
    obtain ⟨l,hl,jl⟩ := ih
    exact ⟨z ::ₘ l, by simp [hz,hl], by simp [jz,jl]⟩

abbrev hierarchyMatchedPair {V W : Type*} (a : V → ℚ) (b : W → ℚ) := {p : V × W // a p.1=b p.2}

theorem hierarchy_mark_coupling {V W : Type*} (a : V → ℚ) (b : W → ℚ)
    (h : ℕ) (s : hierarchySites V h) (t : hierarchySites W h)
    (hh : hierarchyColor a h s=hierarchyColor b h t) :
    ∃ z : labelledHierarchy (hierarchyMatchedPair a b) h,
      hierarchyMap (fun x => x.val.1) h z=hierarchyUnordered h s ∧
      hierarchyMap (fun x => x.val.2) h z=hierarchyUnordered h t := by
  induction h with
  | zero => exact ⟨⟨(s,t),hh⟩,rfl,rfl⟩
  | succ h ih =>
    have hr := congrArg Prod.fst hh
    have hc := congrArg Prod.snd hh
    have rel : Multiset.Rel (fun x y => hierarchyColor a h x=hierarchyColor b h y)
        (s.2 : Multiset _) (t.2 : Multiset _) := Multiset.rel_map.mp (Multiset.rel_eq.mpr hc)
    obtain ⟨zs,hs,ht⟩ := multiset_relation_coupling _ _ _ _ _ ih rel
    exact ⟨(⟨(s.1,t.1),hr⟩,zs),Prod.ext rfl hs,Prod.ext rfl ht⟩

open Finset SimpleGraph in
theorem hierarchy_faithful_vertex_permutation {V : Type*} [Fintype V] (a b : V → ℚ)
    (h : ℕ) (s : hierarchySites V h)
    (hall : hierarchyAtoms h (hierarchyUnordered h s) = Finset.univ.val)
    (hh : hierarchyColor a h s=hierarchyColor b h s) :
    ∃ e : Equiv.Perm V, hierarchyMap e h (hierarchyUnordered h s)=hierarchyUnordered h s ∧
      ∀ x, a x=b (e x) := by
  classical
  obtain ⟨z,hf,hg⟩ := hierarchy_mark_coupling a b h s s hh
  let f : hierarchyMatchedPair a b → V := fun x => x.val.1
  let g : hierarchyMatchedPair a b → V := fun x => x.val.2
  let A := hierarchyAtoms h z
  have pf : A.map f=Finset.univ.val := (hierarchy_atoms_map f h z).symm.trans ((congrArg (hierarchyAtoms h) hf).trans hall)
  have pg : A.map g=Finset.univ.val := (hierarchy_atoms_map g h z).symm.trans ((congrArg (hierarchyAtoms h) hg).trans hall)
  have bij (j : hierarchyMatchedPair a b → V) (hj : A.map j=Finset.univ.val) :
      Function.Bijective (fun x : {x // x ∈ A} => j x.val) := by
    constructor
    · intro x y he
      apply Subtype.ext
      exact Multiset.inj_on_of_nodup_map (hj ▸ Finset.univ.nodup) x.val x.prop y.val y.prop he
    · intro x
      have hx : x ∈ A.map j := hj ▸ Finset.mem_univ x
      obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp hx
      exact ⟨⟨u,hu⟩,he⟩
  let F := Equiv.ofBijective _ (bij f pf)
  let B := Equiv.ofBijective _ (bij g pg)
  let e := F.symm.trans B
  have he (x) (hx : x ∈ A) : e (f x) = g x := by
    change B (F.symm (F ⟨x,hx⟩))=_
    rw [F.symm_apply_apply]
    rfl
  refine ⟨e,?_,?_⟩
  · rw [←hf,hierarchy_map_comp]
    exact (hierarchy_map_congr_atoms _ g h z he).trans (hg.trans hf.symm)
  · intro x
    obtain ⟨u,rfl⟩ := F.surjective x
    exact (he u.val u.prop) ▸ u.val.prop
