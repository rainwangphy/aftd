import AFTD.Prelude
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.DominatedTwoImmuneGraphHasPositiveIntegerOwnerPricesWithExactSum
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.C

/-!
# cheap_locked_two_root_layer_realizes_valid_finite_incidence_data

Topic: graphs   Node: 9e7de01221bb

Provenance: helper lemma. Original partial result toward Question 1 on the minimum size of a 2-immune graph, arXiv:2611.26556, OP-2092.

Every cheap, locked layer with two distinct nonadjacent dominating roots and no removable seven-vertex attachment admits an enumerated owner profile and a labeling of its noncubic exterior. Adjacency among those labels, root contacts, and the multiplicities of cubic neighbor triples satisfy the canonical incidence conditions for the profile.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootCanonical2092
variable {n : ℕ} {T : Type*}

def word (edge : Fin n→Fin n→Prop) (p : Equiv.Perm (Fin n)) :
    Lex ((Fin n ×ₗ Fin n) → ℕ) :=
  toLex (fun z => if edge (p (ofLex z).1) (p (ofLex z).2) then 1 else 0)

def canonical (tag : Fin n→T) (edge : Fin n→Fin n→Prop) :=
  ∀ i j k : Fin n,i<j → j<k → tag j=tag k →
    (∀h : Fin n,h < i → (edge h j ↔ edge h k)) → edge i k → edge i j

theorem canonical_order (tag : Fin n→T) (edge : Fin n→Fin n→Prop) :
    ∃ p : Equiv.Perm (Fin n),(∀i,tag (p i)=tag i) ∧ canonical tag (fun i j => edge (p i) (p j)) := by
  classical
  let S := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀i,tag (p i)=tag i)
  have non : S.Nonempty := ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  obtain ⟨p,ps,maximal⟩ := Finset.exists_max_image S (word edge) non
  have labels := (Finset.mem_filter.mp ps).2
  refine ⟨p,labels,?_⟩
  intro i j k ij jk same past ik
  by_contra missing
  let sw := Equiv.swap j k
  let q := sw.trans p
  have applyq (z : Fin n) : q z = p (sw z) := rfl
  have swapJ : sw j=k := Equiv.swap_apply_left _ _
  have swapK : sw k=j := Equiv.swap_apply_right _ _
  have unchanged (z : Fin n) (a : z≠j) (b : z≠k) : sw z=z := Equiv.swap_apply_of_ne_of_ne a b
  have keep (z : Fin n) (zj : z<j) : sw z=z := unchanged z (ne_of_lt zj) (ne_of_lt (zj.trans jk))
  have qs : q∈S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro z; rw [applyq,labels]
    by_cases a : z=j
    · subst z; rw [swapJ]; exact same.symm
    by_cases b : z=k
    · subst z; rw [swapK]; exact same
    rw [unchanged z a b]
  have improves : word edge p<word edge q := by
    refine ⟨toLex (i,j),?_,?_⟩
    · intro z before
      let u := (ofLex z).1; let v := (ofLex z).2
      have cmp : u < i ∨ u=i ∧ v<j := Prod.Lex.lt_iff.mp before
      change (if edge (p u) (p v) then 1 else 0)=(if edge (q u) (q v) then 1 else 0)
      dsimp only at past
      rcases cmp with h|⟨eq,h⟩
      · rw [applyq,keep u (h.trans ij),applyq]
        by_cases jv : v=j
        · rw [jv,swapJ,propext (past u h)]
        by_cases kv : v=k
        · rw [kv,swapK,propext (past u h)]
        rw [unchanged v jv kv]
      · rw [eq,applyq,keep i ij,applyq,keep v h]
    · change (if edge (p i) (p j) then 1 else 0)<(if edge (q i) (q j) then 1 else 0)
      rw [applyq,keep i ij,applyq,swapJ,if_neg missing,if_pos ik]; exact Nat.zero_lt_one
  exact (not_lt_of_ge (maximal q qs)) improves

/-- Check one row using its classes of later vertices with the same tags and prefix. -/
def rowOK (tag : Fin n→T) (edge : Fin n→Fin n→Prop) (i : Fin n) :=
  ∀ j k : Fin n,i<j → j<k → tag j=tag k → (∀h < i,edge h j ↔ edge h k) → edge i k → edge i j

theorem first_segments (tag : Fin n→T) (edge : Fin n→Fin n→Prop) (normal : canonical tag edge)
    (i : Fin n) (cl : Finset (Fin n)) (later : ∀v∈cl,i<v)
    (tagEqual : ∀j∈cl,∀k∈cl,tag j=tag k)
    (earlier : ∀j∈cl,∀k∈cl,∀h < i,edge h j ↔ edge h k) :
    ∀j∈cl,∀k∈cl,j<k → edge i k → edge i j :=
  fun j jm k km jk => normal i j k (later j jm) jk (tagEqual j jm k km) (earlier j jm k km)
end RootCanonical2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootData2092
open Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forced_contact_for_partial_visibility (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    (hn : 5≤Fintype.card V) (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v w : V}
    (j : (near G v S).card=1) (k : (near G v (out G S)).card=1)
    (two : (near G v (cubes G)).card=2) (incomplete : (near G v (seen G S)).card<2)
    (aw : G.Adj v w) (wx : w∈out G S) :
    ∀x∈near G v (cubes G),G.Adj w x := by
  classical
  have four : G.degree v=4 := by have t := degree_split G S sub v; omega
  intro x hx
  have nx : near G v (cubes G)≠{x} := fun h => by rw [h] at two; simp at two
  obtain ⟨y,hy,yx⟩ : ∃ y∈near G v (cubes G),y≠x := by
    by_contra! no
    exact nx (Finset.Subset.antisymm (fun i hi => Finset.mem_singleton.mpr (no i hi))
      (Finset.singleton_subset_iff.mpr hx))
  obtain ⟨z,vz,zx,zy⟩ := third_witness G imm hn four (mem_near.mp hx).1 (mem_near.mp hy).1
    yx.symm (mem_near.mp hx).2 (mem_near.mp hy).2
  have zc : z∉cubes G := fun h => cube_independent G imm h (mem_near.mp hx).2 zx
  have zs : z∉S := by
    intro zs
    have hitx := mem_near.mpr ⟨(mem_near.mp hx).1,sees zs zx (mem_near.mp hx).2⟩
    have hity := mem_near.mpr ⟨(mem_near.mp hy).1,sees zs zy (mem_near.mp hy).2⟩
    have pair : ({x,y}:Finset V)⊆near G v (seen G S) := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl|h
      · exact hitx
      · rcases Finset.mem_singleton.mp h with rfl; exact hity
    have h := Finset.card_le_card pair; simp [yx.symm] at h; omega
  have singleton : near G v (out G S)={w} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_near.mpr ⟨aw,wx⟩)) (by simpa using k.le)).symm
  have zmem : z∈near G v (out G S) := mem_near.mpr ⟨vz,mem_out.mpr ⟨zc,zs⟩⟩
  have zw : z=w := Finset.mem_singleton.mp (singleton ▸ zmem)
  exact zw ▸ zx

def multiplicity (G : SimpleGraph V) (D : Finset V) :=
  ((cubes G).filter (fun u => G.neighborFinset u=D)).card

theorem triple_support (G : SimpleGraph V) (imm : graph_is_d_immune G 2) {D : Finset V}
    (pos : 0 < multiplicity G D) : D.card=3 ∧ D⊆(cubes G)ᶜ := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
  obtain ⟨uc,rfl⟩ := Finset.mem_filter.mp hu
  refine ⟨(G.card_neighborFinset_eq_degree u).trans (mem_cubes.mp uc),?_⟩
  intro i hi
  exact Finset.mem_compl.mpr (fun ic => cube_independent G imm uc ic ((G.mem_neighborFinset _ _).mp hi))

theorem fiber_incidence (G : SimpleGraph V) (R : Finset V→Prop) (Q : V→Prop)
    (same : ∀u∈cubes G,Q u ↔ R (G.neighborFinset u)) :
    ((cubes G).filter Q).card=∑ D : Finset V,if R D then multiplicity G D else 0 := by
  classical
  let C := (cubes G).filter Q
  have sum := Finset.card_eq_sum_card_fiberwise (s:=C) (t:=Finset.univ) (f:=fun u => G.neighborFinset u)
    (fun _ _ => Finset.mem_univ _)
  change C.card=_
  rw [sum]
  apply Finset.sum_congr rfl
  intro D _
  by_cases rd : R D
  · rw [if_pos rd]; apply congrArg Finset.card
    ext u; simp only [C,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨uc,e⟩; exact ⟨⟨uc,(same u uc).mpr (e.symm ▸ rd)⟩,e⟩
  · rw [if_neg rd,Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr (by
      intro u hu
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hu
      obtain ⟨uc,q⟩ := Finset.mem_filter.mp h
      exact rd (e ▸ (same u uc).mp q))

theorem seen_iff_support_hits (G : SimpleGraph V) (S : Finset V) {u : V} (uc : u∈cubes G) :
    u∈seen G S ↔ ((G.neighborFinset u)∩S).Nonempty := by
  constructor
  · intro h; obtain ⟨v,vs,vu⟩ := Finset.mem_biUnion.mp h
    exact ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp vu).1.symm,vs⟩⟩
  · rintro ⟨v,h⟩
    obtain ⟨uv,vs⟩ := Finset.mem_inter.mp h
    exact sees vs ((G.mem_neighborFinset _ _).mp uv).symm uc

end RootData2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootLabel2092
open RootData2092 Domination2092

theorem bag_range {cs : List ℕ} {fuel first budget : ℕ} (h : cs∈bags fuel first budget) :
    ∀ k∈cs,k<table.length := by
  induction fuel generalizing cs first budget with
  | zero =>
    have e : cs=[] := by simpa [bags] using h
    simp [e]
  | succ fuel ih =>
    simp only [bags,List.mem_cons,List.mem_flatMap,List.mem_filter,List.mem_range,List.mem_map] at h
    rcases h with rfl|⟨i,⟨hi,_⟩,tail,ht,rfl⟩
    · simp
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · exact hi
      · exact ih ht k mem

def readRow (cs : List ℕ) (i : Fin cs.length) := (table[cs.get i]?).getD ⟨0,0,0,0,0,0⟩

theorem sum_row (cs : List ℕ) (good : ∀ k∈cs,k<table.length) (F : Row→ℕ) :
    sumField cs F = ∑ i : Fin cs.length,F (readRow cs i) := by
  rw [← Fin.sum_ofFn]
  change (cs.map (fieldIndex F)).sum=_
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h l
    simp only [List.getElem_map,List.getElem_ofFn]
    have hj : j < cs.length := by simpa using h
    have valid := good cs[j] (List.getElem_mem _)
    change (table[cs[j]]?.map F).getD 0 = F (table[cs[j]]?.getD _)
    rw [List.getElem?_eq_getElem valid]
    rfl

theorem orderedOwners {V : Type*} [DecidableEq V] (O : Finset V) (cs : List ℕ)
    (row : V→Row) (good : ∀k∈cs,k<table.length)
    (total : ∀F : Row→ℕ,sumField cs F=∑v∈O,F (row v))
    (edge : V→V→Prop) :
    ∃ e : Fin cs.length ≃ O,
      (∀i,row (e i)=readRow cs i) ∧
        RootCanonical2092.canonical (readRow cs) (fun i j => edge (e i) (e j)) := by
  classical
  let read := readRow cs
  let val := fun x : O => row x
  have cnt (r : Row) : Fintype.card {i // read i=r} = Fintype.card {v // val v=r} := by
    let F := fun z : Row => if z=r then 1 else 0
    have h := (sum_row cs good F).symm.trans (total F)
    have h2 : (∑i : Fin cs.length, F (read i))=∑i : O,F (val i) := h.trans (Finset.sum_attach O _).symm
    simpa only [F,Fintype.card_subtype,Finset.card_filter] using h2
  let E := fun r => Fintype.equivOfCardEq (cnt r)
  let e := Equiv.ofFiberEquiv E
  have tag (i : Fin cs.length) : val (e i) = read i := Equiv.ofFiberEquiv_map E i
  obtain ⟨p,same,normal⟩ := RootCanonical2092.canonical_order read (fun i j => edge (e i) (e j))
  exact ⟨p.trans e,fun i => (tag (p i)).trans (same i),normal⟩

end RootLabel2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootChildren2092
open Domination2092 RootData2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def needyBlock (G : SimpleGraph V) (S : Finset V) (o : V) :=
  near G o ((out G S).filter (needs G S))
def regularBlock (G : SimpleGraph V) (S : Finset V) (f : V→V) (o : V) :=
  (out G S).filter (fun w => regular G S w ∧ f w=o)

theorem needy_parent (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (nd : needs G S v) :
    ∃! o : owners G S,v∈needyBlock G S o := by
  classical
  obtain ⟨w,row⟩ := Finset.card_eq_one.mp nd.2.1
  have wr : w∈near G v (out G S) := row ▸ Finset.mem_singleton_self _
  obtain ⟨vw,wx⟩ := mem_near.mp wr
  have own : w∈owners G S := by
    apply Finset.mem_filter.mpr
    refine ⟨wx,?_,fun n => not_adj_needs G imm hn S sub vx wx nd n vw⟩
    intro r
    have h := Finset.card_pos.mpr (show (near G w (out G S)).Nonempty from ⟨v,mem_near.mpr ⟨vw.symm,vx⟩⟩)
    have z := r.2.1; omega
  refine ⟨⟨w,own⟩,mem_near.mpr ⟨vw.symm,Finset.mem_filter.mpr ⟨vx,nd⟩⟩,?_⟩
  intro o h
  apply Subtype.ext
  apply Finset.mem_singleton.mp
  rw [← row]
  exact mem_near.mpr ⟨(mem_near.mp h).1.symm,(Finset.mem_filter.mp o.property).1⟩

inductive Kind (O : Type*) (d g : O→ℕ) where
  | owner (o : O)
  | needy (o : O) (i : Fin (d o))
  | regular (o : O) (i : Fin (g o))
deriving DecidableEq

def blockIndex (G : SimpleGraph V) (S : Finset V) (f : V→V) (O : Type*) (e : O ≃ owners G S)
    (d g : O→ℕ) (dn : ∀o,d o=(needyBlock G S (e o)).card)
    (gn : ∀o,g o=(regularBlock G S f (e o)).card) : Kind O d g → V
  | .owner o => e o
  | .needy o i => (Fintype.equivFinOfCardEq (show Fintype.card (needyBlock G S (e o))=d o by simp [dn])).symm i
  | .regular o i => (Fintype.equivFinOfCardEq (show Fintype.card (regularBlock G S f (e o))=g o by simp [gn])).symm i

theorem block_bijection (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (f : V→V)
    (assign : ∀v∈out G S,regular G S v → f v∈owners G S)
    (O : Type*) (e : O ≃ owners G S) (d g : O→ℕ)
    (dn : ∀o,d o=(needyBlock G S (e o)).card) (gn : ∀o,g o=(regularBlock G S f (e o)).card) :
    let label := blockIndex G S f O e d g dn gn
    Function.Injective label ∧ ∀v, v∈out G S ↔ ∃ i,label i=v := by
  classical
  let X := out G S
  let N (o : O) := needyBlock G S (e o)
  let R (o : O) := regularBlock G S f (e o)
  let en (o : O) : Fin (d o) ≃ N o := (Fintype.equivFinOfCardEq (by simp [N,dn])).symm
  let er (o : O) : Fin (g o) ≃ R o := (Fintype.equivFinOfCardEq (by simp [R,gn])).symm
  let L := blockIndex G S f O e d g dn gn
  have nprop {v : V} {o : O} (h : v∈N o) : v∈X ∧ needs G S v :=
    Finset.mem_filter.mp (mem_near.mp h).2
  have rprop {v : V} {o : O} (h : v∈R o) : v∈X ∧ regular G S v ∧ f v=(e o : V) := Finset.mem_filter.mp h
  have op (o : O) : (e o : V)∈X ∧ ¬regular G S (e o) ∧ ¬needs G S (e o) := Finset.mem_filter.mp (e o).property
  have nr {v : V} (nd : needs G S v) (rg : regular G S v) : False := by
    have a := nd.2.1; have b := rg.2.1; omega
  have no {v : V} {a b : O} (ha : v∈N a) (hb : v∈N b) : a=b := by
    have p := nprop ha
    exact e.injective ((needy_parent G imm hn S sub p.1 p.2).unique ha hb)
  have ro {v : V} {a b : O} (ha : v∈R a) (hb : v∈R b) : a=b := by
    exact e.injective (Subtype.ext ((rprop ha).2.2.symm.trans (rprop hb).2.2))
  constructor
  · intro i j eq
    change L i=L j at eq
    cases i with
    | owner a =>
      cases j with
      | owner b => exact congrArg Kind.owner (e.injective (Subtype.ext eq))
      | needy b k => change (e a : V)=(en b k : V) at eq; have m := nprop (en b k).property; exact False.elim ((op a).2.2 (eq.symm ▸ m.2))
      | regular b k => change (e a : V)=(er b k : V) at eq; have m := rprop (er b k).property; exact False.elim ((op a).2.1 (eq.symm ▸ m.2.1))
    | needy a i =>
      have ma := (en a i).property
      cases j with
      | owner b => change (en a i : V)=(e b : V) at eq; exact False.elim ((op b).2.2 (eq ▸ (nprop ma).2))
      | needy b j =>
        change (en a i : V)=(en b j : V) at eq
        have m := (en b j).property
        have ab := no ma (eq.symm ▸ m)
        subst b
        exact congrArg (Kind.needy a) ((en a).injective (Subtype.ext eq))
      | regular b j => change (en a i : V)=(er b j : V) at eq; exact False.elim (nr (eq ▸ (nprop ma).2) (rprop (er b j).property).2.1)
    | regular a i =>
      have ma := (er a i).property
      cases j with
      | owner b => change (er a i : V)=(e b : V) at eq; exact False.elim ((op b).2.1 (eq ▸ (rprop ma).2.1))
      | needy b j => change (er a i : V)=(en b j : V) at eq; exact False.elim (nr (nprop (en b j).property).2 (eq ▸ (rprop ma).2.1))
      | regular b j =>
        change (er a i : V)=(er b j : V) at eq
        have m := (er b j).property
        have ab := ro ma (eq.symm ▸ m)
        subst b
        exact congrArg (Kind.regular a) ((er a).injective (Subtype.ext eq))
  · intro v
    constructor
    · intro vx
      by_cases nd : needs G S v
      · obtain ⟨o,h,_⟩ := needy_parent G imm hn S sub vx nd
        let a := e.symm o
        have p : v∈N a := by simpa [N,a] using h
        exact ⟨.needy a ((en a).symm ⟨v,p⟩), congrArg Subtype.val ((en a).apply_symm_apply ⟨v,p⟩)⟩
      by_cases rg : regular G S v
      · let o : owners G S := ⟨f v,assign v vx rg⟩
        let a := e.symm o
        have p : v∈R a := Finset.mem_filter.mpr ⟨vx,rg,by simp [a,o]⟩
        exact ⟨.regular a ((er a).symm ⟨v,p⟩),congrArg Subtype.val ((er a).apply_symm_apply ⟨v,p⟩)⟩
      let o : owners G S := ⟨v,Finset.mem_filter.mpr ⟨vx,rg,nd⟩⟩
      exact ⟨.owner (e.symm o),congrArg Subtype.val (e.apply_symm_apply o)⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | owner a => exact (op a).1
      | needy a i => exact (nprop (en a i).property).1
      | regular a i => exact (rprop (er a i).property).1

end RootChildren2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootLayout2092
open RootData2092 Domination2092 RootChildren2092 RootLabel2092

def N (cs : List ℕ) (i : Fin cs.length) := (readRow cs i).needy
def R (cs : List ℕ) (i : Fin cs.length) := (readRow cs i).regular
abbrev Index (cs : List ℕ) := Kind (Fin cs.length) (N cs) (R cs)
def J {cs : List ℕ} : Index cs → ℕ
  | .owner p => (readRow cs p).roots
  | .needy _ _ | .regular _ _ => 1
def L {cs : List ℕ} : Index cs → ℕ
  | .owner p => (readRow cs p).leaves
  | .needy _ _ => 2
  | .regular _ _ => 4
def B {cs : List ℕ} : Index cs → ℕ
  | .owner p => (readRow cs p).seen
  | .needy _ _ | .regular _ _ => 0
def D {cs : List ℕ} : Index cs → ℕ
  | .owner p => (readRow cs p).direct
  | .needy _ _ => 1
  | .regular _ _ => 0
def contact {cs : List ℕ} (A : Fin cs.length→Fin cs.length→Prop) : Index cs → Index cs → Prop
  | .owner p,.owner q => A p q
  | .owner p,.needy q _ | .needy q _,.owner p => p=q
  | _,_ => False
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Realizes (G : SimpleGraph V) (S : Finset V) (cs : List ℕ) (lab : Index cs ↪ V) : Prop where
  range : ∀v,v∈out G S ↔ ∃i,lab i=v
  roots : ∀i,(near G (lab i) S).card=J i
  direct : ∀i,(near G (lab i) (out G S)).card=D i
  leaves : ∀i,(near G (lab i) (cubes G)).card=L i
  seen : ∀i,(near G (lab i) (Domination2092.seen G S)).card=B i
  canonical : RootCanonical2092.canonical (readRow cs)
    (fun p q => G.Adj (lab (.owner p)) (lab (.owner q)))
  edges : ∀i j,G.Adj (lab i) (lab j) ↔ contact (fun p q => G.Adj (lab (.owner p)) (lab (.owner q))) i j
  needy_share : ∀ p i,near G (lab (.needy p i)) (cubes G) ⊆ near G (lab (.owner p)) (cubes G)
  regular_share : ∀ p i,near G (lab (.regular p i)) (cubes G) ⊆ near G (lab (.owner p)) (cubes G)

theorem layout (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (cs : List ℕ)
    (f : V→V) (h : ∀i∈out G S,regular G S i →
      f i∈owners G S ∧ near G i (cubes G \ Domination2092.seen G S)⊆near G (f i) (cubes G \ Domination2092.seen G S))
    (good : ∀k∈cs,k<table.length)
    (total : ∀ F : Row→ℕ,sumField cs F=∑v∈owners G S,F (spec G S f v)) :
    ∃ lab : Index cs ↪ V, Realizes G S cs lab := by
  classical
  obtain ⟨e,tag,canon⟩ := orderedOwners (owners G S) cs (spec G S f) good total G.Adj
  have dn (i) : N cs i=(needyBlock G S (e i)).card := by rw [N,← tag]; rfl
  have gn (i) : R cs i=(regularBlock G S f (e i)).card := by rw [R,← tag]; rfl
  let label := blockIndex G S f _ e (N cs) (R cs) dn gn
  obtain ⟨inj,onto⟩ := block_bijection G imm hn S sub f (fun v vx rg => (h v vx rg).1)
    _ e (N cs) (R cs) dn gn
  let lab : Index cs ↪ V := ⟨label,inj⟩
  have atO (p) : lab (.owner p)=e p := rfl
  have atN (p) (i) : lab (.needy p i)∈needyBlock G S (e p) := Subtype.property _
  have atR (p) (i) : lab (.regular p i)∈regularBlock G S f (e p) := Subtype.property _
  have ox (i : Index cs) : lab i∈out G S := (onto _).mpr ⟨i,rfl⟩
  have nd (p) (i) : needs G S (lab (.needy p i)) :=
    (Finset.mem_filter.mp (mem_near.mp (atN p i)).2).2
  have rg (p) (i) : regular G S (lab (.regular p i)) := (Finset.mem_filter.mp (atR p i)).2.1
  have join (p) (i) : G.Adj (lab (.owner p)) (lab (.needy p i)) := (mem_near.mp (atN p i)).1
  have onlyN (p) (i) (j : Index cs) : G.Adj (lab (.needy p i)) (lab j) ↔ j=.owner p := by
    have q := (nd p i).2.1
    have eq : near G (lab (.needy p i)) (out G S)={lab (.owner p)} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
        (mem_near.mpr ⟨(join p i).symm,ox _⟩)) (by simpa using q.le)).symm
    refine ⟨fun hit => inj (Finset.mem_singleton.mp (eq ▸ mem_near.mpr ⟨hit,ox j⟩)),?_⟩
    rintro rfl; exact (join p i).symm
  have onlyR (p) (i) (j : Index cs) : ¬G.Adj (lab (.regular p i)) (lab j) := by
    intro a
    have pos := Finset.card_pos.mpr (show (near G (lab (.regular p i)) (out G S)).Nonempty from
      ⟨lab j,mem_near.mpr ⟨a,ox j⟩⟩)
    have z := (rg p i).2.1; omega
  refine ⟨lab,onto,?_,?_,?_,?_,canon,?_,?_,?_⟩
  · intro i; cases i with
    | owner p => exact congrArg Row.roots (tag p)
    | needy p i => exact (nd p i).1
    | regular p i => exact (rg p i).1
  · intro i; cases i with
    | owner p => exact congrArg Row.direct (tag p)
    | needy p i => exact (nd p i).2.1
    | regular p i => exact (rg p i).2.1
  · intro i; cases i with
    | owner p => exact congrArg Row.leaves (tag p)
    | needy p i => exact (nd p i).2.2.1
    | regular p i => exact (rg p i).2.2.1
  · intro i; cases i with
    | owner p => exact congrArg Row.seen (tag p)
    | needy p i => exact (nd p i).2.2.2
    | regular p i => exact (rg p i).2.2.2
  · intro i j; cases i with
    | owner p =>
      cases j with
      | owner q => rfl
      | needy q i => rw [G.adj_comm,onlyN]; simp [contact]
      | regular q i => exact iff_false_intro (fun a => onlyR q i _ a.symm)
    | needy p i => rw [onlyN]; cases j <;> simp [contact]
    | regular p i => exact iff_false_intro (onlyR p i j)
  · intro p i x hx
    exact mem_near.mpr ⟨same_leaf_pair G imm hn S sub (nd p i) (join p i).symm (ox _) x hx,(mem_near.mp hx).2⟩
  · intro p i x hx
    have z := (rg p i).2.2.2
    have unseen : x∉Domination2092.seen G S := by
      intro s
      have pos := Finset.card_pos.mpr (show (near G (lab (.regular p i)) (Domination2092.seen G S)).Nonempty from
        ⟨x,mem_near.mpr ⟨(mem_near.mp hx).1,s⟩⟩)
      omega
    have p' := (h _ (ox _) (rg p i)).2 (mem_near.mpr ⟨(mem_near.mp hx).1,Finset.mem_sdiff.mpr ⟨(mem_near.mp hx).2,unseen⟩⟩)
    have own := (Finset.mem_filter.mp (atR p i)).2.2
    rw [own] at p'
    exact mem_near.mpr ⟨(mem_near.mp p').1,(mem_near.mp hx).2⟩
end RootLayout2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootLayout2092
open Domination2092 RootHost2092 RootChildren2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def kindEquiv {O : Type*} {d g : O→ℕ} : Kind O d g ≃ O ⊕ ((Σo,Fin (d o)) ⊕ (Σo,Fin (g o))) where
  toFun
    | .owner p => .inl p
    | .needy p i => .inr (.inl ⟨p,i⟩)
    | .regular p i => .inr (.inr ⟨p,i⟩)
  invFun
    | .inl p => .owner p
    | .inr (.inl ⟨p,i⟩) => .needy p i
    | .inr (.inr ⟨p,i⟩) => .regular p i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (a|⟨a,i⟩|⟨a,i⟩) <;> rfl

instance {O : Type*} [Fintype O] {d g : O→ℕ} : Fintype (Kind O d g) :=
  Fintype.ofEquiv _ kindEquiv.symm

def columnMap {I : Type*} (a b : V) (lab : I ↪ W V) : Bool ⊕ I → W V
  | .inl false => liftV a
  | .inl true => liftV b
  | .inr i => lab i

theorem column_inj {I : Type*} (a b : V) (ab : a≠b) (lab : I ↪ W V)
    (outside : ∀i,lab i∉frame a b) : Function.Injective (columnMap a b lab) := by
  have neq : liftV a≠liftV b := fun h => ab (liftV.injective h)
  have oa (i) : lab i≠liftV a := fun h => outside i (h ▸ (inl_mem ..).mpr (Or.inl rfl))
  have ob (i) : lab i≠liftV b := fun h => outside i (h ▸ (inl_mem ..).mpr (Or.inr rfl))
  rintro (r|i) (s|j) h
  · cases r <;> cases s <;> simp_all [columnMap]
  · cases r <;> simp_all [columnMap,eq_comm]
  · cases s <;> simp_all [columnMap]
  · exact congrArg Sum.inr (lab.injective h)

def columns {I : Type*} (a b : V) (ab : a≠b) (lab : I ↪ W V)
    (outside : ∀i,lab i∉frame a b) : (Bool ⊕ I) ↪ W V := ⟨_,column_inj a b ab lab outside⟩

theorem outside_frame_pair (G : SimpleGraph V) (a b : V) (v w : W V)
    (ext : v∉frame a b) (inside : w∈frame a b) (ad : (host G a b).Adj v w) :
    w=liftV a ∨ w=liftV b := by
  cases v with
  | inr i => exact False.elim (ext (inr_mem a b i))
  | inl x =>
    have xa : x≠a := fun h => ext ((inl_mem ..).mpr (Or.inl h))
    have xb : x≠b := fun h => ext ((inl_mem ..).mpr (Or.inr h))
    have row : w∈(host G a b).neighborFinset (liftV x) := (SimpleGraph.mem_neighborFinset ..).mpr ad
    rw [outside_row G xa xb] at row
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp row
    rcases (inl_mem ..).mp inside with rfl|rfl <;> simp

theorem host_columns {I : Type*} (G : SimpleGraph V) (a b : V) (ab : a≠b)
    (imm : graph_is_d_immune (host G a b) 2)
    (lab : I ↪ W V) (labels : ∀v,v∈out (host G a b) (frame a b) ↔ ∃i,lab i=v) :
    let K := host G a b; let S := frame a b
    let outside := fun i => (mem_out.mp ((labels _).mpr ⟨i,rfl⟩)).2
    let col := columns a b ab lab outside
    (∀u∈cubes K,∀v,K.Adj u v → ∃j,col j=v) ∧
    (∀j,col j∈S ↔ j=Sum.inl false ∨ j=Sum.inl true) := by
  let K := host G a b; let S := frame a b
  have off (i) : lab i∉S := (mem_out.mp ((labels _).mpr ⟨i,rfl⟩)).2
  let col := columns a b ab lab off
  constructor
  · intro u uc v ad
    have ou : u∉S := by
      intro m; have four := core_high G ab m; have three := mem_cubes.mp uc
      change K.degree u=3 at three; change 4≤K.degree u at four; omega
    by_cases vs : v∈S
    · rcases outside_frame_pair G a b u v ou vs ad with h|h
      · exact ⟨.inl false,h.symm⟩
      · exact ⟨.inl true,h.symm⟩
    · have nc : v∉cubes K := fun vc => cube_independent K imm uc vc ad
      obtain ⟨i,rfl⟩ := (labels v).mp (mem_out.mpr ⟨nc,vs⟩)
      exact ⟨.inr i,rfl⟩
  · rintro (r|i)
    · cases r <;> simp [columns,columnMap]
    · simpa [columns,columnMap] using off i
end RootLayout2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootFibers2092
open Domination2092 RootData2092
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def mask (G : SimpleGraph V) (col : I ↪ V) (u : V) := Finset.univ.filter (fun i => G.Adj u (col i))
def fiber (G : SimpleGraph V) (col : I ↪ V) (t : Finset I) := (cubes G).filter (fun u => mask G col u=t)
def hit (F : Finset I) (t : Finset I) := (t∩F).Nonempty

@[simp] theorem mem_mask (G : SimpleGraph V) (col : I ↪ V) (u : V) (j : I) :
    j∈mask G col u ↔ G.Adj u (col j) := by simp [mask]

theorem full_mask (G : SimpleGraph V) (col : I ↪ V)
    (complete : ∀u∈cubes G,∀v,G.Adj u v → ∃ i,col i=v)
    {u : V} (uc : u∈cubes G) :
    (mask G col u).map col=G.neighborFinset u := by
  ext v
  simp only [Finset.mem_map,mem_mask,SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨i,ad,eq⟩ => eq ▸ ad,fun ad => by obtain ⟨i,rfl⟩ := complete u uc v ad; exact ⟨i,ad,rfl⟩⟩

theorem sum_fibers (G : SimpleGraph V) (col : I ↪ V) (Q : V→Prop) (F : Finset I→Prop)
    [DecidablePred Q] [DecidablePred F]
    (eq : ∀u∈cubes G, Q u ↔ F (mask G col u)) :
    ((cubes G).filter Q).card=∑t : Finset I, if F t then (fiber G col t).card else 0 := by
  classical
  let Z := (cubes G).filter Q
  change Z.card=_
  rw [Finset.card_eq_sum_card_fiberwise (s:=Z) (t:=Finset.univ) (f:=mask G col) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases yes : F t
  · rw [if_pos yes]; apply congrArg Finset.card; ext u
    simp only [Z,fiber,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨uc,m⟩ => ⟨⟨uc,(eq u uc).mpr (m.symm ▸ yes)⟩,m⟩⟩
  · rw [if_neg yes,Finset.card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u h
    obtain ⟨z,m⟩ := Finset.mem_filter.mp h
    obtain ⟨uc,q⟩ := Finset.mem_filter.mp z
    exact yes (m ▸ (eq u uc).mp q)

theorem marked (G : SimpleGraph V) (S : Finset V) (col : I ↪ V) (F : Finset I)
    (root : ∀j,j∈F ↔ col j∈S) (complete : ∀u∈cubes G,∀v,G.Adj u v → ∃ i,col i=v)
    {u : V} (uc : u∈cubes G) : u∈seen G S ↔ hit F (mask G col u) := by
  constructor
  · intro h
    obtain ⟨v,vs,ad⟩ := Finset.mem_biUnion.mp h
    have vu := (mem_near.mp ad).1
    obtain ⟨i,rfl⟩ := complete u uc v vu.symm
    exact ⟨i,Finset.mem_inter.mpr ⟨(mem_mask ..).mpr vu.symm,(root i).mpr vs⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨ad,m⟩ := Finset.mem_inter.mp hi
    exact sees ((root i).mp m) ((mem_mask ..).mp ad).symm uc

theorem counts (G : SimpleGraph V) (S : Finset V) (col : I ↪ V) (F : Finset I)
    (root : ∀j,j∈F ↔ col j∈S) (complete : ∀u∈cubes G,∀v,G.Adj u v → ∃ i,col i=v)
    (i : I) (visible : Bool) :
    (near G (col i) (if visible then seen G S else cubes G \ seen G S)).card =
      ∑ t : Finset I, if i∈t ∧ (hit F t ↔ visible=true) then (fiber G col t).card else 0 := by
  classical
  let Q := fun u : V => G.Adj (col i) u ∧ ((u∈seen G S) ↔ visible=true)
  have ssub : seen G S⊆cubes G := by
    intro u h; obtain ⟨j,_,ad⟩ := Finset.mem_biUnion.mp h; exact (mem_near.mp ad).2
  have eq : near G (col i) (if visible then seen G S else cubes G \ seen G S)=(cubes G).filter Q := by
    ext u; have imp : u∈seen G S → u∈cubes G := fun h => ssub h
    cases visible <;> simp only [Bool.false_eq_true,if_false,if_true,mem_near,Finset.mem_filter,
      Finset.mem_sdiff,Q,iff_false,iff_true] <;> tauto
  rw [eq]; apply sum_fibers G col Q (fun t => i∈t ∧ (hit F t ↔ visible=true))
  intro u uc; simp only [Q,mem_mask,G.adj_comm (col i) u,marked G S col F root complete uc]

theorem shared_count (G : SimpleGraph V) (S : Finset V) (col : I ↪ V) (F : Finset I)
    (root : ∀j,j∈F ↔ col j∈S) (complete : ∀u∈cubes G,∀v,G.Adj u v → ∃ i,col i=v) :
    ((seen G S).filter (fun u => (near G u S).card=2)).card=
      ∑ t : Finset I, if (t∩F).card=2 then (fiber G col t).card else 0 := by
  have count (u : V) (uc : u∈cubes G) : ((mask G col u)∩F).map col=near G u S := by
    ext v; simp only [Finset.mem_map,Finset.mem_inter,mem_mask,mem_near]
    constructor
    · rintro ⟨i,⟨a,b⟩,rfl⟩; exact ⟨a,(root i).mp b⟩
    · rintro ⟨a,b⟩; obtain ⟨i,rfl⟩ := complete u uc v a; exact ⟨i,⟨a,(root i).mpr b⟩,rfl⟩
  have get (u : V) (uc : u∈cubes G) : ((mask G col u)∩F).card=(near G u S).card := by rw [← count u uc,Finset.card_map]
  have fs : (seen G S).filter (fun u => (near G u S).card=2) =
      (cubes G).filter (fun u => (near G u S).card=2) := by
    ext u; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨su,h⟩; obtain ⟨v,_,ad⟩ := Finset.mem_biUnion.mp su; exact ⟨(mem_near.mp ad).2,h⟩
    · rintro ⟨uc,h⟩
      obtain ⟨v,ad⟩ := Finset.card_pos.mp (show 0<(near G u S).card by omega)
      obtain ⟨a,b⟩ := mem_near.mp ad; exact ⟨sees b a.symm uc,h⟩
  rw [fs]; apply sum_fibers G col (fun u => (near G u S).card=2) (fun t => (t∩F).card=2)
  intro u uc; rw [get u uc]

theorem positive_triples (G : SimpleGraph V) (col : I ↪ V)
    (complete : ∀u∈cubes G,∀v,G.Adj u v → ∃ i,col i=v) {t : Finset I}
    (pos : 0<(fiber G col t).card) : t.card=3 := by
  obtain ⟨u,h⟩ := Finset.card_pos.mp pos
  obtain ⟨uc,rfl⟩ := Finset.mem_filter.mp h
  rw [← Finset.card_map (f:=col),full_mask G col complete uc,G.card_neighborFinset_eq_degree,mem_cubes.mp uc]
end RootFibers2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootModel2092
open Domination2092 RootHost2092 RootData2092 RootLayout2092 RootChildren2092 RootFibers2092
abbrev Core (cs : List ℕ) := Bool ⊕ Index cs
def frameIx (cs : List ℕ) : Finset (Core cs) := {.inl false,.inl true}

structure Data (cs : List ℕ) where
  links : Fin cs.length → Fin cs.length → Bool
  attach : Bool → Index cs → Bool
  mass : Finset (Core cs) → ℕ

def Data.mark {cs : List ℕ} (s : Data cs) (r : Bool) (i : Index cs) := s.attach r i=true
def Data.direct {cs : List ℕ} (s : Data cs) := contact (fun i j => s.links i j=true)
def required {cs : List ℕ} (s : Data cs) (t : Finset (Core cs)) : Prop :=
  (∀ p j, Sum.inr (.needy p j) ∈t → Sum.inr (.owner p)∈t) ∧
  (∀ p j, Sum.inr (.regular p j) ∈t → Sum.inr (.owner p)∈t) ∧
  ∀ i : Index cs, Sum.inr i∈t → J i=1 → D i=1 → L i=2 → B i<2 →
    ∀ j,s.direct i j → Sum.inr j∈t

structure Valid {cs : List ℕ} (s : Data cs) (shared : ℕ) : Prop where
  symm : ∀i j,s.links i j=s.links j i
  loopless : ∀i,s.links i i=false
  normal : RootCanonical2092.canonical (RootLabel2092.readRow cs) (fun i j => s.links i j=true)
  root_degree : ∀ i,(Finset.univ.filter (fun r : Bool => s.mark r i)).card=J i
  direct_degree : ∀i,(Finset.univ.filter (s.direct i)).card=D i
  triple : ∀t,0<s.mass t → t.card=3 ∧ required s t
  row_sums : ∀i (vis : Bool),
    (∑ t : Finset (Core cs),if Sum.inr i∈t ∧ (hit (frameIx cs) t ↔ vis=true) then s.mass t else 0)=
      (if vis then B i else L i-B i)
  both : (∑ t : Finset (Core cs),if (t∩frameIx cs).card=2 then s.mass t else 0)=shared

variable {V : Type*} [Fintype V] [DecidableEq V]
theorem read_model (G : SimpleGraph V) (a b : V) (ab : a≠b) (imm : graph_is_d_immune (host G a b) 2)
    {cs : List ℕ} (lab : Index cs ↪ W V) (lay : Realizes (host G a b) (frame a b) cs lab) :
    let K := host G a b; let S := frame a b
    let off := fun i => (mem_out.mp ((lay.range _).mpr ⟨i,rfl⟩)).2
    let col := columns a b ab lab off
    let s : Data cs := ⟨fun i j => decide (K.Adj (lab (.owner i)) (lab (.owner j))),
      fun r i => decide (K.Adj (col (.inl r)) (lab i)),fun t => (fiber K col t).card⟩
    Valid s (repeated K S) := by
  classical
  let K := host G a b; let S := frame a b
  have sx (i) : lab i∈out K S := (lay.range _).mpr ⟨i,rfl⟩
  let off := fun i => (mem_out.mp (sx i)).2
  let col := columns a b ab lab off
  let s : Data cs := ⟨fun i j => decide (K.Adj (lab (.owner i)) (lab (.owner j))),
    fun r i => decide (K.Adj (col (.inl r)) (lab i)),fun t => (fiber K col t).card⟩
  change Valid s (repeated K S)
  have sz := frame_size ab
  change S.card=5 at sz
  have hn := Finset.card_le_univ S
  have sub : S⊆(cubes K)ᶜ := by
    intro u hu; apply Finset.mem_compl.mpr; intro uc
    have a := core_high G ab hu; have b := mem_cubes.mp uc
    change 4≤K.degree u at a; change K.degree u=3 at b; omega
  obtain ⟨complete,core⟩ := host_columns G a b ab imm lab lay.range
  have cc : ∀u∈cubes K,∀v,K.Adj u v → ∃j,col j=v := complete
  have marks (v : Core cs) : v∈frameIx cs ↔ col v∈S := by
    rw [show col v∈S ↔ _ from core v]; simp [frameIx]
  let rootlab : Bool ↪ W V := Function.Embedding.inl.trans col
  have roots (i : Index cs) :
      (Finset.univ.filter (fun r : Bool => s.mark r i)).map rootlab=near K (lab i) S := by
    ext v
    constructor
    · intro h; obtain ⟨r,m,rfl⟩ := Finset.mem_map.mp h
      have ad : K.Adj (col (.inl r)) (lab i) := of_decide_eq_true (Finset.mem_filter.mp m).2
      refine mem_near.mpr ⟨ad.symm, (marks (.inl r)).mp ?_⟩
      cases r <;> simp [frameIx]
    · intro h; obtain ⟨ad,m⟩ := mem_near.mp h
      rcases outside_frame_pair G a b _ _ (off i) m ad with eq|eq
      · exact Finset.mem_map.mpr ⟨false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (eq ▸ ad.symm)⟩,eq.symm⟩
      · exact Finset.mem_map.mpr ⟨true,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (eq ▸ ad.symm)⟩,eq.symm⟩
  have link (i j) : s.direct i j ↔ K.Adj (lab i) (lab j) := by
    simpa only [Data.direct,s,decide_eq_true_eq] using (lay.edges i j).symm
  have direct (i) : (Finset.univ.filter (s.direct i)).map lab=near K (lab i) (out K S) := by
    ext w; simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,mem_near,link]
    constructor
    · rintro ⟨j,ad,rfl⟩; exact ⟨ad,sx _⟩
    · rintro ⟨ad,wx⟩; obtain ⟨j,rfl⟩ := (lay.range _).mp wx; exact ⟨j,ad,rfl⟩
  have zsub : seen K S⊆cubes K := by
    intro u h; obtain ⟨v,_,ad⟩ := Finset.mem_biUnion.mp h; exact (mem_near.mp ad).2
  have j2 (u) (uc : u∈cubes K) : (near K u S).card≤2 := by
    have outside : u∉S := fun m => (Finset.mem_compl.mp (sub m)) uc
    have bound : near K u S⊆({liftV a,liftV b}:Finset (W V)) := by
      intro v h; obtain ⟨ad,m⟩ := mem_near.mp h
      simpa using outside_frame_pair G a b _ _ outside m ad
    exact (Finset.card_le_card bound).trans (by simp [show liftV a≠liftV b from fun e => ab (liftV.injective e)])
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j; simp only [s,K.adj_comm (lab (.owner i)) (lab (.owner j))]
  · intro i; simp [s]
  · simpa only [s,decide_eq_true_eq] using lay.canonical
  · intro i; rw [← Finset.card_map (f:=rootlab),roots,lay.roots]
  · intro i; rw [← Finset.card_map (f:=lab),direct,lay.direct]
  · intro t pos
    have three := positive_triples K col cc pos
    obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
    obtain ⟨uc,eq⟩ := Finset.mem_filter.mp hu
    change mask K col u=t at eq; subst t
    have row (i : Index cs) : Sum.inr i∈mask K col u ↔ u∈near K (lab i) (cubes K) := by
      simp only [mem_mask,mem_near]; change K.Adj u (lab i) ↔ K.Adj (lab i) u ∧ u∈cubes K
      simp [uc,K.adj_comm u (lab i)]
    refine ⟨three,fun p j h => (row _).mpr (lay.needy_share p j ((row _).mp h)),
      fun p j h => (row _).mpr (lay.regular_share p j ((row _).mp h)),?_⟩
    intro i mem ji di li bi j dj
    have q := forced_contact_for_partial_visibility K imm (by omega) S sub ((lay.roots i).trans ji)
      ((lay.direct i).trans di) ((lay.leaves i).trans li) ((lay.seen i).trans_lt bi) ((link i j).mp dj) (sx j) u ((row i).mp mem)
    exact (row j).mpr (mem_near.mpr ⟨q,uc⟩)
  · intro i vis
    have c := (counts K S col (frameIx cs) marks cc (.inr i) vis).symm
    change _=(near K (lab i) (if vis then seen K S else cubes K \ seen K S)).card at c
    rw [c]; cases vis
    · have eq := inc_right K ({lab i}:Finset (W V)) zsub
      simp only [inc,Finset.sum_singleton] at eq
      change (near K (lab i) (cubes K \ seen K S)).card=L i-B i
      change (near K (lab i) (cubes K \ seen K S)).card + (near K (lab i) (seen K S)).card = (near K (lab i) (cubes K)).card at eq
      have hs := lay.seen i; have hl := lay.leaves i
      rw [← hl,← hs]; exact Nat.eq_sub_of_add_eq eq
    · exact lay.seen i
  · exact (shared_count K S col (frameIx cs) marks cc).symm.trans (leaf_counts K imm S sub j2).2.2.2

end RootModel2092
end

open scoped Classical in
open Domination2092 RootHost2092 RootData2092 RootLayout2092 RootLabel2092 RootModel2092 RootFibers2092 in
theorem cheap_locked_two_root_layer_realizes_valid_finite_incidence_data {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : RootFinite2092.dominated G a b) (lock : RootFinite2092.locked G a b)
    (price : RootFinite2092.cheap G) (none : ¬attachment G a b) :
    let K := host G a b; let S := frame a b; let z := repeated K S
    ∃ (cs : List ℕ) (lab : Index cs ↪ W V) (lay : Realizes K S cs lab),
      z≤2 ∧ cs∈bags 14 0 (14-6*z) ∧ admitted cs z (Fintype.card V) ∧
      let off := fun i => (mem_out.mp ((lay.range _).mpr ⟨i,rfl⟩)).2
      let col := columns a b ab lab off
      Valid (⟨fun i j => decide (K.Adj (lab (.owner i)) (lab (.owner j))),
        fun r i => decide (K.Adj (col (.inl r)) (lab i)),fun t => (fiber K col t).card⟩ : Data cs) z := by
  classical
  let K := host G a b; let S := frame a b
  have imm := no_cut G ab lock
  have sz : S.card=5 := frame_size ab
  have hn := Finset.card_le_univ S
  have sub : S⊆(cubes K)ᶜ := by
    intro v m; apply Finset.mem_compl.mpr; intro vc
    have h := core_high G ab m; have d := mem_cubes.mp vc
    change 4≤K.degree v at h; change K.degree v=3 at d; omega
  obtain ⟨f,cs,bag,cap,num,tally,owner⟩ := profile_in_finite_search G ab bare dom lock price none
  obtain ⟨lab,lay⟩ := layout K imm (by omega) S sub cs f owner (bag_range bag) tally
  exact ⟨cs,lab,lay,cap,bag,num,read_model G a b ab imm lab lay⟩
