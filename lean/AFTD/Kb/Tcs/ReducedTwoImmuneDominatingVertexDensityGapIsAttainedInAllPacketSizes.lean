import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDCut

/-!
# reduced_two_immune_dominating_vertex_density_gap_is_attained_in_all_packet_sizes

Topic: graphs   Node: 34c6357f55c2

Provenance: original. Related work: Original partial work toward Question 1 of arXiv:2611.26556 (OP-2092).

For every natural number k ≥ 1, the finite vertex type SharpLayer2092.Vertex k has cardinality 22k+1 and admits a simple graph G and a distinguished vertex p with the following properties. G has exactly 48k edges and admits no degree-two cut. The distinguished vertex p itself has degree different from three. Every vertex v distinct from p whose degree is different from three is adjacent to p. There are no finite vertex sets C and U of cardinalities three and four respectively such that p is outside C, every vertex of U has degree three, and each vertex in C has neighbor set exactly the union of the singleton {p} with U.
-/

open Finset
namespace SharpLayer2092
abbrev Group (k : ℕ) := Fin k × Fin 3
abbrev Vertex (k : ℕ) := Unit ⊕ ((Group k × Fin 3) ⊕ ((Group k × Fin 4) ⊕ Fin k))
def hub {k : ℕ} : Vertex k := .inl ()
def sat {k : ℕ} (g : Group k) (i : Fin 3) : Vertex k := .inr (.inl (g,i))
def ordinary {k : ℕ} (g : Group k) (j : Fin 4) : Vertex k := .inr (.inr (.inl (g,j)))
def bridge {k : ℕ} (a : Fin k) : Vertex k := .inr (.inr (.inr a))
def rel {k : ℕ} : Vertex k → Vertex k → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl (g,_)), .inr (.inr (.inl (h,_))) => g=h
  | .inr (.inr (.inl (h,_))), .inr (.inl (g,_)) => g=h
  | .inr (.inl (g,i)), .inr (.inr (.inr b)) => g.1=b ∧ i=0
  | .inr (.inr (.inr b)), .inr (.inl (g,i)) => g.1=b ∧ i=0
  | _,_ => False

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := rel
  symm := by
    constructor
    rintro (u|⟨g,i⟩|⟨h,j⟩|a) (v|⟨g',i'⟩|⟨h',j'⟩|b) <;> simp [rel]
  loopless := by constructor; rintro (u|⟨g,i⟩|⟨g,j⟩|a) <;> simp [rel]

open scoped Classical
noncomputable section
def satellites {k : ℕ} (g : Group k) := Finset.univ.image (sat g)
def leaves {k : ℕ} (g : Group k) := Finset.univ.image (ordinary g)
def anchors {k : ℕ} (a : Fin k) := Finset.univ.image (fun j : Fin 3 => sat (a,j) 0)
def allSat (k : ℕ) := Finset.univ.image (fun v : Group k × Fin 3 => sat v.1 v.2)
theorem scard {k : ℕ} (g : Group k) : (satellites g).card=3 := by
  have inj : Function.Injective (sat g) := by intro i j h; simpa [sat] using h
  simp [satellites,Finset.card_image_of_injective _ inj]
theorem lcard {k : ℕ} (g : Group k) : (leaves g).card=4 := by
  have inj : Function.Injective (ordinary g) := by intro i j h; simpa [ordinary] using h
  simp [leaves,Finset.card_image_of_injective _ inj]
theorem acard {k : ℕ} (a : Fin k) : (anchors a).card=3 := by
  have inj : Function.Injective (fun j : Fin 3 => sat (a,j) 0) := by intro i j h; simpa [sat] using h
  simp [anchors,Finset.card_image_of_injective _ inj]
theorem hcard (k : ℕ) : (allSat k).card=9*k := by
  have inj : Function.Injective (fun v : Group k × Fin 3 => sat v.1 v.2) := by
    rintro ⟨g,i⟩ ⟨h,j⟩ eq; simpa [sat] using eq
  simp [allSat,Finset.card_image_of_injective _ inj,Group]; omega

theorem hub_row (k : ℕ) : (graph k).neighborFinset hub=allSat k := by
  ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with u|⟨g,i⟩|⟨g,j⟩|a <;> simp [allSat,hub,sat,graph,rel]
theorem sat_row {k : ℕ} (g : Group k) (i : Fin 3) :
    (graph k).neighborFinset (sat g i)=insert hub (if i=0 then insert (bridge g.1) (leaves g) else leaves g) := by
  ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with u|⟨h,j⟩|⟨h,j⟩|a <;>
    by_cases e : i=0 <;> simp [sat,leaves,ordinary,hub,bridge,graph,rel,e,eq_comm]
theorem leaf_row {k : ℕ} (g : Group k) (j : Fin 4) :
    (graph k).neighborFinset (ordinary g j)=satellites g := by
  ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with u|⟨h,i⟩|⟨h,t⟩|a <;> simp [ordinary,graph,rel,satellites,sat,eq_comm]
theorem bridge_row {k : ℕ} (a : Fin k) : (graph k).neighborFinset (bridge a)=anchors a := by
  ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with u|⟨⟨b,h⟩,i⟩|⟨g,j⟩|b <;> simp [bridge,graph,rel,anchors,sat,eq_comm]

theorem degrees (k : ℕ) :
    (graph k).degree hub=9*k ∧
    (∀ (g : Group k) (i : Fin 3), (graph k).degree (sat g i)=if i=0 then 6 else 5) ∧
    (∀ (g : Group k) (j : Fin 4), (graph k).degree (ordinary g j)=3) ∧
    (∀ b : Fin k,(graph k).degree (bridge b)=3) := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree,hub_row,hcard,sat_row,leaf_row,bridge_row,scard,acard,
    true_and,and_true,implies_true]
  intro g i
  have h0 : hub ∉ leaves g := by simp [leaves,hub,ordinary]
  have h1 : bridge g.1 ∉ leaves g := by simp [leaves,bridge,ordinary]
  have h2 : hub ∉ insert (bridge g.1) (leaves g) := by
    simp only [Finset.mem_insert,not_or]; exact ⟨by simp [hub,bridge],h0⟩
  by_cases q : i=0
  · rw [if_pos q,if_pos q,Finset.card_insert_of_notMem h2,Finset.card_insert_of_notMem h1,lcard]
  · rw [if_neg q,if_neg q,Finset.card_insert_of_notMem h0,lcard]

theorem order_edges (k : ℕ) : Fintype.card (Vertex k)=22*k+1 ∧ (graph k).edgeFinset.card=48*k := by
  constructor
  · simp [Vertex,Group]; omega
  have ⟨dh,ds,dl,db⟩ := degrees k
  have s (g : Group k) : (∑ i : Fin 3, (graph k).degree (sat g i))=16 := by
    simp [ds,Fin.sum_univ_three]
  have total := (graph k).sum_degrees_eq_twice_card_edges
  have eq : (∑ v : Vertex k,(graph k).degree v)=96*k := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ _u : Unit,(graph k).degree hub) + ((∑ v : Group k × Fin 3,(graph k).degree (sat v.1 v.2))+
      ((∑ v : Group k × Fin 4,(graph k).degree (ordinary v.1 v.2))+(∑ b : Fin k,(graph k).degree (bridge b))))=_
    simp only [dh,Fintype.sum_prod_type,s,dl,db,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ,
      Fintype.card_fin,Fintype.card_unique,Fintype.card_prod,Group]; omega
  omega

theorem lock_biclique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A B T : Finset V} (a3 : 3≤A.card) (b5 : 5≤B.card)
    (links : ∀ a∈A, ∀ b∈B, G.Adj a b) (cut : graph_is_d_cut G 2 T) :
    ∀ a∈A, ∀ b∈B, a∈T ↔ b∈T := by
  classical
  have inside {u : V} {L : Finset V} (ut : u∈T) (adj : ∀ w∈L,G.Adj u w) : (L \ T).card≤2 := by
    apply (Finset.card_le_card ?_).trans (cut.2.2.1 u ut)
    intro i h; obtain ⟨ii,it⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (adj i ii),it⟩
  have outside {u : V} {L : Finset V} (ut : u∉T) (adj : ∀ w∈L,G.Adj u w) : (L ∩ T).card≤2 := by
    apply (Finset.card_le_card ?_).trans (cut.2.2.2 u (Finset.mem_compl.mpr ut))
    intro i h; obtain ⟨ii,it⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (adj i ii),it⟩
  have same {u v : V} (ua : u∈A) (va : v∈A) (ur : u∈T) : v∈T := by
    by_contra vb
    have i := inside ur (links u ua); have o := outside vb (links v va)
    have t := Finset.card_sdiff_add_card_inter B T; omega
  intro a aa b bb
  have rev (i : V) (ia : i∈A) := (links i ia b bb).symm
  constructor
  · intro ar; by_contra blue
    have eq : A ∩ T=A := Finset.inter_eq_left.mpr (fun _ h => same aa h ar)
    have o := outside blue rev; rw [eq] at o; omega
  · intro br; by_contra blue
    have eq : A \ T=A := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun i ia ir => blue (same ia aa ir)))
    have i := inside br rev; rw [eq] at i; omega

theorem immune (k : ℕ) : graph_is_d_immune (graph k) 2 := by
  classical
  rintro ⟨T,cut⟩
  have srow (g : Group k) := lock_biclique (graph k) (T := T) (A := satellites g) (B := insert hub (leaves g))
    (by rw [scard]) (by have h : hub∉leaves g := by simp [hub,leaves,ordinary]
                        rw [Finset.card_insert_of_notMem h,lcard])
    (by intro i hi b hb
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
        rcases Finset.mem_insert.mp hb with rfl|leaf
        · trivial
        · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp leaf; rfl) cut
  have ss (g : Group k) (i : Fin 3) : sat g i ∈ T ↔ hub∈T :=
    srow g _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) _ (Finset.mem_insert_self _ _)
  have ll (g : Group k) (j : Fin 4) : ordinary g j ∈ T ↔ hub∈T := by
    have v := srow g _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩) _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    exact v.symm.trans (ss g 0)
  have bb (a : Fin k) : bridge a ∈ T ↔ hub∈T := by
    have all {x : Vertex k} (h : x∈anchors a) : x∈T ↔ hub∈T := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact ss _ _
    constructor
    · intro yes; by_contra blue
      have eq : anchors a \ T=anchors a := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun _ h r => blue ((all h).mp r)))
      have cap := cut.2.2.1 _ yes
      rw [bridge_row,eq,acard] at cap; omega
    · intro yes; by_contra blue
      have eq : anchors a ∩ T=anchors a := Finset.inter_eq_left.mpr (fun _ h => (all h).mpr yes)
      have cap := cut.2.2.2 _ (Finset.mem_compl.mpr blue)
      rw [bridge_row,eq,acard] at cap; omega
  have all (x : Vertex k) : x∈T ↔ hub∈T := by
    rcases x with u|⟨g,i⟩|⟨g,j⟩|b
    · cases u; rfl
    · exact ss g i
    · exact ll g j
    · exact bb b
  obtain ⟨x,xt⟩ := cut.1; obtain ⟨y,yt⟩ := cut.2.1
  exact (Finset.mem_compl.mp yt) ((all y).mpr ((all x).mp xt))

theorem no_attachment (k : ℕ) (pos : 1≤k) :
    (∀ v : Vertex k, (graph k).degree v≠3 → v≠hub → (graph k).Adj v hub) ∧
    ¬∃ C U : Finset (Vertex k), C.card=3 ∧ U.card=4 ∧ hub∉C ∧
      (∀ u∈U,(graph k).degree u=3) ∧ (∀ v∈C,(graph k).neighborFinset v=insert hub U) := by
  classical
  obtain ⟨dh,ds,dl,db⟩ := degrees k
  constructor
  · rintro (u|⟨g,i⟩|⟨g,j⟩|a) high off
    · cases u; exact False.elim (off rfl)
    · trivial
    · exact False.elim (high (dl g j))
    · exact False.elim (high (db a))
  rintro ⟨C,U,cs,us,hc,uc,rows⟩
  have hu : hub ∉ U := fun h => by have d := uc _ h; omega
  have deg (v : Vertex k) (vc : v∈C) : (graph k).degree v=5 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,rows v vc,Finset.card_insert_of_notMem hu,us]
  obtain ⟨v,vc⟩ := Finset.card_pos.mp (by omega : 0<C.card)
  have dg := deg v vc
  rcases v with unit|⟨g,i⟩|⟨g,j⟩|a
  · cases unit; exact hc vc
  · let l := ordinary g 0
    have join : (graph k).Adj (sat g i) l := rfl
    have lu : l∈U := by
      have e := ((graph k).mem_neighborFinset _ _).mpr join
      rw [rows (sat g i) vc] at e
      exact (Finset.mem_insert.mp e).resolve_left (by simp [l,ordinary,hub])
    have incl : C⊆satellites g := by
      intro w wc
      have adj : (graph k).Adj w l := ((graph k).mem_neighborFinset _ _).mp (by rw [rows _ wc]; exact Finset.mem_insert_of_mem lu)
      have k' := ((graph k).mem_neighborFinset _ _).mpr adj.symm
      rwa [leaf_row] at k'
    have eq := Finset.eq_of_subset_of_card_le incl (by rw [scard,cs])
    have inside : sat g 0∈C := eq.symm ▸ Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    have d := deg _ inside
    rw [ds,if_pos rfl] at d; omega
  · exact (by change (graph k).degree (ordinary g j)=5 at dg; have h := dl g j; omega : False)
  · exact (by change (graph k).degree (bridge a)=5 at dg; have h := db a; omega : False)

end
end SharpLayer2092

open scoped Classical in
theorem reduced_two_immune_dominating_vertex_density_gap_is_attained_in_all_packet_sizes (k : ℕ) (hk : 1≤k) :
    ∃ (G : SimpleGraph (SharpLayer2092.Vertex k)) (p : SharpLayer2092.Vertex k),
      Fintype.card (SharpLayer2092.Vertex k)=22*k+1 ∧ G.edgeFinset.card=48*k ∧ graph_is_d_immune G 2 ∧ G.degree p≠3 ∧
      (∀ v,G.degree v≠3 → v≠p → G.Adj v p) ∧
      ¬∃ C U : Finset (SharpLayer2092.Vertex k), C.card=3 ∧ U.card=4 ∧ p∉C ∧
        (∀ i∈U,G.degree i=3) ∧ (∀ i∈C,G.neighborFinset i=insert p U) := by
  classical
  obtain ⟨sz,edges⟩ := SharpLayer2092.order_edges k
  have d := (SharpLayer2092.degrees k).1
  obtain ⟨dom,reduced⟩ := SharpLayer2092.no_attachment k hk
  exact ⟨SharpLayer2092.graph k,SharpLayer2092.hub,sz,edges,SharpLayer2092.immune k,by omega,dom,reduced⟩
