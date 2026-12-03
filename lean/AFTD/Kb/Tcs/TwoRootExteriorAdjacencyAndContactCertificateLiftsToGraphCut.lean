import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.C

/-!
# two_root_exterior_adjacency_and_contact_certificate_lifts_to_graph_cut

Topic: graphs   Node: 22d06802a396

Provenance: helper lemma. Original graph-to-certificate lifting step toward Question 1 of arXiv:2611.26556, OP-2092.

Let an injection label exactly the vertices other than two distinct nonadjacent roots of a finite simple graph. Suppose the indexed neighbor sets agree with all exterior edges, and A and B list the exterior neighbors of the two roots. An exterior coloring that passes the direct adjacency and root-contact load checks gives a genuine two-cut of the graph. The second root is blue and the first has the prescribed color. When the first is red, both root loads are at most one.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootPort2092
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The right root is blue. The left root can be red for separation or blue for an interior cut. -/
def sideOK (adj : I→Finset I) (A B : Finset I) (red : Bool) (C : Finset I) : Prop :=
  (red=true ∨ C.Nonempty) ∧
  (if red then (A \ C).card else (A∩C).card) ≤ (if red then 1 else 2) ∧
  (B∩C).card ≤ (if red then 1 else 2) ∧
  ∀i,(if i∈C then (adj i \ C).card else (adj i ∩ C).card) +
      (if i∈A ∧ ((i∈C) ↔ red=false) then 1 else 0) +
      (if i∈B ∧ i∈C then 1 else 0) ≤ 2

def cutLoad (N T : Finset V) (i : V) := if i∈T then (N \ T).card else (N∩T).card

theorem separate_rows (G : SimpleGraph V) (a b : V) (ab : a≠b) (bare : ¬G.Adj a b)
    (lab : I ↪ V) (off : ∀ i,lab i≠a ∧ lab i≠b)
    (onto : ∀ v,v≠a → v≠b → ∃i,lab i=v)
    (adj : I→Finset I) (A B : Finset I)
    (edges : ∀i j, j∈adj i ↔ G.Adj (lab i) (lab j))
    (left : ∀i,i∈A ↔ G.Adj a (lab i)) (right : ∀i,i∈B ↔ G.Adj b (lab i))
    (red : Bool) (C : Finset I) (ok : sideOK adj A B red C) :
    ∃ T : Finset V, (a∈T ↔ red=true) ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
      (red=true → (G.neighborFinset a \ T).card≤1 ∧ (G.neighborFinset b ∩ T).card≤1) := by
  classical
  let D := C.map lab
  let T := if red=true then insert a D else D
  have xa : a∉D := fun h => by obtain ⟨i,_,h⟩ := Finset.mem_map.mp h; exact (off i).1 h
  have xb : b∉D := fun h => by obtain ⟨i,_,h⟩ := Finset.mem_map.mp h; exact (off i).2 h
  have aa : a∈T ↔ red=true := by cases red <;> simp [T,xa]
  have bb : b∉T := by cases red <;> simp [T,xb,ab.symm]
  have ll (i : I) : lab i∈T ↔ i∈C := by cases red <;> simp [T,D,(off i).1]
  have la : G.neighborFinset a=A.map lab := by
    ext v
    constructor
    · intro h
      have av := (G.mem_neighborFinset _ _).mp h
      obtain ⟨i,rfl⟩ := onto v av.ne.symm (fun e => bare (e ▸ av))
      exact Finset.mem_map.mpr ⟨i,(left i).mpr av,rfl⟩
    · rintro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (G.mem_neighborFinset _ _).mpr ((left i).mp hi)
  have lb : G.neighborFinset b=B.map lab := by
    ext v
    constructor
    · intro h
      have bv := (G.mem_neighborFinset _ _).mp h
      obtain ⟨i,rfl⟩ := onto v (fun e => bare (e ▸ bv.symm)) bv.ne.symm
      exact Finset.mem_map.mpr ⟨i,(right i).mpr bv,rfl⟩
    · intro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (G.mem_neighborFinset _ _).mpr ((right i).mp hi)
  have inter (N : Finset I) : N.map lab ∩ T=(N∩C).map lab := by
    ext v
    constructor
    · intro h
      obtain ⟨mem,t⟩ := Finset.mem_inter.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp mem
      exact Finset.mem_map.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,(ll i).mp t⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨m,c⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨i,m,rfl⟩,(ll i).mpr c⟩
  have diff (N : Finset I) : N.map lab \ T=(N \ C).map lab := by
    ext v
    constructor
    · intro h
      obtain ⟨mem,t⟩ := Finset.mem_sdiff.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp mem
      exact Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun h => t ((ll i).mpr h)⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨m,c⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,m,rfl⟩,fun h => c ((ll i).mp h)⟩
  obtain ⟨non,al,bl,inner⟩ := ok
  have ar : cutLoad (G.neighborFinset a) T a≤(if red then 1 else 2) := by
    simpa only [cutLoad,aa,la,diff,inter,Finset.card_map] using al
  have br : cutLoad (G.neighborFinset b) T b≤(if red then 1 else 2) := by
    simpa only [cutLoad,bb,if_false,lb,inter,Finset.card_map] using bl
  have src (i : I) : G.neighborFinset (lab i)=
      ((adj i).map lab ∪ (if i∈A then {a} else ∅)) ∪ (if i∈B then {b} else ∅) := by
    ext v
    by_cases va : v=a
    · subst v
      have nm : a∉(adj i).map lab := by intro h; obtain ⟨j,_,e⟩ := Finset.mem_map.mp h; exact (off j).1 e
      by_cases ia : i∈A <;> by_cases ib : i∈B <;> simp [ia,ib,nm,ab,← left i,G.adj_comm (lab i) a]
    by_cases vb : v=b
    · subst v
      have nm : b∉(adj i).map lab := by intro h; obtain ⟨j,_,e⟩ := Finset.mem_map.mp h; exact (off j).2 e
      by_cases ia : i∈A <;> by_cases ib : i∈B <;> simp [ia,ib,nm,ab.symm,← right i,G.adj_comm (lab i) b]
    obtain ⟨j,rfl⟩ := onto v va vb
    by_cases ia : i∈A <;> by_cases ib : i∈B <;> simp [ia,ib,va,vb,edges]
  have count (i : I) : cutLoad (G.neighborFinset (lab i)) T (lab i)≤2 := by
    let X := (adj i).map lab
    have na : a∉X := by intro h; obtain ⟨j,_,e⟩ := Finset.mem_map.mp h; exact (off j).1 e
    have nb : b∉X := by intro h; obtain ⟨j,_,e⟩ := Finset.mem_map.mp h; exact (off j).2 e
    have nia : a∉X∩T := fun h => na (Finset.mem_inter.mp h).1
    have nib : b∉X∩T := fun h => nb (Finset.mem_inter.mp h).1
    have nda : a∉X \ T := fun h => na (Finset.mem_sdiff.mp h).1
    have ndb : b∉X \ T := fun h => nb (Finset.mem_sdiff.mp h).1
    have cI : (X∩T).card=((adj i)∩C).card := by change ((adj i).map lab ∩ T).card=_; rw [inter,Finset.card_map]
    have cD : (X \ T).card=((adj i) \ C).card := by change ((adj i).map lab \ T).card=_; rw [diff,Finset.card_map]
    rw [cutLoad,src]
    change (if lab i∈T then (((X ∪ _) ∪ _) \ T).card else (((X ∪ _) ∪ _) ∩ T).card)≤2
    have h := inner i
    cases red <;> by_cases ra : i∈A <;> by_cases rb : i∈B <;> by_cases ci : i∈C <;>
      simp_all only [ll,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
        iff_true,iff_false,not_true_eq_false,Finset.union_empty,Finset.union_singleton,
        Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.insert_sdiff_of_mem,
        Finset.insert_sdiff_of_notMem,Finset.card_insert_of_notMem,Finset.mem_insert,ab.symm,
        and_true,and_false,true_and,false_and,not_or,add_zero] <;> omega
  have total (v : V) : cutLoad (G.neighborFinset v) T v≤2 := by
    by_cases va : v=a
    · subst v; exact ar.trans (by cases red <;> decide)
    by_cases vb : v=b
    · subst v; exact br.trans (by cases red <;> decide)
    obtain ⟨i,rfl⟩ := onto v va vb; exact count i
  have pos : T.Nonempty := by
    rcases non with r|⟨i,c⟩
    · exact ⟨a,aa.mpr r⟩
    · exact ⟨lab i,(ll i).mpr c⟩
  refine ⟨T,aa,bb,⟨pos,⟨b,Finset.mem_compl.mpr bb⟩,?_,?_⟩,?_⟩
  · intro v m; simpa [cutLoad,m] using total v
  · intro v m; simpa [cutLoad,Finset.mem_compl.mp m] using total v
  · intro r; have ma := aa.mpr r
    exact ⟨by simpa [cutLoad,ma,r] using ar,by simpa [cutLoad,bb,r] using br⟩
end RootPort2092
end

open scoped Classical in
open RootPort2092 in
theorem two_root_exterior_adjacency_and_contact_certificate_lifts_to_graph_cut {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V) (ab : a≠b) (bare : ¬G.Adj a b)
    (lab : I ↪ V) (off : ∀ i,lab i≠a ∧ lab i≠b)
    (onto : ∀ v,v≠a → v≠b → ∃i,lab i=v)
    (adj : I→Finset I) (A B : Finset I)
    (edges : ∀i j, j∈adj i ↔ G.Adj (lab i) (lab j))
    (left : ∀i,i∈A ↔ G.Adj a (lab i)) (right : ∀i,i∈B ↔ G.Adj b (lab i))
    (red : Bool) (C : Finset I) (ok : sideOK adj A B red C) :
    ∃ T : Finset V, (a∈T ↔ red=true) ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
      (red=true → (G.neighborFinset a \ T).card≤1 ∧ (G.neighborFinset b ∩ T).card≤1) := by
  exact separate_rows G a b ab bare lab off onto adj A B edges left right red C ok
