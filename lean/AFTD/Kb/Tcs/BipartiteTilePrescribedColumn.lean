import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteOptimalPartitionSeparation
import AFTD.Kb.Tcs.BipartitePartitionFourOrSix
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit

/-!
# bipartite_tile_prescribed_column

Topic: graphs   Node: 7a1807449534

Provenance: helper lemma. IN-3425. Application of the path-preserving separation theorem for OP-3897 to the maximum partition formulation in the session 5 cycle separation note.

In an orientation of a complete bipartite graph on a vertex type with Boolean sides, take a maximum-cardinality partition of the finite arc set into nonempty sets separately balanced at each vertex. Specify a vertex z on side true. There is a partition of the same kind with the same number of blocks in which every block incident to z has four arcs. Every pair of arcs entering and leaving z in a common original block still occurs together in a four-arc block.
-/

namespace SixReduction.Mated
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {s t : E → V} {side : V → Bool} {P : Multiset (Finset E)}
  {i j k z : V}

def Strip (s t : E → V) (P : Multiset (Finset E)) (z i j : V) : Prop :=
  ∃ a b, s a = i ∧ t a = z ∧ s b = z ∧ t b = j ∧ Together P a b

def ColumnPairs (s t : E → V) (P : Multiset (Finset E)) (z i j : V) : Prop :=
  Strip s t P z i j ∨ Strip s t P z j i

omit [DecidableEq E] [DecidableEq V] in
lemma Strip.rev (h : Strip s t P z i j) : Strip t s P z j i := by
  obtain ⟨a,b,sa,ta,sb,tb,B,hB,ha,hb⟩ := h
  exact ⟨b,a,tb,sb,ta,sa,B,hB,hb,ha⟩

lemma Strip.unique (G : Board s t side)
    (valid : Part s t P) (mx : ∀ Q, Part s t Q → Q.card ≤ P.card)
    (h : Strip s t P z i j) (r : Strip s t P z i k) : j = k := by
  obtain ⟨a,b,sa,ta,sb,tb,B,hB,ha,hb⟩ := h
  obtain ⟨c,d,sc,tc,sd,td,T,hT,hc,hd⟩ := r
  have eq := G.uniq a c (sa.trans sc.symm) (ta.trans tc.symm)
  subst c
  have e := same_block valid hB hT ha hc
  subst T
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hB
  have bd := bipartite_balanced_block_unique_exit valid mx hb hd (sb.trans sd.symm)
  exact tb.symm.trans ((congrArg t bd).trans td)

omit [DecidableEq E] [DecidableEq V] in
lemma Strip.opposed (G : Board s t side)
    (h : Strip s t P z i j) (r : Strip s t P z k i) : False := by
  obtain ⟨a,b,sa,ta,_⟩ := h
  obtain ⟨c,d,_,_,sd,td,_⟩ := r
  exact G.noRev a d (sa.trans td.symm) (ta.trans sd.symm)

lemma pairingAt (G : Board s t side) (hz : side z = true)
    (valid : Part s t P) (mx : ∀ Q, Part s t Q → Q.card ≤ P.card) :
    Pairing side (ColumnPairs s t P z) := by
  constructor
  · rintro i j (⟨a,b,sa,ta,_⟩|⟨a,b,_,_,sb,tb,_⟩)
    · have e := G.cross a
      rw [sa,ta,hz] at e
      exact Bool.eq_false_iff.mpr e
    · have e := (G.cross b).symm
      rw [sb,tb,hz] at e
      exact Bool.eq_false_iff.mpr e
  · exact fun h => Or.symm h
  · rintro i j h e
    subst j
    have r := or_self_iff.mp h
    exact r.opposed G r
  · rintro i j k (u|u) (v|v)
    · exact u.unique G valid mx v
    · exact (u.opposed G v).elim
    · exact (v.opposed G u).elim
    · exact u.rev.unique G.rev valid.rev (fun Q p => mx Q p.rev) v.rev

end SixReduction.Mated

open SixReduction SixReduction.Mated Finset in
theorem bipartite_tile_prescribed_column {E V : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] {s t : E → V} {side : V → Bool} {P : Multiset (Finset E)}
    (G : Board s t side) (z : V) (hz : side z = true)
    (valid : Part s t P) (mx : ∀ Q, Part s t Q → Q.card ≤ P.card) :
    ∃ Q, Part s t Q ∧ Q.card = P.card ∧
      (∀ B ∈ P, ∀ a ∈ B, ∀ b ∈ B, t a = z → s b = z →
        ∃ T ∈ Q, T.card = 4 ∧ a ∈ T ∧ b ∈ T) ∧
      (∀ T ∈ Q, Incident s t T z → T.card = 4) := by
  have mt := pairingAt G hz valid mx
  obtain ⟨Q,pq,sz,keep,sep⟩ := bipartite_optimal_partition_separation
    (twinsOfFull G mt) mt valid mx
  have pair : ∀ B ∈ P, ∀ a ∈ B, ∀ b ∈ B, t a = z → s b = z →
      ∃ T ∈ Q, T.card = 4 ∧ a ∈ T ∧ b ∈ T := by
    intro B hB a ha b hb ta sb
    have mk : ColumnPairs s t P z (s a) (t b) :=
      Or.inl ⟨a,b,rfl,ta,sb,rfl,B,hB,ha,hb⟩
    obtain ⟨T,hT,ia,ib⟩ := keep a b (ta.trans sb.symm) (Or.inl mk) ⟨B,hB,ha,hb⟩
    have ge := lower G (pq.2 T hT).1 (pq.2 T hT).2
    exact ⟨T,hT,le_antisymm (le_of_not_gt fun big =>
      sep T hT big _ _ mk ⟨a,ia,Or.inl rfl⟩ ⟨b,ib,Or.inr rfl⟩) ge,ia,ib⟩
  refine ⟨Q,pq,sz,pair,?_⟩
  rintro T hT ⟨a,ha,e⟩
  obtain ⟨B,hB,ba⟩ := occ_pos.mp (show 0 < occ P a by rw [valid.1]; decide)
  have bal := (valid.2 B hB).2
  rcases e with sa|ta
  · obtain ⟨b,hb,ab⟩ := bal.rev.next ba
    obtain ⟨C,hC,sc,_,ca⟩ := pair B hB b hb a ba (ab.symm.trans sa) sa
    exact (same_block pq hC hT ca ha) ▸ sc
  · obtain ⟨b,hb,ab⟩ := bal.next ba
    obtain ⟨C,hC,sc,ca,_⟩ := pair B hB a ba b hb ta (ab.symm.trans ta)
    exact (same_block pq hC hT ca ha) ▸ sc
