import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440VariableFanCircumference
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_exterior_return_cuts

Topic: graphs   Node: c56e3f7ba2d0

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7.

Let G be a finite simple k-connected graph with k≥3, C a longest cycle and Q a simple path disjoint from C from a to b. Let r be a nonnegative integer function on vertices with r(a)≤1 and all r(u) on Q at most three. Either all are at most two or r(b)≤1. For every vertex u of Q some set of at most r(u) vertices meets, at a point other than u, every simple path outside C from u to a different vertex of Q. Then the length of C strictly exceeds (k−1)(length(Q)+2) in edges.
-/

namespace OP3440.Fans.Strong.Paired.Sweep
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {k n m i : ℕ} {D : Finset V}

def Shield (P : G.Walk a b) (R : G.Walk c d) (u : V) (D : Finset V) : Prop :=
  ∀ v ∈ P.support, v ≠ u → ∀ q : G.Walk u v, q.IsPath → (∀ x ∈ q.support, x ∉ R.support) →
    ∃ x ∈ q.support, x ≠ u ∧ x ∈ D

lemma escape [Fintype V] (hG : simple_graph_is_k_connected G k)
    (hr : R.IsPath) (hb : k ≤ R.length+1)
    (hs : ∀ v ∈ P.support, v ∉ R.support) (hu : u ∈ P.support)
    (hd : Shield P R u D) {E : Finset V} (he : E.card + D.card < k) :
    ∃ a, G.Adj u a ∧ ∃ b ∈ R.support, ∃ p : G.Walk a b,
      ∀ v ∈ p.support, v ∉ P.support ∧ v ∉ E := by
  let W := (E ∪ D).erase u
  have hw : W.card < k := lt_of_le_of_lt ((card_erase_le ..).trans (card_union_le E D)) he
  have hy : ∃ y ∈ R.support, y ∉ W := by
    by_contra! hh
    have hle := card_le_card (show R.support.toFinset ⊆ W from
      fun _ hv => hh _ (List.mem_toFinset.mp hv))
    rw [List.toFinset_card_of_nodup hr.support_nodup,length_support] at hle
    omega
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨p,hp⟩ := within_cut hG hw u (notMem_erase _ _) y hy'
  obtain ⟨b,hb,l,r,eq,hl⟩ := prefix_hit (p := p.bypass) {v | v ∈ R.support}
    ⟨_,p.bypass.end_mem_support,hy⟩
  have hh := p.bypass_isPath
  rw [eq] at hh
  have hsub : ∀ v ∈ l.support, v ∉ W := fun _ hv => hp _ (p.support_bypass_subset_support
    (by rw [eq]; exact support_subset_support_append_left l r hv))
  have hn : u ≠ b := fun h => hs _ hu (h.symm ▸ hb)
  obtain ⟨a,e,q,rfl⟩ := exists_eq_cons_of_ne hn l
  refine ⟨a,e,b,hb,q,?_⟩
  intro v hv
  have hne : v ≠ u := fun he => ((cons_isPath_iff _ _).mp hh.of_append_left).2 (he ▸ hv)
  have hv' : v ∈ (cons e q).support := List.mem_cons_of_mem _ hv
  refine ⟨?_,fun he => hsub _ hv' (mem_erase.mpr ⟨hne,mem_union_left _ he⟩)⟩
  intro hvp
  obtain ⟨s,t,eq'⟩ := mem_support_iff_exists_append.mp hv'
  have hs' : s.support ⊆ (cons e q).support := by rw [eq']; exact support_subset_support_append_left ..
  have hh' := hh.of_append_left
  rw [eq'] at hh'
  have ho : ∀ w ∈ s.support, w ∉ R.support := by
    intro w hw hw'
    have hne' : w ≠ v := fun h => hs v hvp (h ▸ hw')
    exact hh'.ne_of_mem_support_of_append hne' hw ((hl _ (hs' hw) hw').symm ▸ t.end_mem_support) rfl
  obtain ⟨w,hw,hw',hwD⟩ := hd v hvp hne s hh'.of_append_left ho
  exact hsub _ (hs' hw) (mem_erase.mpr ⟨hw',mem_union_right _ hwD⟩)

lemma shield_arms [Fintype V] (hG : simple_graph_is_k_connected G k)
    (hr : R.IsPath) (hb : k ≤ R.length+1)
    (hs : ∀ v ∈ P.support, v ∉ R.support) (hu : u ∈ P.support)
    (hd : Shield P R u D) (hc : m + D.card ≤ k) :
    Nonempty (Family P R u m) := by
  classical
  let A := {z | G.Adj u z}
  let B := {z | z ∈ R.support}
  let T := {z | z ∉ P.support}
  have h : ∀ E : Finset V, E.card < m → ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      ∀ v ∈ p.support, v ∈ T ∧ v ∉ E :=
    fun E he => escape hG hr hb hs hu hd (E := E) (by omega)
  obtain ⟨f,g,p,hp,hd⟩ := disjoint_paths_avoiding_small_cuts G m A B T h
  have he : ∀ i, ∃ e : Arm P R u, e.q.support ⊆ (p i).support := by
    intro i
    obtain ⟨ha,hb,hp,ht⟩ := hp i
    obtain ⟨v,hv,q,r,he,hq⟩ := prefix_hit (p := p i) B ⟨_,(p i).end_mem_support,hb⟩
    have hsub : q.support ⊆ (p i).support := by rw [he]; exact support_subset_support_append_left ..
    rw [he] at hp
    exact ⟨⟨_,_,hv,ha,q,hp.of_append_left,fun _ hv => ht _ (hsub hv),hq⟩,hsub⟩
  choose leg sub using he
  exact ⟨⟨leg,fun i j hn _ hv hw => hd i j hn (sub i hv) (sub j hw)⟩⟩

end OP3440.Fans.Strong.Paired.Sweep

open OP3440.Fans.Strong.Paired.Sweep in
theorem op3440_exterior_return_cuts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w a b : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (Q : G.Walk a b) (hQ : Q.IsPath) (hs : ∀ u ∈ Q.support, u ∉ C.support)
    (r : V → ℕ) (ha : r a ≤ 1) (hu : ∀ u ∈ Q.support, r u ≤ 3)
    (heither : (∀ u ∈ Q.support, r u ≤ 2) ∨ r b ≤ 1)
    (hc : ∀ u ∈ Q.support, ∃ D : Finset V, D.card ≤ r u ∧
      ∀ v ∈ Q.support, v ≠ u → ∀ p : G.Walk u v, p.IsPath → (∀ x ∈ p.support, x ∉ C.support) →
        ∃ x ∈ p.support, x ≠ u ∧ x ∈ D) :
    (k-1)*(Q.length+2) < C.length := by
  apply op3440_variable_fan_circumference G k hk hG C hC hCmax Q hQ hs (fun u => k-r u) (by omega)
  · intro u h
    have := hu u h
    omega
  · exact heither.imp (fun hl u h => by have := hl u h; omega) (fun hr => by omega)
  intro u hv
  obtain ⟨D,hd,hd'⟩ := hc u hv
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hb := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hCmax
  have hw : Shield Q C.dropLast u D := by simpa only [Shield,OP3440.mem_dl hC] using hd'
  apply shield_arms hG hC.isPath_dropLast (by omega) (by simpa only [OP3440.mem_dl hC] using hs) hv hw
  have := hu u hv
  omega
