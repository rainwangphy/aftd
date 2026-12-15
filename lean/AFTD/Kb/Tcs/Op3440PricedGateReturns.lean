import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PricedRuns
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# op3440_priced_gate_returns

Topic: graphs   Node: a843a00ce82d

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of exterior paths with shared gates and free ends.

In a finite simple graph let P be longest between its own ends and C a longest cycle. In order along P take n+1 distinct anchors including both ends and let r(j) be the length from anchor j to the next. Sets F(i) and B(j) avoid all anchors, every F(i) misses every B(j), and F(i) union B(j) is disjoint from F(a) union B(b) if both indices differ. The internal vertices of segment j belong to F(j). There are integer prices p with this property. Take the anchors of segment j in either order a,b. Suppose a cycle arc from a to z in B(j) stays inside B(j) except at a, the arc being a subwalk in either direction of some rotation of C with its last edge removed. Let A be any simple path from a to z meeting C only at its ends, and Q any simple path from z to b with interior in F(i). Then length(A)+length(Q)+p(i) ≤ r(j)+p(j). A and Q may overlap.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Reprice
open SimpleGraph SimpleGraph.Walk Finset OP3440.Rect
variable {V : Type*} {G : SimpleGraph V} {u a z b : V}

def GateReturn [DecidableEq V] (C : G.Walk u u) (F T : Set V) (a b : V) (m : ℕ) : Prop :=
  ∃ (z : V) (c : V) (hc : c ∈ C.support) (U A : G.Walk a z) (Q : G.Walk z b),
    z ∈ T ∧ (U.IsSubwalk (C.rotate c hc).dropLast ∨ U.reverse.IsSubwalk (C.rotate c hc).dropLast) ∧
    (∀ v ∈ U.support, v = a ∨ v ∈ T) ∧ A.IsPath ∧
    (∀ v ∈ A.support, v ∈ C.support → v = a ∨ v = z) ∧ Q.IsPath ∧
    (∀ v ∈ Q.support, v = z ∨ v = b ∨ v ∈ F) ∧ A.length + Q.length = m

lemma realize [DecidableEq V] {C : G.Walk u u} (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    {F T : Set V} {m : ℕ} (ha : a ∉ F ∪ T) (hb : b ∉ F ∪ T) (hne : a ≠ b)
    (hd : Disjoint F T) (hr : GateReturn C F T a b m) :
    ∃ W : G.Walk a b, W.IsPath ∧ m ≤ W.length ∧
      ∀ v ∈ W.support, v = a ∨ v = b ∨ v ∈ F ∪ T := by
  obtain ⟨z,c,hc,U,A,Q,hz,hu,hsub,hA,ha',hQ,hq,rfl⟩ := hr
  have hD : (C.rotate c hc).IsCycle := hC.rotate hc
  have hl : Long (C.rotate c hc).dropLast :=
    ⟨hD.isPath_dropLast,edge_max (adj_penultimate hD.not_nil)
      (length_dropLast_add_one hD.not_nil) hD.three_le_length
      (fun x D h => (hCmax _ _ h).trans_eq (length_rotate C c hc).symm)⟩
  have hup := (side_info hl.1 hu).1
  have h1 := segment_max hl hu (fun h => ha (.inr (h.symm ▸ hz))) A hA
    (fun v hv hw => ha' _ hv ((mem_support_rotate_iff _ _ _).mp ((mem_dl hD _).mp hw)))
  refine ⟨U.append Q,join hup hQ ?_,by rw [length_append]; omega,?_⟩
  · intro v hv hw
    rcases hq _ hw with h|h|h
    · exact h
    · rcases hsub _ hv with h'|h'
      · exact (hne (h'.symm.trans h)).elim
      · exact (hb (.inr (h ▸ h'))).elim
    · rcases hsub _ hv with h'|h'
      · exact (ha (.inl (h' ▸ h))).elim
      · exact (Set.disjoint_left.mp hd h h').elim
  intro v hv
  rcases (mem_support_append_iff _ _).mp hv with h|h
  · exact (hsub _ h).imp_right (fun k => .inr (.inr k))
  · rcases hq _ h with h'|h'|h'
    · exact .inr (.inr (.inr (h'.symm ▸ hz)))
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))

end OP3440.Reprice

open Finset OP3440.Reprice OP3440.Rect in
theorem op3440_priced_gate_returns {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {u v w : V}
    (P : G.Walk u v) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk u v, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (x : Fin (n+1) → V) (h0 : x 0 = u) (hn : x (Fin.last n) = v)
    (hx : ∀ j, x j ∈ P.support) (ho : StrictMono (fun j => pos P (x j)))
    (F B : Fin n → Set V) (hf : ∀ i j k, x k ∉ F i ∪ B j)
    (hd : ∀ i j a b, i ≠ a → j ≠ b → Disjoint (F i ∪ B j) (F a ∪ B b))
    (hfb : ∀ i j, Disjoint (F i) (B j))
    (hF : ∀ j : Fin n, ∀ z ∈ P.support,
      pos P (x j.castSucc) < pos P z → pos P z < pos P (x j.succ) → z ∈ F j)
    (r : Fin n → ℕ) (hr : ∀ j, pos P (x j.castSucc) + r j = pos P (x j.succ)) :
    ∃ p : Fin n → ℤ, ∀ i j : Fin n, ∀ m : ℕ,
      (GateReturn C (F i) (B j) (x j.castSucc) (x j.succ) m ∨
       GateReturn C (F i) (B j) (x j.succ) (x j.castSucc) m) →
      (m : ℤ) + p i ≤ (r j : ℤ) + p j := by
  subst u v
  have inj : Function.Injective x := fun i j he => ho.injective (congrArg (pos P) he)
  have home (j : Fin n) : ∃ R : G.Walk (x j.castSucc) (x j.succ), R.IsPath ∧ R.length = r j ∧
      ∀ z ∈ R.support, z = x j.castSucc ∨ z = x j.succ ∨ z ∈ F j ∪ B j := by
    have he := hr j
    obtain ⟨R,hR,hL,hS⟩ := slice hp (hx j.castSucc) (hx j.succ) (by omega)
    refine ⟨R,hR,by omega,?_⟩
    intro z hz
    obtain ⟨hz',ha,hb⟩ := hS _ hz
    rcases ha.eq_or_lt with h|h
    · exact .inl (idx hz' (hx _) h.symm)
    rcases hb.eq_or_lt with h'|h'
    · exact .inr (.inl (idx hz' (hx _) h'))
    exact .inr (.inr (.inl (hF _ _ hz' h h')))
  have len : P.length = ∑ j, r j := by
    have h1 := Fin.sum_univ_castSucc (fun j => pos P (x j))
    have h2 := Fin.sum_univ_succ (fun j => pos P (x j))
    have h3 := sum_congr (s₁ := univ) rfl (fun j _ => hr j)
    rw [sum_add_distrib] at h3
    rw [pos_last hp] at h1
    rw [pos_first P] at h2
    omega
  obtain ⟨p,hp'⟩ := op3440_priced_runs x inj F B hf hd r home
    (fun Q h => (hmax _ h).trans_eq len)
  refine ⟨p,?_⟩
  intro i j m H
  have ne := inj.ne (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne
  rcases H with h|h
  · obtain ⟨W,hW,hle,hsub⟩ := realize hc hCmax (hf _ _ _) (hf _ _ _) ne (hfb i j) h
    have h1 := hp' i j W hW hsub
    omega
  · obtain ⟨W,hW,hle,hsub⟩ := realize hc hCmax (hf _ _ _) (hf _ _ _) ne.symm (hfb i j) h
    have h1 := hp' i j W.reverse hW.reverse (by
      intro z hz
      rcases hsub z (by simpa using hz) with h'|h'|h'
      · exact .inr (.inl h')
      · exact .inl h'
      · exact .inr (.inr h'))
    rw [SimpleGraph.Walk.length_reverse] at h1
    omega
