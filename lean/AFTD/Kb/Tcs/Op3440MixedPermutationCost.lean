import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440StitchRuns
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_permutation_cost

Topic: graphs   Node: bb4e2ffdc671

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of exterior paths with shared gates and free ends.

Suppose all simple paths of a simple graph have length at most p and all simple cycles have length at most c, with c at least two. Take a nonempty cyclic list of distinct anchors and a pairwise disjoint family of sets, one for each consecutive pair, avoiding all anchors. Each pair a,b has a simple path with interior in its set, charged its length. At most one designated pair may instead have disjoint simple paths starting at a and ending at b respectively, each otherwise in its set, charged their combined length plus c minus p as an integer. Then the total charge is at most c.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Reprice
open SimpleGraph SimpleGraph.Walk Finset

variable {V : Type*} {G : SimpleGraph V} {u v a b : V} {p c : ℕ} {n : ℕ}

def Whole (G : SimpleGraph V) (a b : V) (S : Set V) (m : ℤ) : Prop :=
  ∃ R : G.Walk a b, R.IsPath ∧ (R.length : ℤ) = m ∧
    ∀ z ∈ R.support, z = a ∨ z = b ∨ z ∈ S

def Mixed (G : SimpleGraph V) (p c : ℕ) (a b : V) (S : Set V) (cut : Prop) (m : ℤ) : Prop :=
  Whole G a b S m ∨ cut ∧
    ∃ (u v : V) (L : G.Walk a u) (R : G.Walk v b), L.IsPath ∧ R.IsPath ∧
      L.support.Disjoint R.support ∧
      (∀ z ∈ L.support, z = a ∨ z ∈ S) ∧ (∀ z ∈ R.support, z = b ∨ z ∈ S) ∧
      (L.length : ℤ) + R.length + c - p = m

lemma seal_cost {S : Set V} {m : ℤ} {cut : Prop} (hc : 2 ≤ c)
    (hP : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p)
    (hC : ∀ x : V, ∀ Q : G.Walk x x, Q.IsCycle → Q.length ≤ c)
    (P : G.Walk b a) (hp : P.IsPath) (hs : ∀ z ∈ P.support, z ∉ S)
    (hd : Mixed G p c a b S cut m) :
    (P.length : ℤ) + m ≤ c := by
  classical
  rcases hd with ⟨R,hR,rfl,hsub⟩|⟨_,u,v,L,R,hL,hR,hsep,h1,h2,rfl⟩
  · by_cases h : 1 < P.length ∨ 1 < R.length
    · have dis : P.support.tail.Disjoint R.support.tail := by
        intro z hz hw
        rcases hsub _ (List.mem_of_mem_tail hw) with e|e|e
        · exact Fans.no_tail hR (e ▸ hw)
        · exact Fans.no_tail hp (e ▸ hz)
        · exact hs _ (List.mem_of_mem_tail hz) e
      have hh := hC _ _ (hp.isCycle_append hR dis h)
      rw [length_append] at hh
      omega
    omega
  have hm := join hR hp (by
    intro z hz hw
    exact (h2 z hz).resolve_right (hs _ hw))
  have hh := hP _ _ _ (join hm hL (by
    intro z hz hw
    rcases (mem_support_append_iff _ _).mp hz with he|he
    · exact (hsep hw he).elim
    exact (h1 _ hw).resolve_right (hs _ he)))
  rw [length_append,length_append] at hh
  omega

lemma spin_first (d : Fin (n+1)) :
    Equiv.addRight (d+1) (Fin.last n) = d ∧ Equiv.addRight (d+1) (0 : Fin (n+1)) = d+1 := by
  change Fin.last n + (d+1) = d ∧ 0 + (d+1) = d+1
  have hl : (Fin.last n : Fin (n+1)) + 1 = 0 := (finRotate_apply _).symm.trans finRotate_last
  rw [add_comm d,← add_assoc,hl,zero_add,zero_add]
  exact ⟨rfl,rfl⟩

lemma spin_next (d : Fin (n+1)) (i : Fin n) :
    Equiv.addRight (d+1) i.castSucc + 1 = Equiv.addRight (d+1) i.succ := by
  have hs : i.castSucc + 1 = i.succ :=
    (finRotate_apply _).symm.trans (finRotate_of_lt i.isLt)
  change i.castSucc + (d+1) + 1 = i.succ + (d+1)
  rw [add_right_comm,hs]

end OP3440.Reprice

open Finset OP3440.Reprice in
theorem op3440_mixed_permutation_cost {V : Type*} {G : SimpleGraph V} {n p c : ℕ}
    (hc : 2 ≤ c)
    (hP : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p)
    (hC : ∀ x : V, ∀ Q : G.Walk x x, Q.IsCycle → Q.length ≤ c)
    (x : Fin (n+1) → V) (hx : Function.Injective x)
    (S : Fin (n+1) → Set V) (hs : ∀ i j, x i ∉ S j)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (cut : Fin (n+1) → Prop) (hcut : ∀ i j, cut i → cut j → i = j)
    (m : Fin (n+1) → ℤ)
    (hm : ∀ j, Mixed G p c (x j) (x (j+1)) (S j) (cut j) (m j)) :
    (∑ j, m j) ≤ c := by
  classical
  have he : ∃ d, ∀ j, j ≠ d → Whole G (x j) (x (j+1)) (S j) (m j) := by
    by_cases h : ∃ i, cut i
    · obtain ⟨d,hd'⟩ := h
      exact ⟨d,fun j hj => (hm j).resolve_right (fun b => hj (hcut j d b.1 hd'))⟩
    exact ⟨0,fun j _ => (hm j).resolve_right (fun b => h ⟨j,b.1⟩)⟩
  obtain ⟨d,h⟩ := he
  let f := Equiv.addRight (d+1)
  have hl : f (Fin.last n) = d := (spin_first d).1
  have h0 : f 0 = d+1 := (spin_first d).2
  have nd (i : Fin n) : f i.castSucc ≠ d := by
    rw [← hl]
    exact f.injective.ne (by intro e; have := congrArg Fin.val e; simp at this; omega)
  have real (i : Fin n) : Whole G (x (f i.castSucc)) (x (f i.succ)) (S (f i.castSucc))
      (m (f i.castSucc)) := by
    rw [← show f i.castSucc + 1 = f i.succ from spin_next d i]
    exact h _ (nd i)
  unfold Whole at real
  choose R hr hlen hsub using real
  obtain ⟨P,hp,hL,hS⟩ := op3440_stitch_runs (fun i => x (f i)) (hx.comp f.injective)
    (fun i => S (f i.castSucc)) (fun _ _ => hs _ _)
    (fun _ _ hij => hd _ _ (f.injective.ne (Fin.castSucc_injective _ |>.ne hij))) R hr hsub
  have rest : ∀ z ∈ P.support, z ∉ S d := by
    intro z hz he'
    rcases hS z hz with ⟨i,rfl⟩|⟨i,hi⟩
    · exact hs _ _ he'
    exact Set.disjoint_left.mp (hd _ _ (nd i)) hi he'
  have last : Mixed G p c (x (f (Fin.last n))) (x (f 0)) (S d) (cut d) (m d) := by
    rw [hl,h0]
    exact hm d
  have hmax := seal_cost hc hP hC P hp rest last
  rw [hL, Nat.cast_sum] at hmax
  simp_rw [hlen] at hmax
  rw [← Equiv.sum_comp f m,Fin.sum_univ_castSucc,hl]
  exact hmax
