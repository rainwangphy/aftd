import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.G

/-!
# supertoken_walk_exchange_after_meeting

Topic: graphs   Node: ebe7327510d3

Provenance: helper lemma. Structural steps for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

If two labelled tokens occupy the same vertex at an intermediate configuration, their destinations can be exchanged without changing the total length of the walk.
-/

open Finset SimpleGraph
namespace In1404Exchange
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) {k s : ℕ}
private abbrev C := {f : Fin k → V // ∀ v, (univ.filter fun i => f i=v).card ≤ s}

private theorem perm_count (f : Fin k → V) (π : Equiv.Perm (Fin k)) (v : V) :
    (univ.filter fun i => f (π i)=v).card = (univ.filter fun i => f i=v).card := by
  classical
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi
    simpa only [mem_filter,mem_univ,true_and] using hi
  · intro a _ b _ h
    exact π.injective h
  · intro b hb
    refine ⟨π.symm b, ?_, by simp⟩
    simpa only [mem_filter,mem_univ,true_and,Equiv.apply_symm_apply] using hb

private def perm (π : Equiv.Perm (Fin k)) (x : C (V:=V) (k:=k) (s:=s)) : C (V:=V) (k:=k) (s:=s) :=
  ⟨fun i => x.val (π i),fun v => (perm_count x.val π v).le.trans (x.property v)⟩

private def permHom (π : Equiv.Perm (Fin k)) : supertoken_graph G k s →g supertoken_graph G k s where
  toFun := perm π
  map_rel' := by
    rintro x y ⟨i, adj, rest⟩
    refine ⟨π.symm i, ?_, ?_⟩
    · simpa [perm] using adj
    · intro j hj
      have ne : π j ≠ i := fun h => hj (π.injective (by simpa using h))
      exact rest (π j) ne

end In1404Exchange
open In1404Exchange

theorem supertoken_walk_exchange_after_meeting {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k s : ℕ}
    (x a y z : {f : Fin k→V // ∀ v,(Finset.univ.filter fun i => f i=v).card ≤ s})
    (i j : Fin k) (meet : a.val i=a.val j) (target : ∀ l,z.val l=y.val (Equiv.swap i j l))
    (p : (supertoken_graph G k s).Walk x a) (q : (supertoken_graph G k s).Walk a y) :
    ∃ r : (supertoken_graph G k s).Walk x z,r.length=p.length+q.length := by
  classical
  let π := Equiv.swap i j
  have same : (permHom G π) a=a := by
    change perm π a=a
    apply Subtype.ext
    funext l
    by_cases h : l=i
    · subst l; simp [perm,π,meet]
    · by_cases h' : l=j
      · subst l; simp [perm,π,meet,h]
      · simp [perm,π,Equiv.swap_apply_of_ne_of_ne h h']
  have final : (permHom G π) y=z := by
    change perm π y=z
    exact Subtype.ext (funext fun l => (target l).symm)
  refine ⟨p.append ((q.map (permHom G π)).copy same final), ?_⟩
  rw [Walk.length_append, Walk.length_copy, Walk.length_map]
