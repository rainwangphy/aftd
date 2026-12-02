import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_graph_simultaneous_cyclic_unit_shift

Topic: graphs   Node: e612a3ed8216

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

Suppose every vertex lies in a single orbit of a map which moves vertices to neighbors. Any finite set of labelled tokens can take that single step one after another whenever the starting and resulting placements satisfy capacity and there is one spare slot.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenCycleUnitShift
variable {V : Type*} [DecidableEq V] {k s : ℕ}
private abbrev load (x : Fin k → V) (v : V) := (univ.filter fun i => x i=v).card
private abbrev C (V : Type*) [DecidableEq V] (k s : ℕ) := {x : Fin k→ V // ∀ v, load x v ≤ s}
private theorem upd (x : Fin k → V) (i : Fin k) (w v : V) :
    load (Function.update x i w) v + (if x i = v then 1 else 0) =
    load x v + (if w = v then 1 else 0) := by
  classical
  simp only [load,card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) = (if x j = v then 1 else 0) := by
    intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

private def move (x : C V k s) (i : Fin k) (w : V) (hw : load x.val w < s) : C V k s :=
  ⟨Function.update x.val i w, by
    classical
    intro v
    have hh := upd x.val i w v
    have hv := x.property v
    split_ifs at hh with a b b <;> subst_vars <;> omega⟩

private theorem noEntry (y : C V k s) {S : Finset (Fin k)} (sc : S.card=s) {w : V}
    (keep : ∀ l ∈ S, y.val l=w) (i : Fin k) (hi : i ∉ S) : y.val i ≠ w := by
  classical
  intro eq
  have sub : insert i S ⊆ univ.filter (fun j => y.val j=w) := by
    intro l hl
    apply mem_filter.mpr
    exact ⟨mem_univ _, (mem_insert.mp hl).elim (fun h => h ▸ eq) (keep l)⟩
  have hle := (card_le_card sub).trans (y.property w)
  simp [hi,sc] at hle


private theorem shift (G : SimpleGraph V) (f : V→V) (adj : ∀ v, G.Adj v (f v))
    (cyclic : ∀ P : V→Prop, (∀ v, P v → P (f v)) → (∃ v, P v) → ∀ v, P v)
    (y : C V k s) (b : ℕ) (x : C V k s) (A : Finset (Fin k)) (card : A.card=b)
    (goal : ∀ i, y.val i=if i∈A then f (x.val i) else x.val i) (hole : ∃ v, load x.val v < s) :
    ∃ p : (supertoken_graph G k s).Walk x y, p.length=b := by
  classical
  induction b generalizing x A with
  | zero =>
    have e := card_eq_zero.mp card
    have eq : x=y := Subtype.ext (funext fun i => by simpa [e] using (goal i).symm)
    subst y; exact ⟨.nil,rfl⟩
  | succ b ih =>
    have can : ∃ i ∈ A, load x.val (f (x.val i)) < s := by
      by_contra! dead
      let U (v : V) := ∃ i ∈ A, x.val i=v
      have prop (v : V) (uv : U v) : U (f v) := by
        obtain ⟨i,ia,iv⟩ := uv
        have full := le_antisymm (x.property _) (dead i ia)
        rw [iv] at full
        by_contra e
        have fixed (j : Fin k) (eq : x.val j=f v) : y.val j=f v := by
          have ja : j ∉ A := fun h => e ⟨j,h,eq⟩
          simpa [goal j,ja] using eq
        have trg : y.val i=f v := by simpa [goal i,ia,iv]
        exact noEntry y (S := univ.filter fun j => x.val j=f v) full
          (fun j hj => fixed j (mem_filter.mp hj).2) i
          (fun h => (adj v).ne (iv.symm.trans (mem_filter.mp h).2)) trg
      obtain ⟨j,ja⟩ := card_pos.mp (by omega : 0 < A.card)
      have all := cyclic U prop ⟨x.val j,j,ja,rfl⟩
      obtain ⟨h,free⟩ := hole
      -- If every vertex is occupied by a task, its successor also lies on the same orbit.
      let Q (v : V) := ∃ u, f u=v ∧ U u
      have q := cyclic Q (fun v _ => ⟨v,rfl,all v⟩) ⟨f h,h,rfl,all h⟩ h
      obtain ⟨u,hu,i,ia,iv⟩ := q
      have hh := dead i ia
      rw [iv,hu] at hh
      omega
    obtain ⟨i,ia,free⟩ := can
    let z := move x i (f (x.val i)) free
    have ad : (supertoken_graph G k s).Adj x z := ⟨i,by simpa [z,move] using adj (x.val i),
        fun j ji => by simp [z,move,Function.update_of_ne ji]⟩
    have gc (j : Fin k) : y.val j = if j∈A.erase i then f (z.val j) else z.val j := by
      by_cases e : j=i
      · subst j; simp [goal i,ia,z,move]
      · simp [goal j,e,z,move,Function.update_of_ne e]
    have sp : ∃ v, load z.val v < s := by
      refine ⟨x.val i,?_⟩
      have step := upd x.val i (f (x.val i)) (x.val i)
      rw [if_pos rfl,if_neg (adj _).ne.symm] at step
      have cap := x.property (x.val i)
      change load (Function.update x.val i _) _ < s
      omega
    obtain ⟨p,hp⟩ := ih z (A.erase i) (by rw [card_erase_of_mem ia,card]; omega) gc sp
    exact ⟨.cons ad p,by simp [hp]⟩

end TokenCycleUnitShift

theorem supertoken_graph_simultaneous_cyclic_unit_shift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (f : V → V) (adj : ∀ v, G.Adj v (f v))
    (cyclic : ∀ P : V→Prop, (∀ v, P v → P (f v)) → (∃ v, P v) → ∀ v, P v)
    {k s : ℕ} (x y : {g : Fin k→V // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s})
    (A : Finset (Fin k)) (goal : ∀ i, y.val i=if i∈A then f (x.val i) else x.val i)
    (hole : ∃ v, (Finset.univ.filter fun i => x.val i=v).card < s) :
    ∃ p : (supertoken_graph G k s).Walk x y, p.length=A.card := by
  exact TokenCycleUnitShift.shift G f adj cyclic y _ x A rfl goal hole
