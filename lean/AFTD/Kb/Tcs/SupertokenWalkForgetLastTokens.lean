import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_walk_forget_last_tokens

Topic: graphs   Node: 799af175c66f

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

Forgetting d labels in a capacitated token walk produces a walk on the remaining labels whose length, plus the sum of the d omitted base distances, is at most the original length.
-/

open SimpleGraph Finset Fin.CommRing
namespace SupertokenProjection
variable {V : Type*} [DecidableEq V] {k d s : ℕ}
private abbrev C (V : Type*) [DecidableEq V] (k s : ℕ) :=
  {f : Fin k→V // ∀v,(univ.filter fun i => f i=v).card ≤ s}
private def restrict (x : C V (k+d) s) : C V k s :=
  ⟨fun i => x.val (Fin.castAdd d i),fun v => by
    have h := x.property v
    simp only [card_filter,Fin.sum_univ_add] at h
    simp only [card_filter]
    omega⟩
private noncomputable def cost (G : SimpleGraph V) (x y : C V (k+d) s) :=
  ∑ j : Fin d, G.dist (x.val (Fin.natAdd k j)) (y.val (Fin.natAdd k j))
private theorem project (G : SimpleGraph V) (hc : G.Connected) {x y : C V (k+d) s}
    (p : (supertoken_graph G (k+d) s).Walk x y) :
    ∃ q : (supertoken_graph G k s).Walk (restrict x) (restrict y), q.length+cost G x y ≤p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,by simp [cost]⟩
  | @cons z t w ad p ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨a,adj,same⟩ := ad
    induction a using Fin.addCases with
    | left i =>
      have sm (j : Fin d) : z.val (Fin.natAdd k j)=t.val (Fin.natAdd k j) := same _ (by
        intro eq
        have e := congrArg Fin.val eq
        simp only [Fin.val_natAdd,Fin.val_castAdd] at e
        omega)
      have e : cost G z w=cost G t w := sum_congr rfl (fun j _ => by rw [sm j])
      have step : (supertoken_graph G k s).Adj (restrict (d:=d) z) (restrict t) :=
        ⟨i,adj,fun j ji => same _ (fun h => ji (Fin.castAdd_inj.mp h))⟩
      refine ⟨.cons step q,?_⟩
      rw [e]; change q.length+1+cost G t w ≤ p.length+1; omega
    | right i =>
      have eq : (restrict (d:=d) z)=(restrict t) := Subtype.ext (funext fun j => same _ (by
        intro h
        have e := congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at e
        omega))
      have inc : cost G z w ≤ cost G t w+1 := by
        unfold cost
        rw [←insert_erase (mem_univ i) (s := (univ : Finset (Fin d)))]
        simp only [sum_insert,notMem_erase,not_false_eq_true]
        have e : ∑ j ∈ univ.erase i, G.dist (z.val (Fin.natAdd k j)) (w.val (Fin.natAdd k j)) =
            ∑ j ∈ univ.erase i, G.dist (t.val (Fin.natAdd k j)) (w.val (Fin.natAdd k j)) :=
          sum_congr rfl fun j hj => by rw [same _ (fun e => ne_of_mem_erase hj (Fin.ext (by have hh := congrArg Fin.val e; simp only [Fin.val_natAdd] at hh; omega)))]
        rw [e]
        have tri := hc.dist_triangle (u := z.val (Fin.natAdd k i)) (v := t.val (Fin.natAdd k i)) (w := w.val (Fin.natAdd k i))
        rw [dist_eq_one_iff_adj.mpr adj] at tri
        omega
      refine ⟨q.copy eq.symm rfl,?_⟩
      rw [Walk.length_copy]; change q.length+cost G z w ≤ p.length+1
      omega
end SupertokenProjection

theorem supertoken_walk_forget_last_tokens {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) {k d s : ℕ}
    (x y : {g : Fin k→V // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s})
    (X Y : {g : Fin (k+d)→V // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ s})
    (sx : ∀ i, X.val (Fin.castAdd d i)=x.val i) (sy : ∀ i, Y.val (Fin.castAdd d i)=y.val i)
    (p : (supertoken_graph G (k+d) s).Walk X Y) :
    ∃ q : (supertoken_graph G k s).Walk x y, q.length+
      (∑ j : Fin d, G.dist (X.val (Fin.natAdd k j)) (Y.val (Fin.natAdd k j))) ≤ p.length := by
  obtain ⟨q,hq⟩ := SupertokenProjection.project G hc p
  have ex : SupertokenProjection.restrict (d:=d) X=x := Subtype.ext (funext sx)
  have ey : SupertokenProjection.restrict (d:=d) Y=y := Subtype.ext (funext sy)
  exact ⟨q.copy ex ey,by simpa [SupertokenProjection.cost] using hq⟩
