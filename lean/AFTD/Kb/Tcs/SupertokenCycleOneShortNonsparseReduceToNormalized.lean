import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleReverseEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_one_short_nonsparse_reduce_to_normalized

Topic: graphs   Node: 034c3350562f

Provenance: helper lemma. step towards supertoken_cycle_one_short_nonsparse_direction_walk

By translation and reflection invariance of walks on the cycle graph, any nonsparse instance of the one-short displacement problem reduces to the normalized case where the exceptional token starts at 0 with positive direction.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
open BoundaryIntervalSymmetry

open Fin.CommRing in
/-- Translates and reflects any nonsparse one-short displacement instance so that the exceptional token e starts at 0 with positive direction, applies the normalized solver, and lifts the walk back. -/
theorem supertoken_cycle_one_short_nonsparse_reduce_to_normalized (m k : ℕ) (hm : 2 ≤ m) (vac : k+1=2*(2*m+1))
    (norm : ∀ (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
      (e : Fin k) (d : Fin k→Bool),
      d e = true → x.val e = 0 →
      (∀ i,
        let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
        y.val i=if d i then x.val i+t else x.val i-t) →
      (∀ b : Bool, ¬ ((∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
        ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j)) →
      ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m)
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (d : Fin k→Bool)
    (goal : ∀ i,
      let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
      y.val i=if d i then x.val i+t else x.val i-t)
    (nonsparse : ∀ b : Bool, ¬ ((∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
      ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j)) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m := by
  classical
  let a := x.val e
  have hn : 2≤2*m+1 := by omega
  let frame (w : TokenCycleBalanced.C (2*m+1) k 2) :=
    if d e then mirror 0 (mirror a w) else mirror a w
  let pull : supertoken_graph (cycleGraph (2*m+1)) k 2 →g supertoken_graph (cycleGraph (2*m+1)) k 2 :=
    if d e then (hom hn a).comp (hom hn 0) else hom hn a
  have back (w) : pull (frame w)=w := by
    cases he : d e <;> simp [frame,pull,he,hom,twice]
  have val (w) (i : Fin k) : (frame w).val i=if d e then w.val i-a else a-w.val i := by
    cases he : d e <;> simp [frame,he,mirror] <;> abel
  let d' (i : Fin k) := d i == d e
  have ori : d' e=true := by simp [d']
  have at0 : (frame x).val e=0 := by rw [val]; simp [a]
  have goal' (i : Fin k) :
      let t : Fin (2*m+1) := ((if i=e then m-1 else m:ℕ):Fin (2*m+1))
      (frame y).val i=if d' i then (frame x).val i+t else (frame x).val i-t := by
    dsimp only; rw [val,val,goal i]
    cases hi : d i <;> cases he : d e <;> simp [d',hi,he] <;> abel
  have inject (w) (i j : Fin k) (eq : (frame w).val i=(frame w).val j) : w.val i=w.val j := by
    rw [val,val] at eq; cases he : d e <;> simpa [he] using eq
  have collide (b : Bool) : ¬ ((∀ i j,d' i=b → d' j=b → (frame x).val i=(frame x).val j → i=j) ∧
      ∀ i j,d' i=b → d' j=b → (frame y).val i=(frame y).val j → i=j) := by
    rintro ⟨p,q⟩
    let t := if d e then b else !b
    apply nonsparse t
    have tr (i) (hi : d i=t) : d' i=b := by
      dsimp only [d']; rw [hi]; cases he : d e <;> cases b <;> simp [t,he]
    have same (w) (i j : Fin k) (eq : w.val i=w.val j) : (frame w).val i=(frame w).val j := by simp only [val,eq]
    exact ⟨fun i j di dj eq => p i j (tr i di) (tr j dj) (same x i j eq),
      fun i j di dj eq => q i j (tr i di) (tr j dj) (same y i j eq)⟩
  obtain ⟨p,len⟩ := norm (frame x) (frame y) e d' ori at0 goal' collide
  refine ⟨(p.map pull).copy (back x) (back y),?_⟩
  simpa only [Walk.length_copy,Walk.length_map] using len
