import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_glue_triples

Topic: combinatorics   Node: 21efdc2d750a

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let V be a pool of labels in Fin n and A a finite collection of pools of labels, with p assigning a word on Fin n to each pool. Assume for every x,y,z in V, allowing repetitions, some S in A contains x,y,z. Suppose for all S,T in A we have UBound.Same (p S) (p T) (S ∩ T). Then there exists a word w on Fin n with UBound.Same w (p S) (S ∩ V) for every S in A.
-/

open UBound Finset

theorem ulam_glue_triples {n : ℕ} (V : Pool n) (A : Finset (Pool n))
    (p : Pool n → Word n)
    (cover : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∃ S ∈ A, x ∈ S ∧ y ∈ S ∧ z ∈ S)
    (agree : ∀ S ∈ A, ∀ T ∈ A, Same (p S) (p T) (S ∩ T)) :
    ∃ w : Word n, ∀ S ∈ A, Same w (p S) (S ∩ V) := by
  classical
  let R (x y : Fin n) : Prop :=
    ∃ S ∈ A, x ∈ S ∧ y ∈ S ∧ pos (p S) x < pos (p S) y
  have restrict (S : Pool n) (hs : S ∈ A) (x : Fin n) (xs : x ∈ S)
      (y : Fin n) (ys : y ∈ S) : R x y ↔ pos (p S) x < pos (p S) y := by
    refine ⟨?_,fun lt => ⟨S,hs,xs,ys,lt⟩⟩
    rintro ⟨T,ht,xt,yt,lt⟩
    exact (agree T ht S hs x (mem_inter.mpr ⟨xt,xs⟩) y (mem_inter.mpr ⟨yt,ys⟩)).mp lt
  have trans (x : Fin n) (xv : x ∈ V) (y : Fin n) (yv : y ∈ V)
      (z : Fin n) (zv : z ∈ V) (xy : R x y) (yz : R y z) : R x z := by
    obtain ⟨S,hs,xs,ys,zs⟩ := cover x xv y yv z zv
    exact (restrict S hs x xs z zs).mpr
      (((restrict S hs x xs y ys).mp xy).trans ((restrict S hs y ys z zs).mp yz))
  let earlier (x : Fin n) := V.filter fun y => R y x
  have strict (x : Fin n) (xv : x ∈ V) (y : Fin n) (yv : y ∈ V) (xy : R x y) :
      (earlier x).card < (earlier y).card := by
    have sub : earlier x ⊆ earlier y := by
      intro z hz
      obtain ⟨zv,zx⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zv,trans z zv x xv y yv zx xy⟩
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x,mem_filter.mpr ⟨xv,xy⟩,?_⟩)
    intro xx
    obtain ⟨S,_,_,_,lt⟩ := (mem_filter.mp xx).2
    exact lt_irrefl _ lt
  obtain ⟨w,hw⟩ := UChart.realizing (fun x => (earlier x).card)
  refine ⟨w,?_⟩
  intro S hs x hx y hy
  obtain ⟨xs,xv⟩ := mem_inter.mp hx
  obtain ⟨ys,yv⟩ := mem_inter.mp hy
  refine ⟨fun lt => ?_,fun lt => hw x y (strict x xv y yv ((restrict S hs x xs y ys).mpr lt))⟩
  rcases lt_trichotomy (pos (p S) x) (pos (p S) y) with h|h|h
  · exact h
  · exact (lt.ne (congrArg (pos w) (pos_inj (p S) h))).elim
  exact (lt.asymm (hw y x (strict y yv x xv ((restrict S hs y ys x xs).mpr h)))).elim
