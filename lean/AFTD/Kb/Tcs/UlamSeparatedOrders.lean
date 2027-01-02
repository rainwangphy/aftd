import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_separated_orders

Topic: combinatorics   Node: 3fb8df75e5fb

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of labels in Fin n and x,y be members of Q. Let w,a be words on Fin n, with at least three z in Q satisfying UBound.pos w x < UBound.pos w z and UBound.pos w z < UBound.pos w y. Assume UBound.dist a w (Q.erase x) ≤ 1 and UBound.dist a w (Q.erase y) ≤ 1. Then UBound.Same a w ((Q.erase x).erase y) or UBound.dist a w Q ≤ 1.
-/

open UBound Finset

namespace UGapGeo
variable {n : ℕ} {Q D : Pool n} {a w : Word n} {x : Fin n}

-- If restoring x spoils the agreement, x reverses a comparison.
private lemma broken (small : D.card ≤ 1) (co : Same a w (Q.erase x \ D))
    (far : ¬ UBound.dist a w Q ≤ 1) :
    ∃ z ∈ Q.erase x \ D, ¬ (pos a x < pos a z ↔ pos w x < pos w z) := by
  by_contra no
  have good (z : Fin n) (hz : z ∈ Q.erase x \ D) :
      pos a x < pos a z ↔ pos w x < pos w z := by
    by_contra bad
    exact no ⟨z,hz,bad⟩
  apply far
  refine (UBound.dist_le (U:=D) ?_).trans small
  have mem (i : Fin n) (hi : i ∈ Q \ D) (ix : i ≠ x) : i ∈ Q.erase x \ D :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨ix,(mem_sdiff.mp hi).1⟩,(mem_sdiff.mp hi).2⟩
  intro i hi j hj
  by_cases ix : i = x
  · subst i
    by_cases jx : j = x
    · subst j; simp
    exact good j (mem j hj jx)
  by_cases jx : j = x
  · subst j
    have gt := good i (mem i hi ix)
    have ne₁ : pos a i ≠ pos a x := fun h => ix (pos_inj a h)
    have ne₂ : pos w i ≠ pos w x := fun h => ix (pos_inj w h)
    omega
  exact co i (mem i hi ix) j (mem j hj jx)

private lemma other {y : Fin n} (small : D.card ≤ 1)
    (co : Same a w (Q.erase x \ D))
    (bad : ¬ Same a w ((Q.erase x).erase y)) : y ∉ D := by
  intro yd
  apply bad
  apply co.mono
  intro i hi
  obtain ⟨ne,h⟩ := mem_erase.mp hi
  exact mem_sdiff.mpr ⟨h,fun id => ne (card_le_one.mp small i id y yd)⟩

end UGapGeo

theorem ulam_separated_orders {n : ℕ} (Q : Pool n) (x y : Fin n)
    (xq : x ∈ Q) (yq : y ∈ Q) (w a : Word n)
    (sep : 3 ≤ (Q.filter (fun z => pos w x < pos w z ∧ pos w z < pos w y)).card)
    (one : UBound.dist a w (Q.erase x) ≤ 1)
    (two : UBound.dist a w (Q.erase y) ≤ 1) :
    Same a w ((Q.erase x).erase y) ∨ UBound.dist a w Q ≤ 1 := by
  by_cases far : UBound.dist a w Q ≤ 1
  · exact Or.inr far
  left
  by_contra bad
  obtain ⟨D,_,dc,cd⟩ := deletion a w (Q.erase x)
  obtain ⟨E,_,ec,ce⟩ := deletion a w (Q.erase y)
  have ds := dc.le.trans one
  have es := ec.le.trans two
  have yd := UGapGeo.other ds cd bad
  have xe := UGapGeo.other es ce (y:=x) (by rwa [erase_right_comm])
  have few := card_union_le D E
  obtain ⟨m,mid,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (D ∪ E).card < (Q.filter (fun z => pos w x < pos w z ∧ pos w z < pos w y)).card
      by omega)
  obtain ⟨mq,xm,my⟩ := mem_filter.mp mid
  have xy : x ≠ y := fun h => (xm.trans my).ne (congrArg (pos w) h)
  have mx : m ≠ x := fun h => xm.ne (congrArg (pos w) h.symm)
  have my' : m ≠ y := fun h => my.ne (congrArg (pos w) h)
  have md : m ∈ Q.erase x \ D :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨mx,mq⟩,fun h => free (mem_union_left _ h)⟩
  have me : m ∈ Q.erase y \ E :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨my',mq⟩,fun h => free (mem_union_right _ h)⟩
  have xx : x ∈ Q.erase y \ E := mem_sdiff.mpr ⟨mem_erase.mpr ⟨xy,xq⟩,xe⟩
  have yy : y ∈ Q.erase x \ D := mem_sdiff.mpr ⟨mem_erase.mpr ⟨xy.symm,yq⟩,yd⟩
  have axm := (ce x xx m me).mpr xm
  have amy := (cd m md y yy).mpr my
  obtain ⟨z,zd,zbad⟩ := UGapGeo.broken ds cd far
  obtain ⟨u,ue,ubad⟩ := UGapGeo.broken es ce far
  have zm := cd z zd m md
  have mu := ce m me u ue
  have za : pos a z < pos a m := by
    by_contra! ge
    exact zbad (iff_of_true (axm.trans_le ge) (xm.trans_le (not_lt.mp (fun h => ge.not_gt (zm.mpr h)))))
  have ua : pos a m < pos a u := by
    by_contra! ge
    have wu : pos w u ≤ pos w m := not_lt.mp (fun h => ge.not_gt (mu.mpr h))
    exact ubad (iff_of_false (ge.trans amy.le).not_gt (wu.trans my.le).not_gt)
  have zw := zm.mp za
  have uw := mu.mp ua
  have ze : z ∈ E := by
    by_contra no
    have zy : z ≠ y := fun h => (zw.trans my).ne (congrArg (pos w) h)
    exact zbad (ce x xx z (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨zy,(mem_erase.mp (mem_sdiff.mp zd).1).2⟩,no⟩))
  have ud : u ∈ D := by
    by_contra no
    have ux : u ≠ x := fun h => (xm.trans uw).ne (congrArg (pos w) h.symm)
    exact ubad (cd y yy u (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨ux,(mem_erase.mp (mem_sdiff.mp ue).1).2⟩,no⟩))
  have first (i : Fin n) (hi : i ∈ (Q.erase x).erase y) (ne : i ≠ u) :
      i ∈ Q.erase x \ D := mem_sdiff.mpr
    ⟨(mem_erase.mp hi).2,fun h => ne (card_le_one.mp ds i h u ud)⟩
  have second (i : Fin n) (hi : i ∈ (Q.erase x).erase y) (ne : i ≠ z) :
      i ∈ Q.erase y \ E := mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).2⟩,
      fun h => ne (card_le_one.mp es i h z ze)⟩
  apply bad
  intro i hi j hj
  have azu := za.trans ua
  have wzu := zw.trans uw
  have uz : u ≠ z := fun h => azu.ne (congrArg (pos a) h.symm)
  by_cases iu : i = u
  · subst i
    by_cases jz : j = z
    · subst j; exact iff_of_false azu.asymm wzu.asymm
    exact ce u (second u hi uz) j (second j hj jz)
  by_cases ju : j = u
  · subst j
    by_cases iz : i = z
    · subst i; exact iff_of_true azu wzu
    exact ce i (second i hi iz) u (second u hj uz)
  exact cd i (first i hi iu) j (first j hj ju)
