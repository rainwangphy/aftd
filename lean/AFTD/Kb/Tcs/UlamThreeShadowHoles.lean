import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamThreeProjectionCap
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreePivots

/-!
# ulam_three_shadow_holes

Topic: combinatorics   Node: 4e023d90d3b8

Provenance: original. Related work: IN-3880, OP-4544. Numerical projection route in ulam_three_shadow_pair. Related work arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See the campaign notes prefix.md and cyclic.md.

Let F be any family of permutations of n labels. Assume that for every split of the labels into S and its complement, every family P of permutations formed by interleaving the two restricted orders of some member of F (possibly a different member for each permutation) has size at most half of n factorial. Fix three distinct labels a,b,c. If at least one member of F has c before b, then F omits at least 2^(n−3) of the permutations with a before b before c.
-/

namespace UCutRank
open UBound Finset
variable {n : ℕ} {a b c : Fin n} {F : Fam n} {S W : Pool n} {z : Word n}

def Cap (F : Fam n) :=
  ∀ (S : Pool n) (P : Fam n),
    (∀ w ∈ P, ∃ f ∈ F, Same w f S ∧ Same w f (univ \ S)) →
      2 * P.card ≤ n.factorial

lemma missed (cap : Cap F) (bc : b ≠ c)
    (out : ∃ f ∈ F, pos f c < pos f b) (S : Pool n) :
    ∃ z : Word n, pos z b < pos z c ∧
      ¬∃ f ∈ F, Same z f S ∧ Same z f (univ \ S) := by
  classical
  obtain ⟨f,hf,lt⟩ := out
  let B := (univ : Fam n).filter fun w => pos w b < pos w c
  have fb : f ∉ B := fun h => lt.asymm (mem_filter.mp h).2
  have total : n.factorial ≤ B.card + B.card := by
    have sub : (univ : Fam n) ⊆ B ∪ B.image (@UWinding.reverse n) := by
      intro w _
      by_cases h : pos w b < pos w c
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      refine mem_union_right _ (mem_image.mpr ⟨UWinding.reverse w,mem_filter.mpr
        ⟨mem_univ _,?_⟩,UWinding.rev_rev _⟩)
      change (w.symm b).rev < (w.symm c).rev
      rw [Fin.rev_lt_rev]
      exact (not_lt.mp h).lt_of_ne (mt (fun e => pos_inj w e.symm) bc)
    have le := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simpa [Word,Fintype.card_perm] using le
  by_contra! h
  have lim := cap S (insert f B) (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨_,hf,Same.refl _ _,Same.refl _ _⟩
    exact h _ (mem_filter.mp hw).2)
  rw [card_insert_of_notMem fb] at lim
  omega

def Lead (w : Word n) (T : Pool n) := ∀ i ∈ T, ∀ j ∉ T, pos w i < pos w j

def Closed (z : Word n) (S W : Pool n) :=
  ∀ i ∈ W, ∀ j ∉ W, (i ∈ S ↔ j ∈ S) → pos z i < pos z j

def Err (S W : Pool n) := (S \ W) ∪ (W \ S)

lemma admissible {w : Word n} (t : Same w z S) (u : Same w z (univ \ S))
    (p : Lead w W) : Closed z S W := by
  intro i hi j hj e
  by_cases is : i ∈ S
  · exact (t i is j (e.mp is)).mp (p _ hi _ hj)
  exact (u i (by simp [is]) j (by simp [← e,is])).mp (p _ hi _ hj)


lemma expose (ha : a ∈ S) (hb : b ∉ S) (wa : a ∈ W) (wb : b ∉ W) (cl : Closed z S W) :
    ∃ w : Word n, Same w z S ∧ Same w z (univ \ S) ∧ Lead w W ∧
      ∀ V : Pool n, a ∈ V → b ∉ V → Lead w V → W ≠ V →
        (Err S W).card < (Err S V).card := by
  classical
  let lev (i : Fin n) : ℕ := if i ∈ W then (if i ∈ S then 1 else 0)
    else (if i ∈ S then 3 else 2)
  let key (i : Fin n) := lev i * n + pos z i
  obtain ⟨w,order⟩ := UChart.realizing key
  have up (i j) (h : lev i < lev j) : pos w i < pos w j := by
    apply order
    have bound : pos z i < n := (z.symm i).isLt
    have m := Nat.mul_le_mul_right n (show lev i + 1 ≤ lev j from h)
    rw [Nat.add_mul,one_mul] at m
    unfold key
    omega
  have along (i j) (pair : i ∈ S ↔ j ∈ S) (lt : pos z i < pos z j) :
      pos w i < pos w j := by
    have d : j ∈ W → i ∈ W := fun hj => by
      by_contra hi
      exact lt.asymm (cl j hj i hi pair.symm)
    by_cases im : i ∈ W
    · by_cases jm : j ∈ W
      · have e : lev i = lev j := by simp [lev,im,jm,pair]
        exact order _ _ (by unfold key; rw [e]; omega)
      apply up
      simp only [lev,if_pos im,if_neg jm,pair]
      split <;> decide
    have jm := mt d im
    have e : lev i = lev j := by simp [lev,im,jm,pair]
    exact order _ _ (by unfold key; rw [e]; omega)
  have agree (i j) (pair : i ∈ S ↔ j ∈ S) : pos w i < pos w j ↔ pos z i < pos z j := by
    refine ⟨fun h => ?_,along i j pair⟩
    by_contra! g
    rcases g.eq_or_lt with e | e
    · exact h.ne (congrArg (pos w) (pos_inj z e).symm)
    exact h.asymm (along j i pair.symm e)

  refine ⟨w,fun i hi j hj => agree _ _ (by simp [hi,hj]),
    fun i hi j hj => agree _ _ (by simp [(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2]),?_,?_⟩
  · intro i hi j hj
    apply up
    simp only [lev,if_pos hi,if_neg hj]
    split_ifs <;> decide
  intro V va vb p ne
  have sub : Err S W ⊆ Err S V := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨is,iw⟩ := mem_sdiff.mp h
      refine mem_union_left _ (mem_sdiff.mpr ⟨is,fun iv => ?_⟩)
      exact (p i iv b vb).asymm (up b i (by simp [lev,wb,hb,iw,is]))
    obtain ⟨iw,is⟩ := mem_sdiff.mp h
    refine mem_union_right _ (mem_sdiff.mpr ⟨?_,is⟩)
    by_contra iv
    exact (p a va i iv).asymm (up i a (by simp [lev,wa,ha,iw,is]))
  apply card_lt_card
  refine ⟨sub,fun t => ne ?_⟩
  ext i
  have e := Finset.ext_iff.mp (Subset.antisymm sub t) i
  simp only [Err,mem_union,mem_sdiff] at e
  tauto


def holes (F : Fam n) (a b c : Fin n) : Fam n :=
  (univ.filter fun w => pos w a < pos w b ∧ pos w b < pos w c) \ F

lemma count (cap : Cap F) (bc : b ≠ c) (out : ∃ f ∈ F, pos f c < pos f b)
    (D : Finset (Pool n)) (good : ∀ S ∈ D, a ∈ S ∧ b ∉ S ∧ c ∉ S) :
    D.card ≤ (holes F a b c).card := by
  classical
  let H := holes F a b c
  let A (f : ↥D → Fin 2) (p : ↥H) : Fin 2 :=
    ∑ V : ↥D, if Lead p.val V.val then f V else 0
  have inject : Function.Injective A := by
    intro f g same
    by_contra ne
    obtain ⟨s,diff⟩ := Function.ne_iff.mp ne
    obtain ⟨sa,sb,sc⟩ := good s s.property
    obtain ⟨z,zbc,absent⟩ := missed cap bc out s
    let T := (univ : Finset ↥D).filter fun v : ↥D => Closed z s v ∧ f v ≠ g v
    have ts : s ∈ T := mem_filter.mpr ⟨mem_univ _,fun i hi j hj h => (hj (h.mp hi)).elim,diff⟩
    obtain ⟨w,wt,mx⟩ := exists_max_image T (fun v : ↥D => (Err s.val v.val).card) ⟨s,ts⟩
    obtain ⟨cl,d⟩ := (mem_filter.mp wt).2
    obtain ⟨wa,wb,_⟩ := good w w.property
    obtain ⟨p,sp,tp,pw,key⟩ := expose sa sb wa wb cl
    have ph : p ∈ H := by
      have pbc := (tp b (by simp [sb]) c (by simp [sc])).mpr zbc
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,pw a wa b wb,pbc⟩,
        fun h => absent ⟨p,h,sp.symm,tp.symm⟩⟩
    have eq (v : ↥D) (hv : v ≠ w) (pv : Lead p v) : f v = g v := by
      by_contra h
      obtain ⟨va,vb,_⟩ := good v v.property
      have vt : v ∈ T := mem_filter.mpr ⟨mem_univ _,admissible sp tp pv,h⟩
      exact (mx v vt).not_gt (key v va vb pv (fun e => hv (Subtype.ext e.symm)))
    let B (v : ↥D) : Fin 2 := if Lead p v then f v - g v else 0
    have raw : ∑ v, B v = 0 := by
      have val := congrFun same ⟨p,ph⟩
      unfold A at val
      rw [← sub_eq_zero,← Finset.sum_sub_distrib] at val
      simpa only [B,ite_sub_ite,sub_self] using val
    rw [sum_eq_single w] at raw
    · exact d (sub_eq_zero.mp (by simpa [B,pw] using raw))
    · intro v _ hv
      unfold B
      split
      · exact sub_eq_zero.mpr (eq _ hv ‹_›)
      rfl
    simp
  have bound := Fintype.card_le_of_injective A inject
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end UCutRank

theorem ulam_three_shadow_holes {n : ℕ} (F : UBound.Fam n)
    (cap : ∀ (S : UBound.Pool n) (P : UBound.Fam n),
      (∀ w ∈ P, ∃ f ∈ F, UBound.Same w f S ∧ UBound.Same w f (Finset.univ \ S)) →
        2 * P.card ≤ n.factorial)
    (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (out : ∃ f ∈ F, UBound.pos f c < UBound.pos f b) :
    2 ^ (n-3) ≤ ((Finset.univ.filter fun w : UBound.Word n =>
      UBound.pos w a < UBound.pos w b ∧ UBound.pos w b < UBound.pos w c) \ F).card := by
  classical
  let Q : UBound.Pool n := Finset.univ \ {a,b,c}
  let D := Q.powerset.image (insert a)
  have size : Q.card = n - 3 := by
    unfold Q
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [ab,ac,bc]
  have avoid (U) (hu : U ∈ Q.powerset) : a ∉ U ∧ b ∉ U ∧ c ∉ U := by
    have sub := Finset.mem_powerset.mp hu
    exact ⟨fun e => (Finset.mem_sdiff.mp (sub e)).2 (by simp),
      fun e => (Finset.mem_sdiff.mp (sub e)).2 (by simp),
      fun e => (Finset.mem_sdiff.mp (sub e)).2 (by simp)⟩
  have sz : D.card = 2 ^ (n-3) := by
    unfold D
    rw [Finset.card_image_of_injOn,Finset.card_powerset,size]
    intro U hu V hv eq
    have t := congrArg (fun X : UBound.Pool n => X.erase a) eq
    simpa [Finset.erase_insert (avoid U hu).1,Finset.erase_insert (avoid V hv).1] using t
  rw [← sz]
  apply UCutRank.count cap bc out D
  intro S hs
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hs
  simp [ab.symm,ac.symm,(avoid U hu).2.1,(avoid U hu).2.2]
