import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDisjointGapConflict
import AFTD.Kb.Tcs.UlamComplementaryGapCollision
import AFTD.Kb.Tcs.UlamSparseGapAlignment
import AFTD.Kb.Tcs.UlamOrderedGapVote
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamTwoPacketTest
import AFTD.Kb.Tcs.UlamFlatGapDistance
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPacketPair

/-!
# ulam_sparse_gap_rigidity

Topic: combinatorics   Node: bd359df856dd

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

For n natural, let S be a pool of marks with 4 ≤ S.card < n and let F be a family of words on Fin n. Assume UGapTurn.Long S F, meaning all pairs from F share at least S.card+1 letters in order, and UGapTurn.Covers S F, meaning for every word p and every assignment of ordinary labels outside S to gaps 0 through S.card using at most three distinct gaps, some word in F realizes a cyclic shift of that assignment with order p within each gap. Then there exists a label x outside S and a word w such that F ⊆ UBound.cylinder w (Finset.univ ∖ insert x S).
-/

set_option maxHeartbeats 1150000
namespace UGapTurn
open UBound Finset
open scoped Classical
variable {n : ℕ} {S : Pool n} {F : Fam n} {i : Gap S} {A B : Pool n} {p q : Word n}

structure Frame (S : Pool n) (F : Fam n) (i : Gap S) : Prop where
  sc : 4 ≤ S.card
  long : Long S F
  cover : Paired S F
  common : ∀ a ∈ F, ∀ b ∈ F, Same a b S
  used : ∀ a ∈ F, ∃ x ∉ S, rk a S x = i.val
  flat : ∀ p, ∃ a ∈ F, Flat S p a i

def Win (S : Pool n) (F : Fam n) (i : Gap S) (p : Word n) (A : Pool n) :=
  ∃ a ∈ F, Fits S p a ∧ ∀ x ∉ S, x ∈ A ↔ rk a S x = i.val

lemma exclusive (m : Frame S F i) (rev : Opp p q) (j : Gap S)
    (one : Win S F j p A) (other : Win S F j q (rest S \ A)) : False := by
  obtain ⟨a,af,ap,fa⟩ := one
  obtain ⟨b,bf,bq,fb⟩ := other
  refine ulam_complementary_gap_collision (m.common _ af _ bf)
    (m.long _ af _ bf) j.val ?_ ?_
  · intro x xs y ys eq₁ eq₂ l
    exact (bq y ys x xs eq₂.symm).mpr (rev _ _ ((ap x xs y ys eq₁).mp l))
  intro x xs
  have xo : x ∈ rest S := by simp [rest,xs]
  rw [← fa x xs,ne_eq,← fb x xs,mem_sdiff]
  tauto

lemma pairAt (m : Frame S F i) (p : Word n) (A : Pool n) (u v : Gap S)
    (adj : v = step S+u ∨ u = step S+v) :
    ∃ a ∈ F, Fits S p a ∧ ∃ r : Gap S,
      ∀ x ∉ S, rk a S x = ((if x ∈ A then u else v)+r).val := by
  rcases adj with rfl|rfl
  · obtain ⟨a,af,fit,r,eq⟩ := m.cover p A
    refine ⟨a,af,fit,r-u,fun x xs => ?_⟩
    rw [eq x xs]
    by_cases xa : x ∈ A <;> simp [xa,add_assoc]
  obtain ⟨a,af,fit,r,eq⟩ := m.cover p (rest S \ A)
  refine ⟨a,af,fit,r-v,fun x xs => ?_⟩
  rw [eq x xs]
  by_cases xa : x ∈ A <;> simp [xa,rest,xs,add_assoc]

lemma shift (m : Frame S F i) (p : Word n) (A : Pool n) (u v : Gap S) (ne : u ≠ v)
    (adj : v = step S+u ∨ u = step S+v) :
    ∃ a ∈ F, Fits S p a ∧ ∃ r : Gap S,
      (∀ x ∉ S, rk a S x = ((if x ∈ A then u else v) + r).val) ∧
      ((u+r=i ∧ Win S F i p A) ∨ (v+r=i ∧ Win S F i p (rest S \ A))) := by
  obtain ⟨a,af,fit,r,rule⟩ := pairAt m p A u v adj
  have diff : (u+r).val ≠ (v+r).val := fun e => ne (add_right_cancel (Fin.ext e))
  refine ⟨a,af,fit,r,rule,?_⟩
  obtain ⟨x,xs,hx⟩ := m.used a af
  rw [rule x xs] at hx
  by_cases xa : x ∈ A
  · rw [if_pos xa] at hx
    refine .inl ⟨Fin.ext hx,a,af,fit,?_⟩
    intro y ys
    rw [rule y ys,← hx]
    by_cases ya : y ∈ A <;> simp [ya,diff.symm]
  rw [if_neg xa] at hx
  refine .inr ⟨Fin.ext hx,a,af,fit,?_⟩
  intro y ys
  rw [rule y ys,← hx]
  by_cases ya : y ∈ A <;> simp [rest,ys,ya,diff]

lemma eitherSide (m : Frame S F i) (p : Word n) (A : Pool n) :
    Win S F i p A ∨ Win S F i p (rest S \ A) := by
  have sc := m.sc
  have ne : i ≠ step S+i := fun e => by
    have he := congrArg Fin.val e
    have := spread sc i
    omega
  obtain ⟨_,_,_,_,_,h⟩ := shift m p A i (step S+i) ne (.inl rfl)
  exact h.imp And.right And.right

lemma invert (m : Frame S F i) (rev : Opp p q) (h : Win S F i p A) :
    Win S F i q A :=
  (eitherSide m q A).resolve_right (exclusive m rev i h)

lemma binary (m : Frame S F i) (p : Word n) (A : Pool n) :
    Win S F i p A ↔ ¬ Win S F i p (rest S \ A) := by
  obtain ⟨q,rev⟩ := UGapTurn.reverse p
  exact ⟨fun a b => exclusive m rev i a (invert m rev b),
    (eitherSide m p A).resolve_right⟩

lemma prescribe (m : Frame S F i) (win : Win S F i p A) (j : Gap S) (ne : i ≠ j)
    (adj : j = step S+i ∨ i = step S+j) :
    ∃ a ∈ F, Fits S p a ∧ ∀ x ∉ S, rk a S x = (if x ∈ A then i else j).val := by
  obtain ⟨a,af,fit,r,rule,o⟩ := shift m p A i j ne adj
  have fix : i+r = i := (o.resolve_right (fun h => (binary m p A).mp win h.2)).1
  have z := add_left_cancel (show i+r = i+0 by rwa [add_zero])
  exact ⟨a,af,fit,fun x xs => by rw [rule x xs,z,add_zero]⟩

lemma win_inter (m : Frame S F i) (wa : Win S F i p A) (wb : Win S F i p B) :
    (A ∩ B).Nonempty := by
  by_contra none
  let j := step S + i
  let k := i - step S
  have eq : step S+k = i := add_sub_cancel _ _
  have left : j.val+2 ≤ i.val ∨ i.val+2 ≤ j.val := (spread m.sc i).symm
  have right := spread m.sc k
  rw [eq] at right
  have diff : j.val ≠ k.val := by
    have e : (step S+j).val = i.val → False := by
      unfold j
      have := m.sc
      simp only [Fin.val_add_eq_ite,step_val m.sc]
      split_ifs <;> omega
    intro he
    exact e (by rw [show j = k from Fin.ext he,eq])
  obtain ⟨q,rev⟩ := UGapTurn.reverse p
  obtain ⟨a,af,ap,ra⟩ := prescribe m wa j (by intro e; have := congrArg Fin.val e; omega) (.inl rfl)
  obtain ⟨b,bf,bq,rb⟩ := prescribe m (invert m rev wb) k
    (by intro e; have := congrArg Fin.val e; omega) (.inr eq.symm)
  refine ulam_disjoint_gap_conflict (m.long _ af _ bf) left right diff ?_ ?_ ?_ ?_
  · intro x xs
    rw [ra _ xs]
    split <;> simp
  · intro x xs
    rw [rb _ xs]
    split <;> simp
  · intro x xs e f
    rw [ra _ xs] at e
    rw [rb _ xs] at f
    refine none ⟨x,mem_inter.mpr ⟨?_,?_⟩⟩
    · by_contra h
      rw [if_neg h] at e
      omega
    by_contra h
    rw [if_neg h] at f
    omega
  intro x xs y ys e f l
  exact (bq y ys x xs f.symm).mpr (rev _ _ ((ap x xs y ys e).mp l))

lemma move (m : Frame S F i) (co : Same p q A) (other : Same p q (rest S \ A))
    (win : Win S F i p A) : Win S F i q A := by
  have sc := m.sc
  let j := step S + i
  have ne : i ≠ j := by
    intro he
    have e := congrArg Fin.val he
    have v := spread sc i
    unfold j at e
    omega
  obtain ⟨a,af,fit,rule⟩ := prescribe m win j ne (.inl rfl)
  have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  refine ⟨a,af,?_,?_⟩
  · intro x xs y ys e
    rw [fit x xs y ys e]
    rw [rule x xs,rule y ys] at e
    by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
    · exact co x xa y ya
    · simp [xa,ya,neq] at e
    · simp [xa,ya,neq.symm] at e
    exact other x (by simp [rest,xs,xa]) y (by simp [rest,ys,ya])
  intro x xs
  rw [rule x xs]
  by_cases xa : x ∈ A <;> simp [xa,neq.symm]


lemma three (m : Frame S F i) (cov : Covers S F) (p : Word n) (A : Pool n) (_ao : A ⊆ rest S)
    (B : Pool n) (bo : B ⊆ rest S \ A) :
    (Win S F i p A ∨ Win S F i p B ∨ Win S F i p (rest S \ (A ∪ B))) := by
  have sc := m.sc
  let u : Gap S := ⟨0,by omega⟩
  let v : Gap S := ⟨1,by omega⟩
  let w : Gap S := ⟨2,by omega⟩
  let f (x : Fin n) := if x ∈ A then u else if x ∈ B then v else w
  have sub : (rest S).image f ⊆ {u,v,w} := by
    apply image_subset_iff.mpr
    intro z _
    unfold f
    split_ifs <;> simp
  have lim : ((rest S).image f).card ≤ 3 := by
    have a := (card_le_card sub).trans (card_insert_le u {v,w})
    have b := card_insert_le v {w}
    rw [card_singleton] at b
    omega
  obtain ⟨a,af,fit,r,rule⟩ := cov p f lim
  have uv : (u+r).val ≠ (v+r).val := fun e => (show u ≠ v by simp [u,v])
    (add_right_cancel (Fin.ext e))
  have uw : (u+r).val ≠ (w+r).val := fun e => (show u ≠ w by simp [u,w])
    (add_right_cancel (Fin.ext e))
  have vw : (v+r).val ≠ (w+r).val := fun e => (show v ≠ w by simp [v,w])
    (add_right_cancel (Fin.ext e))
  have wa : Win S F (u+r) p A := by
    refine ⟨a,af,fit,?_⟩
    intro x xs
    rw [rule _ xs]
    by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;> simp [f,xa,xb,uv.symm,uw.symm]
  have wb : Win S F (v+r) p B := by
    refine ⟨a,af,fit,?_⟩
    intro x xs
    rw [rule _ xs]
    by_cases xb : x ∈ B
    · have xa := (mem_sdiff.mp (bo xb)).2
      simp [f,xa,xb]
    by_cases xa : x ∈ A <;> simp [f,xa,xb,uv,vw.symm]
  have wc : Win S F (w+r) p (rest S \ (A ∪ B)) := by
    refine ⟨a,af,fit,?_⟩
    intro x xs
    rw [rule _ xs]
    by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;> simp [f,xa,xb,rest,xs,uw,vw]
  obtain ⟨x,xs,hit⟩ := m.used a af
  have eq : f x + r = i := Fin.ext ((rule x xs).symm.trans hit)
  unfold f at eq
  split_ifs at eq
  · exact .inl (eq ▸ wa)
  · exact .inr (.inl (eq ▸ wb))
  exact .inr (.inr (eq ▸ wc))

lemma select (m : Frame S F i) (cov : Covers S F) (ne : (rest S).Nonempty) :
    ∃ x ∈ rest S, ∀ a ∈ F, rk a S x = i.val := by
  have all (p : Word n) : Win S F i p (rest S) := by
    obtain ⟨a,af,fit,eq⟩ := m.flat p
    exact ⟨a,af,fit,fun x xs => by simp [rest,xs,eq x xs]⟩
  obtain ⟨x,xo,win⟩ := ulam_ordered_gap_vote (rest S) ne (Win S F i) all
    (fun p A _ => binary m p A) (fun p A ao B bo => three m cov p A ao B bo)
    (fun _ _ _ _ _ => win_inter m) (fun _ _ _ _ u v => ⟨move m u v,move m u.symm v.symm⟩)
  refine ⟨x,xo,fun a af => ?_⟩
  let A := (rest S).filter fun z => rk a S z = i.val
  have wa : Win S F i a A :=
    ⟨a,af,fun _ _ _ _ _ => Iff.rfl,fun z zs => by simp [A,rest,zs]⟩
  exact (mem_filter.mp (win a A (filter_subset _ _) wa)).2

lemma insert_same {a b : Word n} {x : Fin n} (same : Same a b S)
    (rx : rk a S x = rk b S x) : Same a b (insert x S) := by
  have after (z) (zs : z ∈ S) :
      pos a z < pos a x ↔ pos b z < pos b x := by
    have rz : rk a S z = rk b S z := congrArg Finset.card
      (filter_congr (fun y hy => same y hy z zs))
    constructor
    · intro h
      apply UPacket.pos_of_rk (S:=S)
      rw [← rz,← rx]
      exact UPacket.rk_strict zs h
    intro h
    apply UPacket.pos_of_rk (S:=S)
    rw [rz,rx]
    exact UPacket.rk_strict zs h
  intro y hy z hz
  rcases mem_insert.mp hy with rfl|ys <;> rcases mem_insert.mp hz with rfl|zs
  · simp
  · by_cases e : y = z
    · subst z; simp
    have l := after z zs
    have n1 : pos a y ≠ pos a z := fun u => e (pos_inj a u)
    have n2 : pos b y ≠ pos b z := fun u => e (pos_inj b u)
    omega
  · exact after y ys
  exact same _ ys _ zs

end UGapTurn
open UBound Finset UGapTurn

theorem ulam_sparse_gap_rigidity {n : ℕ} (S : Pool n) (sc : 4 ≤ S.card)
    (sn : S.card < n) (F : Fam n) (h : UGapTurn.Long S F) (cov : UGapTurn.Covers S F) :
    ∃ x ∉ S, ∃ w : Word n, F ⊆ cylinder w (univ \ insert x S) := by
  obtain ⟨i,co,used,flat⟩ := ulam_sparse_gap_alignment S sc sn F h (paired cov)
  have m : UGapTurn.Frame S F i := ⟨sc,h,paired cov,co,used,flat⟩
  have ne : (rest S).Nonempty := by
    rw [← card_pos,rest,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,xo,eq⟩ := UGapTurn.select m cov ne
  obtain ⟨a,af,_⟩ := flat 1
  refine ⟨x,(mem_sdiff.mp xo).2,a,?_⟩
  intro b bf
  apply mem_cylinder.mpr
  rw [show univ \ (univ \ insert x S) = insert x S by ext; simp]
  exact UGapTurn.insert_same (co _ bf _ af) ((eq _ bf).trans (eq _ af).symm)
