import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_tied_restoration

Topic: fair_division   Node: 3cfdc73ca2e9

Provenance: original. Related work: OP-13, arXiv:1807.10684. Uses the zeroed item, sink and restoration lemmas of ef1_po_mixed_manna_one_chore_type. The common cost scaling reduces general restoration to an exact utility tie.

Fix any item count m. Setting the value of item o to zero for all three agents gives the residual profile. A candidate consists of a complete assignment which is EF1 and Pareto optimal for that profile and a recipient who envies nobody under that assignment for the residual profile. Restoration changes only the owner of o to that recipient and uses the original values. Assume the following repair property. For every three-agent signed real additive profile on m items and every item o strictly disliked by all agents, suppose there is a candidate whose restoration is Pareto dominated, yet every complete assignment weakly improving all agents over that restoration leaves the recipient at exactly the same own utility. Then some candidate has a Pareto-optimal restoration. Under that hypothesis, every signed real additive profile on m items for three agents admits a complete EF1 and Pareto-optimal allocation.
-/

namespace MannaThreshold
open MixedManna Finset
variable {m : ℕ}
abbrev Person := Fin 3
abbrev Profile (m : ℕ) := Person → Fin m → ℝ
abbrev Old (m : ℕ) := Fin m → Person
abbrev Pick (m : ℕ) := Old m × Person
abbrev put (p : Pick m) (o : Fin m) := Function.update p.1 o p.2
noncomputable def scale (v : Profile m) (o : Fin m) (t : ℝ) : Profile m :=
  fun i x => if x = o then t * v i x else v i x

theorem muted (v : Profile m) (o : Fin m) (t : ℝ) :
    mute (scale v o t) o = mute v o := by
  funext i x
  by_cases h : x = o <;> simp [mute,scale,h]

theorem one (v : Profile m) (o : Fin m) : scale v o 1 = v := by
  funext i x
  by_cases h : x = o <;> simp [scale,h]

theorem own (v : Profile m) (o : Fin m) (t : ℝ) (b : Old m) (i : Person) :
    value (scale v o t) b i i = value (mute v o) b i i + if b o = i then t * v i o else 0 := by
  have h := mute_value (scale v o t) o b i i
  rw [muted] at h
  rw [h,show scale v o t i o = t * v i o by simp [scale],sub_add_cancel]

theorem initial (v : Profile m) (o : Fin m) (t : ℝ) (p : Pick m) (i : Person) :
    value (scale v o t) (put p o) i i =
      value (mute v o) p.1 i i + if p.2 = i then t * v i o else 0 := by
  rw [put,change_owner,muted,show scale v o t i o = t * v i o by simp [scale]]

def good (v : Profile m) (o : Fin m) (p : Pick m) : Prop :=
  fair (mute v o) p.1 ∧ efficient (mute v o) p.1 ∧
  ∀ j, value (mute v o) p.1 p.2 j ≤ value (mute v o) p.1 p.2 p.2

def lost (v : Profile m) (o : Fin m) (t : ℝ) : Prop :=
  ∀ p, good v o p → ¬ efficient (scale v o t) (put p o)

noncomputable def price (v : Profile m) (o : Fin m) (p : Pick m) (b : Old m) : ℝ :=
  (value (mute v o) p.1 p.2 p.2 - value (mute v o) b p.2 p.2) / (-v p.2 o)

theorem earlier (v : Profile m) (o : Fin m) (ho : ∀ i, v i o < 0)
    (p : Pick m) (hp : good v o p) (b : Old m) (t : ℝ) (ht : 0 < t)
    (h : ∀ i, value (scale v o t) (put p o) i i ≤ value (scale v o t) b i i)
    (he : value (scale v o t) (put p o) p.2 p.2 < value (scale v o t) b p.2 p.2) :
    0 < price v o p b ∧ price v o p b < t ∧
    ∀ s, price v o p b ≤ s → s < t → ¬ efficient (scale v o s) (put p o) := by
  have ne : b o ≠ p.2 := by
    intro eq
    apply hp.2.1
    refine ⟨b,fun i => ?_,p.2,?_⟩
    · have hj := h i
      rw [initial,own,eq] at hj
      exact le_of_add_le_add_right hj
    rw [initial,own,eq] at he
    exact lt_of_add_lt_add_right he
  have plus := mul_neg_of_pos_of_neg ht (ho (b o))
  have donor : value (mute v o) b p.2 p.2 < value (mute v o) p.1 p.2 p.2 := by
    by_contra! ha
    apply hp.2.1
    refine ⟨b,?_,b o,?_⟩
    · intro i
      by_cases e : p.2 = i
      · subst i; exact ha
      have hj := h i
      rw [initial,own,if_neg e,add_zero] at hj
      split at hj
      · next e' => subst i; exact hj.trans (add_le_of_nonpos_right plus.le)
      · exact hj.trans_eq (add_zero _)
    · have hj := h (b o)
      rw [initial,own,if_neg ne.symm,if_pos rfl,add_zero] at hj
      exact hj.trans_lt (add_lt_of_neg_right _ plus)
  have hd := neg_pos.mpr (ho p.2)
  rw [initial,own,if_pos rfl,if_neg ne,add_zero] at he
  refine ⟨div_pos (sub_pos.mpr donor) hd,(div_lt_iff₀ hd).2 (by linarith only [he]),?_⟩
  intro s hs st
  have hle := (div_le_iff₀ hd).mp hs
  have gain : t * v (b o) o < s * v (b o) o :=
    mul_lt_mul_of_neg_right st (ho _)
  intro eff
  apply eff
  refine ⟨b,?_,b o,?_⟩
  · intro i
    rw [initial,own]
    by_cases e : p.2 = i
    · subst i
      rw [if_pos rfl,if_neg ne,add_zero]
      linarith only [hle]
    have hj := h i
    rw [initial,own,if_neg e,add_zero] at hj
    rw [if_neg e,add_zero]
    by_cases eb : b o = i
    · subst i
      rw [if_pos rfl] at hj ⊢
      exact hj.trans (add_le_add le_rfl gain.le)
    rwa [if_neg eb] at hj ⊢
  · have hj := h (b o)
    rw [initial,own,if_neg ne.symm,if_pos rfl] at hj ⊢
    linarith only [hj,gain]

theorem first_loss (v : Profile m) (o : Fin m) (ho : ∀ i, v i o < 0)
    (hex : ∃ p, good v o p) (hbad : lost v o 1) :
    ∃ (t : ℝ) (p : Pick m), 0 < t ∧ t ≤ 1 ∧ lost v o t ∧ good v o p ∧
      ∀ b : Old m, (∀ i, value (scale v o t) (put p o) i i ≤ value (scale v o t) b i i) →
        value (scale v o t) b p.2 p.2 = value (scale v o t) (put p o) p.2 p.2 := by
  classical
  let R := insert (1:ℝ) (univ.image (fun z : Pick m × Old m => price v o z.1 z.2))
  let S := R.filter fun t => 0 < t ∧ lost v o t
  have start : (1:ℝ) ∈ S := mem_filter.mpr ⟨mem_insert_self _ _,one_pos,hbad⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image S id ⟨1,start⟩
  obtain ⟨_,htp,htb⟩ := mem_filter.mp ht
  by_contra! hn
  have chooseB (p : Pick m) (hp : good v o p) :
      ∃ b : Old m, (∀ i, value (scale v o t) (put p o) i i ≤ value (scale v o t) b i i) ∧
        value (scale v o t) (put p o) p.2 p.2 < value (scale v o t) b p.2 p.2 := by
    obtain ⟨b,hb,ne⟩ := hn t p htp (hmin 1 start) htb hp
    exact ⟨b,hb,lt_of_le_of_ne (hb _) (Ne.symm ne)⟩
  choose! b hb he using chooseB
  have down (p : Pick m) (hp : good v o p) :=
    earlier v o ho p hp (b p) t htp (hb p hp) (he p hp)
  let T := univ.filter (good v o)
  obtain ⟨p,hp⟩ := hex
  have hpT : p ∈ T := mem_filter.mpr ⟨mem_univ _,hp⟩
  obtain ⟨q,hq,top⟩ := exists_max_image T (fun x => price v o x (b x)) ⟨p,hpT⟩
  obtain ⟨hpos,hlt,_⟩ := down q (mem_filter.mp hq).2
  apply hlt.not_ge
  apply hmin
  apply mem_filter.mpr
  refine ⟨mem_insert_of_mem (mem_image.mpr ⟨(q,b q),mem_univ _,rfl⟩),hpos,?_⟩
  intro x hx
  exact (down x hx).2.2 _ (top x (mem_filter.mpr ⟨mem_univ _,hx⟩)) hlt

end MannaThreshold

namespace MannaThreshold
open MixedManna Finset
variable {m : ℕ}

theorem lift (v : Profile m) (o : Fin m) (ho : ∀ i, v i o < 0)
    (hold : ∃ a, fair (mute v o) a ∧ efficient (mute v o) a)
    (repair : ∀ (w : Profile m) (a : Old m) (i : Person), (∀ k, w k o < 0) →
      fair (mute w o) a → efficient (mute w o) a →
      (∀ j, value (mute w o) a i j ≤ value (mute w o) a i i) →
      ¬ efficient w (Function.update a o i) →
      (∀ b, (∀ k, value w (Function.update a o i) k k ≤ value w b k k) →
        value w b i i = value w (Function.update a o i) i i) →
      ∃ (b : Old m) (j : Person), fair (mute w o) b ∧ efficient (mute w o) b ∧
        (∀ k, value (mute w o) b j k ≤ value (mute w o) b j j) ∧
        efficient w (Function.update b o j)) :
    ∃ b, fair v b ∧ efficient v b := by
  obtain ⟨a,ha,ea⟩ := hold
  obtain ⟨i,hi⟩ := sink (mute v o) a ea
  have hex : ∃ p, good v o p := ⟨(a,i),ha,ea,hi⟩
  by_contra! fail
  have hbad : lost v o 1 := by
    intro p hp
    rw [one]
    exact fail _ (add_fair v o ho p.1 p.2 hp.1 hp.2.2)
  obtain ⟨t,p,ht,_,hl,hp,hfix⟩ := first_loss v o ho hex hbad
  have good' : good (scale v o t) o p := by
    unfold good
    rw [muted]
    exact hp
  obtain ⟨b,j,hb,eb,hj,hnew⟩ := repair (scale v o t) p.1 p.2
    (fun k => by simpa only [scale,if_true] using mul_neg_of_pos_of_neg ht (ho k))
    good'.1 good'.2.1 good'.2.2 (hl p hp) hfix
  rw [muted] at hb eb hj
  exact hl (b,j) ⟨hb,eb,hj⟩ hnew

end MannaThreshold

open MixedManna Finset

theorem ef1_po_mixed_manna_three_of_tied_restoration (m : ℕ)
    (repair : ∀ (w : Fin 3 → Fin m → ℝ) (o : Fin m) (a : Fin m → Fin 3) (i : Fin 3),
      (∀ k, w k o < 0) → MixedManna.fair (MixedManna.mute w o) a → MixedManna.efficient (MixedManna.mute w o) a →
      (∀ j, MixedManna.value (MixedManna.mute w o) a i j ≤ MixedManna.value (MixedManna.mute w o) a i i) →
      ¬ MixedManna.efficient w (Function.update a o i) →
      (∀ b, (∀ k, MixedManna.value w (Function.update a o i) k k ≤ MixedManna.value w b k k) →
        MixedManna.value w b i i = MixedManna.value w (Function.update a o i) i i) →
      ∃ (b : Fin m → Fin 3) (j : Fin 3), MixedManna.fair (MixedManna.mute w o) b ∧ MixedManna.efficient (MixedManna.mute w o) b ∧
        (∀ k, MixedManna.value (MixedManna.mute w o) b j k ≤ MixedManna.value (MixedManna.mute w o) b j j) ∧
        MixedManna.efficient w (Function.update b o j)) (v : Fin 3 → Fin m → ℝ) :
    ∃ a : Fin m → Fin 3, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a := by
  classical
  let C (w : Fin 3 → Fin m → ℝ) := univ.filter fun o => ∀ i, w i o < 0
  suffices ∀ r : ℕ, ∀ w : Fin 3 → Fin m → ℝ, (C w).card = r →
      ∃ a, fair w a ∧ efficient w a from this _ v rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro w hr
    by_cases hc : (C w).Nonempty
    · obtain ⟨o,ho⟩ := hc
      have ss : C (mute w o) ⊂ C w := by
        constructor
        · intro g hg
          have hneg := (mem_filter.mp hg).2
          by_cases h : g = o
          · have h0 := hneg 0
            simp [mute,h] at h0
          exact mem_filter.mpr ⟨mem_univ _,fun i => by simpa [mute,h] using hneg i⟩
        · intro h
          have h0 := (mem_filter.mp (h ho)).2 0
          simp [mute] at h0
      have hr' := card_lt_card ss
      rw [hr] at hr'
      exact MannaThreshold.lift w o (mem_filter.mp ho).2 (ih _ hr' _ rfl)
        (fun u => repair u o)
    · exact ef1_po_mixed_manna_one_chore_type 3 m (by decide) w (fun _ => 1)
        (fun _ => one_pos) (fun g hg => (hc ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩).elim)
