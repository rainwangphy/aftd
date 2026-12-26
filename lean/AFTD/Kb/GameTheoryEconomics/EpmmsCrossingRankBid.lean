import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_crossing_rank_bid

Topic: fair_division   Node: 0c4a44f1e3f2

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

For one voter label nine distinct goods a,b,c,d,e,f,h,i,k outside Y, and one good g in Y. Assume weakly increasing prices in order h,c,f,k,i,e,g,d,b,a. Write x for the price of f,h,i,k together. Y costs at most x. Each of ab, aeh, bci, dfk costs strictly more than x, and ack costs less than Y. Then at least one of ad and bdh is approved by this voter. Y can contain arbitrarily many other goods.
-/

set_option maxHeartbeats 1000000
open E3130 Finset
namespace E3130.RankBid

def covers (z a b c d e f : ℝ) := ∀ (i j k l m : Bool),
    (a + (if i then b else 0) + (if j then c else 0) + (if k then d else 0) +
      (if l then e else 0) + (if m then f else 0) ≤ z) ∨
    ((if i then 0 else b) + (if j then 0 else c) + (if k then 0 else d) +
      (if l then 0 else e) + (if m then 0 else f) ≤ z)

-- Repeated names can only increase the sum on the list.
lemma listBound {m : ℕ} {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j)
    (L : List (Fin m)) : worth v L.toFinset ≤ (L.map v).sum := by
  induction L with
  | nil => simp [worth,additive_valuation]
  | cons j L ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : j ∈ L.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hv j))
    change ∑ i ∈ insert j L.toFinset, v i ≤ _
    rw [sum_insert h]
    exact add_le_add le_rfl ih

lemma listCover {m : ℕ} {v : Fin m → ℝ} {D G : Goods m} {a : Fin m}
    (L : List (Fin m)) (hv : ∀ j, 0 ≤ v j) (sub : D ∪ G ⊆ (a :: L).toFinset)
    (p : ∀ P : Fin m → Bool,
      v a + (L.map (fun j => if P j then v j else 0)).sum ≤ worth v D ∨
      (L.map (fun j => if P j then 0 else v j)).sum ≤ worth v D) : ok v D G := by
  by_contra h
  obtain ⟨Y,hy,yl,zl⟩ := break_ok h
  have bad {S T : Goods m} (ss : S ⊆ D ∪ G) (st : T ⊆ D ∪ G)
      (dj : Disjoint S T) (na : a ∉ T)
      (lo : worth v D < worth v S) (hi : worth v D < worth v T) : False := by
    let P : Fin m → Bool := fun j => decide (j ∉ T)
    let u : Fin m → ℝ := fun j => if P j then v j else 0
    let w : Fin m → ℝ := fun j => if P j then 0 else v j
    have un : ∀ j, 0 ≤ u j := by intro j; unfold u; split <;> simp [hv]
    have wn : ∀ j, 0 ≤ w j := by intro j; unfold w; split <;> simp [hv]
    rcases p P with l|r
    · have eq : worth v S = worth u S := by
        apply sum_congr rfl
        intro j js
        have jt := disjoint_left.mp dj js
        simp [u,P,jt]
      have q := (worth_mon u un (ss.trans sub)).trans (listBound un (a :: L))
      have ua : u a = v a := by simp [u,P,na]
      rw [List.map_cons,List.sum_cons,ua] at q
      exact lo.not_ge (eq.le.trans (q.trans l))
    have eq : worth v T = worth w T := by
      apply sum_congr rfl
      intro j jt
      simp [w,P,jt]
    have q := (worth_mon w wn (st.trans sub)).trans (listBound wn (a :: L))
    have wa : w a = 0 := by simp [w,P,na]
    rw [List.map_cons,List.sum_cons,wa,zero_add] at q
    exact hi.not_ge (eq.le.trans (q.trans r))
  by_cases ha : a ∈ Y
  · exact bad hy sdiff_subset disjoint_sdiff (fun t => (mem_sdiff.mp t).2 ha) yl zl
  exact bad sdiff_subset hy sdiff_disjoint ha zl yl

lemma six {m : ℕ} {v : Fin m → ℝ} {D G : Goods m} {a b c d e f : Fin m}
    (hv : ∀ j, 0 ≤ v j) (sub : D ∪ G ⊆ {a,b,c,d,e,f})
    (p : covers (worth v D) (v a) (v b) (v c) (v d) (v e) (v f)) : ok v D G := by
  refine listCover (a:=a) [b,c,d,e,f] hv (by simpa using sub) ?_
  intro P
  simpa [add_assoc] using p (P b) (P c) (P d) (P e) (P f)

lemma five {m : ℕ} {v : Fin m → ℝ} {D G : Goods m} {a b c d e : Fin m}
    (hv : ∀ j, 0 ≤ v j) (sub : D ∪ G ⊆ {a,b,c,d,e})
    (p : covers (worth v D) (v a) (v b) (v c) (v d) (v e) 0) : ok v D G := by
  refine listCover (a:=a) [b,c,d,e] hv (by simpa using sub) ?_
  intro P
  simpa [add_assoc] using p (P b) (P c) (P d) (P e) false

end E3130.RankBid

namespace E3130.RankBid

lemma twoSix {a b c d f h : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hc : h ≤ c) (hf : c ≤ f)
    (ph : 0 ≤ h) (bh : b+h ≤ a) (cf : c+f ≤ b) (dh : f+h ≤ d) (cfd : c+f ≤ d+h) :
    covers (a+d) a b c d f h := by
  intro i j k l m
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] <;>
    first | (right; linarith) | (left; linarith)

lemma twoFive {a d e i g : ℝ} (ad : d ≤ a) (de : e ≤ d) (di : i ≤ d) (dg : g ≤ d)
    (pos : 0 ≤ d) : covers (a+d) a d e i g 0 := by
  intro p q r s t
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ite_self, add_zero, zero_add] <;>
    first | (right; linarith) | (left; linarith)

end E3130.RankBid

set_option maxHeartbeats 1500000
namespace E3130.RankBid

lemma trioHigh {b d h e f g : ℝ} (bd : d ≤ b) (de : e ≤ d) (df : f ≤ d)
    (dg : g ≤ d) (hh : 0 ≤ h) (dd : 0 ≤ d) :
    covers (b+d+h) b d h e f g := by
  intro i j k l m
  have hl : (if j then h else 0) ≤ h := by
    split
    · exact le_rfl
    exact hh
  have hr : (if j then 0 else h) ≤ h := by
    split
    · exact hh
    exact le_rfl
  -- If the first side is too dear it used at least two of d,e,f,g.
  by_contra! bad
  obtain ⟨high,other⟩ := bad
  cases i <;> cases k <;> cases l <;> cases m <;>
    simp only [Bool.false_eq_true,if_false,if_true,zero_add,add_zero] at high other <;>
    linarith only [high,other,hl,hr,bd,de,df,dg,dd]

lemma trioLow {a b c d h k : ℝ} (pa : b ≤ a) (pb : d ≤ b) (pk : k ≤ d)
    (pc : c ≤ k) (ph : h ≤ c) (hn : 0 ≤ h) (small : a ≤ b+h)
    (ak : a+k ≤ b+d) (kc : k+c ≤ b) (kc2 : k+c ≤ d+h) :
    covers (b+d+h) a b c d h k := by
  intro i j q l m
  have cap (t : Bool) (x : ℝ) (hx : 0 ≤ x) : (if t then 0 else x) ≤ x := by
    split
    · exact hx
    exact le_rfl
  have cr := cap j c (hn.trans ph)
  have kr := cap m k ((hn.trans ph).trans pc)
  have hr := cap l h hn
  cases i with
  | true =>
    right
    have dr := cap q d (((hn.trans ph).trans pc).trans pk)
    simp only [if_true,zero_add]
    linarith only [kc,cr,kr,hr,dr]
  | false =>
    cases q with
    | false =>
      -- With b,d together on the right, the left needs both c and k to exceed the cap.
      have hl : (if l then h else 0) ≤ h := by
        split
        · exact le_rfl
        exact hn
      by_contra! bad
      obtain ⟨high,other⟩ := bad
      cases j <;> cases m <;>
        simp only [Bool.false_eq_true,if_false,if_true,zero_add,add_zero] at high other <;>
        linarith only [high,other,ak,pc,ph,hn,hl,hr]
    | true =>
      cases l with
      | true =>
        right
        simp only [Bool.false_eq_true,if_false,if_true,add_zero]
        linarith only [kc2,cr,kr]
      | false =>
        by_contra! bad
        obtain ⟨high,other⟩ := bad
        cases j <;> cases m <;>
          simp only [Bool.false_eq_true,if_false,if_true,zero_add,add_zero] at high other <;>
          linarith only [high,other,small,pc,pk,ph,hn]

end E3130.RankBid

set_option maxHeartbeats 5000000
open E3130 Finset E3130.Spare E3130.RankBid

theorem epmms_crossing_rank_bid {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ r t, 0 ≤ u r t) (r : Fin 4) (a b c d e f h i k g : Fin m) (Y : Goods m)
    (dist : [a,b,c,d,e,f,h,i,k,g].Nodup)
    (parts : four {a,b} {c,d,e} {f,h,i,k} Y) (gy : g ∈ Y) :
    let v := u r
    let x := v f + v h + v i + v k
    v h ≤ v c → v c ≤ v f → v f ≤ v k → v k ≤ v i → v i ≤ v e →
    v e ≤ v g → v g ≤ v d → v d ≤ v b → v b ≤ v a →
    worth v Y ≤ x → x < v a + v b →
    x < v a + v e + v h → x < v b + v c + v i → x < v d + v f + v k →
    v a + v c + v k < worth v Y →
    takes u r {a,d} ∨ takes u r {b,d,h} := by
  intro v x hc cf fk ki ie eg gd db ba yx ax p q s l
  have hv : ∀ j, 0 ≤ v j := hu r
  have dh : v i + v h ≤ v d := by unfold x at s; linarith only [s]
  have cb : v c + v k ≤ v b := by linarith only [l,yx,ax]
  have cd : v c + v k ≤ v d + v h := by linarith only [l,yx,p,eg,gd]
  have ak : v a + v k ≤ v b + v d := by linarith only [l,yx,q,dh,hv h]
  have yl : v i + (worth v Y - v g) ≤ v a + v d := by linarith only [p,yx,eg,dh]
  have cost (z : Fin m) (nz : z ∉ Y) :
      worth v (insert z (Y.erase g)) = v z + (worth v Y - v g) := by
    have zg : z ∉ Y.erase g := fun t => nz (mem_erase.mp t).2
    have eq : v g + worth v (Y.erase g) = worth v Y := add_sum_erase Y v gy
    rw [show worth v (insert z (Y.erase g)) = v z + worth v (Y.erase g) from sum_insert zg]
    linarith only [eq]
  have nk : k ∉ Y := disjoint_left.mp parts.bc.ab.cd.bc.dj (by simp)
  have ni : i ∉ Y := disjoint_left.mp parts.bc.ab.cd.bc.dj (by simp)
  have ad : worth v {a,d} = v a + v d := by
    have ne : a ≠ d := by simp at dist; grind
    simp [worth,additive_valuation,ne]
  have bdh : worth v {b,d,h} = v b + v d + v h := by
    have ne : b ≠ d ∧ b ≠ h ∧ d ≠ h := by simp at dist; grind
    simp [worth,additive_valuation,ne.1,ne.2.1,ne.2.2,add_assoc]
  simp at dist
  rcases le_total (v b + v h) (v a) with bh|bh
  · left
    have t : four {b,c,f,h} {e,i,g} {a,d} (insert k (Y.erase g)) := by
      intro j
      have old := parts j
      simp only [mem_insert,mem_singleton,mem_erase] at old ⊢
      grind
    have small : worth v (insert k (Y.erase g)) ≤ worth v {a,d} := by
      rw [ad,cost k nk]; linarith only [ki,yl]
    apply E3130.Sieve.bid hv t small
    · apply six (a:=a) (b:=b) (c:=c) (d:=d) (e:=f) (f:=h) hv
      · intro j; simp only [mem_union,mem_insert,mem_singleton]; grind only
      rw [ad]
      exact twoSix ba db hc cf (hv h) bh (by linarith only [cb,fk])
        (by linarith only [dh,fk,ki]) (by linarith only [cd,fk])
    apply five (a:=a) (b:=d) (c:=e) (d:=i) (e:=g) hv
    · intro j; simp only [mem_union,mem_insert,mem_singleton]; grind only
    rw [ad]
    exact twoFive (db.trans ba) (eg.trans gd) (ie.trans (eg.trans gd)) gd (hv d)
  right
  have t : four {e,f,g} {a,c,k} {b,d,h} (insert i (Y.erase g)) := by
    intro j
    have old := parts j
    simp only [mem_insert,mem_singleton,mem_erase] at old ⊢
    grind
  have small : worth v (insert i (Y.erase g)) ≤ worth v {b,d,h} := by
    rw [bdh,cost i ni]; linarith only [bh,yl]
  apply E3130.Sieve.bid hv t small
  · apply six (a:=b) (b:=d) (c:=h) (d:=e) (e:=f) (f:=g) hv
    · intro j; simp only [mem_union,mem_insert,mem_singleton]; grind only
    rw [bdh]
    exact trioHigh db (eg.trans gd) (by linarith only [fk,ki,ie,eg,gd]) gd (hv h) (hv d)
  apply six (a:=a) (b:=b) (c:=c) (d:=d) (e:=h) (f:=k) hv
  · intro j; simp only [mem_union,mem_insert,mem_singleton]; grind only
  rw [bdh]
  exact trioLow ba db (by linarith only [ki,ie,eg,gd]) (cf.trans fk) hc (hv h) bh ak (by linarith only [cb]) (by linarith only [cd])
