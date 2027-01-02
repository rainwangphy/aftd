import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_full_layout_rigidity

Topic: combinatorics   Node: 050b6f57530f

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

For a natural number n let S be a set (Pool n) of at least three labels. Let F be a family (Fam n) of permutations of n labels satisfying Anti F (n − S.card), so every two members have a common subsequence of length at least S.card. Suppose for every permutation p of type Word n some q in F agrees on the absolute position of every label outside S, meaning pos p x = pos q x for each x outside S. Then there exists a permutation w of type Word n with F equal to cylinder w (univ ∖ S). The second argument of cylinder is the free set. This is exactly the family inducing the same relative order as w on S.
-/

set_option maxHeartbeats 1000000
namespace UAllMarks
open UBound Finset UPacket
variable {n : ℕ} {S : Pool n} {F : Fam n} {a b : Word n}

lemma far (ha : Anti F (n-S.card)) (aa : a ∈ F) (bb : b ∈ F)
    (E : Pool n)
    (opp : ∀ x ∉ S, x ∉ E → ∀ y ∉ S, y ∉ E → pos a x < pos a y → pos b y < pos b x)
    (sep : ∀ x ∉ S, rk a S x + E.card + 1 < rk b S x ∨
                      rk b S x + E.card + 1 < rk a S x) : Same a b S := by
  obtain ⟨D,du,dc,matchD⟩ := deletion a b univ
  let L := (univ : Pool n) \ D
  have same : Same a b L := matchD
  have size : S.card ≤ L.card := by
    have h := dist_of_lcs (ha a aa b bb)
    have sc : S.card ≤ n := by simpa using card_le_univ S
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc]
    omega
  have one : ((L \ S) \ E).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx,xe⟩ := mem_sdiff.mp hx
    obtain ⟨hy,ye⟩ := mem_sdiff.mp hy
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    rcases lt_trichotomy (pos a x) (pos a y) with h|h|h
    · exact (not_lt_of_ge (opp x xs xe y ys ye h).le ((same x xl y yl).mp h)).elim
    · exact pos_inj a h
    · exact (not_lt_of_ge (opp y ys ye x xs xe h).le ((same y yl x xl).mp h)).elim
  have lim := card_le_card (show (L \ S) ∩ E ⊆ E from inter_subset_right)
  have eq := card_sdiff_add_card_inter (L \ S) E
  have eq' := card_sdiff_add_card_inter L S
  have sub : L ⊆ S := by
    intro x xl
    by_contra xs
    have f := match_rank (S := S) same xl
    have g := match_rank (S := S) same.symm xl
    rcases sep x xs with h|h <;> omega
  exact same.mono (eq_of_subset_of_card_le sub size).symm.subset

lemma rank_layout (keep : ∀ x ∉ S, pos a x = pos b x) (x : Fin n) (hx : x ∉ S) :
    rk a S x = rk b S x := by
  have split (p : Word n) : rk p S x + rk p (univ \ S) x = pos p x := by
    unfold rk
    rw [← card_union_of_disjoint, ← filter_union, show S ∪ (univ \ S) = univ by ext; simp,
      count_preceding]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff
  have out : rk a (univ \ S) x = rk b (univ \ S) x := by
    unfold rk
    apply congrArg Finset.card
    apply filter_congr
    intro y hy
    rw [keep y (mem_sdiff.mp hy).2,keep x hx]
  have h := split a
  rw [out,keep x hx] at h
  exact Nat.add_right_cancel (h.trans (split b).symm)

def Model (p a : Word n) (S : Pool n) (k : ℕ) :=
  Same p a (univ \ S) ∧ ∀ x ∉ S, rk p S x = k

lemma block (full : ULay.Full F S) (a : Word n) (k : ℕ) (hk : k ≤ S.card) :
    ∃ p ∈ F, Model p a S k := by
  obtain ⟨A,sub,ac⟩ := exists_subset_card_eq hk
  let key := fun x => if x ∈ S then if x ∈ A then 0 else n+1 else pos a x + 1
  obtain ⟨w,hw⟩ := UChart.realizing key
  obtain ⟨p,hp,eq⟩ := full w
  refine ⟨p,hp,?_,?_⟩
  · intro x hx y hy
    have xs := (mem_sdiff.mp hx).2
    have ys := (mem_sdiff.mp hy).2
    rw [← eq x xs,← eq y ys]
    constructor
    · intro h
      rcases lt_trichotomy (pos a x) (pos a y) with g|g|g
      · exact g
      · exact (h.ne (congrArg (pos w) (pos_inj a g))).elim
      · exact (h.not_ge (hw y x (by simpa [key,xs,ys] using g)).le).elim
    exact fun g => hw x y (by simpa [key,xs,ys] using g)
  · intro x hx
    rw [← rank_layout eq x hx, ← ac]
    unfold rk
    apply congrArg Finset.card
    ext y
    rw [mem_filter]
    constructor
    · rintro ⟨ys,lt⟩
      by_contra no
      have u : pos a x < n := (a.symm x).isLt
      exact lt.not_ge (hw x y (by simpa [key,hx,ys,no] using u)).le
    · intro h
      exact ⟨sub h, hw y x (by simp [key,h,sub h,hx])⟩

lemma turn (full : ULay.Full F S) (a : Word n) :
    ∃ b ∈ F, (∀ x ∉ S, ∀ y ∉ S, pos a x < pos a y → pos b y < pos b x) ∧
      ∀ x ∉ S, rk b S x = if rk a S x < 2 then S.card else 0 := by
  let key := fun x => if x ∈ S then n else if rk a S x < 2 then 2*n-pos a x else n-1-pos a x
  obtain ⟨w,hw⟩ := UChart.realizing key
  obtain ⟨p,hp,eq⟩ := full w
  refine ⟨p,hp,?_,?_⟩
  · intro x xs y ys h
    rw [← eq x xs,← eq y ys]
    apply hw
    have ax : pos a x < n := (a.symm x).isLt
    have ay : pos a y < n := (a.symm y).isLt
    have le := rk_mono (S:=S) h.le
    simp only [key,if_neg xs,if_neg ys]
    split_ifs <;> omega
  · intro x xs
    rw [← rank_layout eq x xs]
    have ax : pos a x < n := (a.symm x).isLt
    by_cases e : rk a S x < 2
    · rw [if_pos e,rk,filter_true_of_mem]
      intro y ys
      apply hw
      simp only [key,if_pos ys,if_neg xs,if_pos e]
      omega
    · rw [if_neg e,rk,filter_eq_empty_iff.mpr,card_empty]
      intro y ys
      apply not_lt_of_ge
      apply le_of_lt
      apply hw
      simp only [key,if_pos ys,if_neg xs,if_neg e]
      omega

lemma front (sc : 4 ≤ S.card) (ha : Anti F (n-S.card)) (full : ULay.Full F S)
    (af : a ∈ F) (bf : b ∈ F) (h : Model b a S S.card) : Same a b S := by
  obtain ⟨p,pf,rev,rank⟩ := turn full a
  obtain ⟨m,mf,mo,mr⟩ := block full a 2 (by omega)
  obtain ⟨q,hq⟩ := UChart.realizing (fun x => n-pos a x)
  obtain ⟨v,vf,vo,vr⟩ := block full q 0 (by omega)
  have back (x y : Fin n) (lt : pos a x < pos a y) : pos q y < pos q x := by
    have ay : pos a y < n := (a.symm y).isLt
    exact hq _ _ (by omega)
  have ap : Same a p S := by
    apply far ha af pf ∅
    · exact fun x hx _ y hy _ => rev x hx y hy
    intro x hx
    rw [rank x hx,card_empty]
    split_ifs <;> omega
  have mp : Same m p S := by
    apply far ha mf pf ∅
    · intro x hx _ y hy _ e
      exact rev x hx y hy ((mo x (by simp [hx]) y (by simp [hy])).mp e)
    intro x hx
    rw [rank x hx,mr x hx,card_empty]
    split_ifs <;> omega
  have paired {w : Word n} (wf : w ∈ F) (ord : Same w a (univ \ S))
      (rankw : ∀ x ∉ S, 2 ≤ rk w S x) : Same w v S := by
    apply far ha wf vf ∅
    · intro x hx _ y hy _ e
      exact (vo y (by simp [hy]) x (by simp [hx])).mpr
        (back x y ((ord x (by simp [hx]) y (by simp [hy])).mp e))
    intro x hx
    rw [vr x hx,card_empty]
    have := rankw x hx
    omega
  exact ((ap.trans mp.symm).trans (paired mf mo (fun x hx => (mr x hx).ge))).trans
    (paired bf h.1 (by intro x hx; rw [h.2 x hx]; omega)).symm

lemma constant (sc : 4 ≤ S.card) (ha : Anti F (n-S.card)) (full : ULay.Full F S) :
    ∃ w, ∀ a ∈ F, Same a w S := by
  choose f hf model using fun p : Word n => block full p S.card le_rfl
  have all (p : Word n) : Same (f p) (f 1) S := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact Same.refl _ _
    | swap_mul p x y _ ih =>
      obtain ⟨q,hq⟩ := UChart.realizing (fun x => n-pos p x)
      obtain ⟨v,vf,vo,vr⟩ := block full q 0 (by omega)
      have pair (u : Word n) (keep : ∀ z ∉ ({x,y} : Pool n), pos u z = pos p z) :
          Same (f u) v S := by
        apply far ha (hf u) vf {x,y}
        · intro i si ie j sj je e
          apply (vo j (by simp [sj]) i (by simp [si])).mpr
          have ord := ((model u).1 i (by simp [si]) j (by simp [sj])).mp e
          rw [keep i ie,keep j je] at ord
          have jp : pos p j < n := (p.symm j).isLt
          exact hq _ _ (by omega)
        intro i si
        have c := card_insert_le x ({y} : Pool n)
        rw [card_singleton] at c
        rw [(model u).2 i si,vr i si]
        omega
      have ps := pair p (by intros; rfl)
      have ss := pair (Equiv.swap x y * p) (by
        intro z hz
        simp only [mem_insert,mem_singleton,not_or] at hz
        change ((Equiv.swap x y * p)⁻¹ z).val = (p⁻¹ z).val
        simp [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hz.1 hz.2])
      exact (ss.trans ps.symm).trans ih
  exact ⟨f 1,fun a af => (front sc ha full af (hf a) (model a)).trans (all a)⟩

end UAllMarks

open UBound Finset

theorem ulam_full_layout_rigidity {n : ℕ} (S : Pool n) (sc : 3 ≤ S.card)
    (F : Fam n) (ha : Anti F (n-S.card))
    (full : ∀ p : Word n, ∃ q ∈ F, ∀ x ∉ S, pos p x = pos q x) :
    ∃ w : Word n, F = cylinder w (univ \ S) := by
  by_cases eq : S.card = 3
  · have sn : S.card ≤ n := by simpa using card_le_univ S
    rw [eq] at ha
    exact ulam_layout_rigidity (by omega) S eq F ha full
  obtain ⟨w,h⟩ := UAllMarks.constant (S:=S) (by omega) ha full
  have undo : univ \ (univ \ S) = S := by ext; simp
  refine ⟨w,?_⟩
  ext p
  rw [mem_cylinder,undo]
  refine ⟨h p,?_⟩
  intro hp
  obtain ⟨q,hq,fix⟩ := full p
  rw [fill p q (univ \ S) (by rw [undo]; exact hp.trans (h q hq).symm)
    (fun x hx => fix x (mem_sdiff.mp hx).2)]
  exact hq
