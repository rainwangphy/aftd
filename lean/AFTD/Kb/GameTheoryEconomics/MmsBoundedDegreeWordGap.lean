import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCrossIntersectionReveal
import AFTD.Kb.GameTheoryEconomics.MmsForbiddenLightReveal

/-!
# mms_bounded_degree_word_gap

Topic: fair_division   Node: 508c43d3b67a

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

There are r ≤ q+1 coordinates and q ≥ 100 symbols. A label specifies a coordinate and a symbol. R is a symmetric set of forbidden pairs of labels on different coordinates, listed in both orders. Every label has at most D forbidden partners. Let V consist of all words avoiding all pairs in R. Assume 1000D ≤ q and 8(D+1) log(q+1) ≤ q, with natural log. Assume also 20000000 log²(100q) ≤ q. If F is a subfamily of V in which any two words agree somewhere, including identical pairs, and for every coordinate and symbol some word of F differs there from that symbol, then 100q |F| ≤ 99 |V|.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MmsReveal
noncomputable section
open Finset Real

variable {q : ℕ} {r : Type} [Fintype r] [DecidableEq r]

lemma survival (hq : 100 ≤ q) {k : ℕ} (hk : k ≤ q+1)
    {c : ℕ} (hc : c ≤ 4) :
    (1:ℝ) / 3^(c+1) ≤ (1 - (c:ℝ)/q)^k := by
  have big : (100:ℝ) ≤ q := by exact_mod_cast hq
  have len : (k:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hk
  have val : (c:ℝ) ≤ 4 := by exact_mod_cast hc
  have pq : (0:ℝ) < q := by linarith
  have ok : 0 < 1 - (c:ℝ)/q := sub_pos.mpr ((div_lt_one pq).mpr (by linarith))
  have d : 0 < (q:ℝ)-c := by linarith
  have a : -(c:ℝ)/((q:ℝ)-c) ≤ Real.log (1 - (c:ℝ)/q) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos ok)
    exact le_of_eq (by field_simp; ring)
  have b : -((c:ℝ)+1) ≤ (k:ℝ) * (-(c:ℝ)/((q:ℝ)-c)) := by
    field_simp
    nlinarith only [big,val,mul_le_mul_of_nonneg_right len (Nat.cast_nonneg (α:=ℝ) c),
      mul_le_mul_of_nonneg_left val (Nat.cast_nonneg (α:=ℝ) c)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_one,
    Nat.cast_add,Nat.cast_one]
  have z : (1:ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  exact le_trans (show 0 - ((c:ℝ)+1)*Real.log 3 ≤ -((c:ℝ)+1) by
    nlinarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) c)])
    (b.trans (mul_le_mul_of_nonneg_left a (by positivity)))

def Light (Q : Finset (r) → Words q r → Prop) : Prop :=
  ∀ S G, Q S G → S.Nonempty → G.Nonempty →
    ∃ i ∈ S, ∀ a, wt (slice G i a) ≤ 2/(q:ℝ) * wt G ∧ Q (S.erase i) (slice G i a)

lemma excluded (hq : 100 ≤ q) {Q : Finset (r) → Words q r → Prop}
    (law : Light Q) (x : Word q r)
    (S : Finset (r)) (G : Words q r) (root : Q S G) :
    (1 - 2/(q:ℝ))^S.card * wt G ≤ wt (G.filter fun y => ∀ i ∈ S, y i ≠ x i) := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    rcases G.eq_empty_or_nonempty with e|e
    · simp [wt,e]
    obtain ⟨i,hi,split⟩ := law S G root h e
    let W := G.filter fun y => ∀ j ∈ S, y j ≠ x j
    let t := (1 - 2/(q:ℝ))^(S.erase i).card
    have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have big : (100:ℝ) ≤ q := by exact_mod_cast hq
    have nt : 0 ≤ t := pow_nonneg (sub_nonneg.mpr ((div_le_one pos).mpr (by linarith))) _
    have f (a : Fin q) :
        t * (wt (slice G i a) - (if a=x i then wt (slice G i a) else 0)) ≤
          wt (slice W i a) := by
      by_cases aeq : a = x i
      · rw [if_pos aeq,sub_self,mul_zero]
        exact nonneg _
      rw [if_neg aeq,sub_zero]
      refine (ih _ (erase_ssubset hi) (slice G i a) (split a).2).trans ?_
      unfold wt
      apply Nat.cast_le.mpr
      apply card_le_card
      intro y hy
      obtain ⟨m,u⟩ := mem_filter.mp hy
      obtain ⟨v,b⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨v,?_⟩,b⟩
      intro j hj
      by_cases ji : j=i
      · subst j
        rw [b]; exact aeq
      exact u j (mem_erase.mpr ⟨ji,hj⟩)
    have all := sum_le_sum (s := univ) fun a _ => f a
    rw [←mul_sum,sum_sub_distrib,split_sum,sum_ite_eq',if_pos (mem_univ _),split_sum] at all
    rw [←card_erase_add_one hi,pow_succ]
    apply le_trans _ all
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nt
    linarith only [(split (x i)).1]

lemma control (hq : 100 ≤ q) (hr : Fintype.card r ≤ q+1)
    {Q : Finset (r) → Words q r → Prop} (law : Light Q)
    (F G H : Words q r) (root : Q univ G) (sub : F ⊆ G)
    (pf : 0 < wt F) (large : wt G ≤ 100*q*wt F)
    (cross : ∀ x ∈ F, ∀ y ∈ H, ∃ i, x i = y i)
    (b : ℝ) (hb : 0 ≤ b)
    (lim : ∀ i, ∀ x ∈ F, wt (slice H i (x i)) ≤ b) :
    wt H ≤ 2000 * b * Real.log (100*q) := by
  have big : (100:ℝ) ≤ q := by exact_mod_cast hq
  have pq : (0:ℝ) < q := by linarith
  have h := expose (p:=2/(q:ℝ)) (by positivity) (by field_simp;linarith) hb Q law
    univ F G H root sub (fun x hx y hy => by simpa using cross x hx y hy)
    (fun i _ => lim i)
  rw [card_univ,show (2:ℝ)*(2/q)=4/q by ring] at h
  have z : (1:ℝ)/243 ≤ (1-4/(q:ℝ))^(Fintype.card r) := by
    have e := survival hq hr (c:=4) le_rfl
    norm_num at e
    exact e
  have pg : 0 < wt G := pf.trans_le (by unfold wt; exact_mod_cast card_le_card sub)
  have c := Real.log_le_log pg large
  rw [Real.log_mul (by positivity) pf.ne'] at c
  have lg : 0 ≤ Real.log (100*(q:ℝ)) := Real.log_nonneg (by linarith)
  have up := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show Real.log (wt G)-Real.log (wt F) ≤ Real.log (100*(q:ℝ))
      by linarith only [c]) pf.le) (by positivity))
  have d := (mul_le_mul_of_nonneg_right z (mul_nonneg pf.le (nonneg H))).trans up
  apply le_of_mul_le_mul_left _ pf
  linarith only [d,mul_nonneg (mul_nonneg pf.le hb) lg]


lemma word_limit (hq : 100 ≤ q) (hr : Fintype.card r ≤ q+1)
    (scale : 20000000*(Real.log (100*(q:ℝ)))^2 ≤ q)
    {Q : Finset (r) → Words q r → Prop} (law : Light Q)
    (F G : Words q r) (root : Q univ G) (sub : F ⊆ G)
    (child : ∀ i a, Q (univ.erase i) (slice G i a))
    (one : ∀ i a, wt (slice G i a) ≤ (101/100)/(q:ℝ) * wt G)
    (two : ∀ i a j b, j ≠ i → wt (slice (slice G i a) j b) ≤ 4/(q:ℝ)^2 * wt G)
    (hit : ∀ x ∈ F, ∀ y ∈ F, ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x ∈ F, x i ≠ a) :
    100 * (q:ℝ) * wt F ≤ 99 * wt G := by
  have big : (100:ℝ) ≤ q := by exact_mod_cast hq
  have pq : (0:ℝ) < q := by linarith
  by_contra! h
  have pf : 0 < wt F := by
    by_contra! e
    linarith only [h,nonneg G,mul_nonpos_of_nonneg_of_nonpos pq.le e]
  have pg := pf.trans_le (show wt F ≤ wt G by unfold wt; exact_mod_cast card_le_card sub)
  have c : wt G ≤ 100*q*wt F := by linarith
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by unfold wt at pf; exact_mod_cast pf)
  obtain ⟨j,_⟩ := hit _ hx _ hx
  obtain ⟨⟨i,a⟩,_,best⟩ := exists_max_image (univ : Finset (r × Fin q))
    (fun z => wt (slice F z.1 z.2)) ⟨(j,x j),mem_univ _⟩
  let A := slice F i a
  let B := avoid F i a
  let L := Real.log (100*(q:ℝ))
  have h1 : wt F ≤ 2000 * wt A * L :=
    control hq hr law F G F root sub pf c hit _ (nonneg _) (fun k y _ => best (k,y k) (mem_univ _))
  have avoided : wt A ≤ 26/27 * wt (slice G i a) := by
    obtain ⟨w,hw,ne⟩ := weak i a
    let T := (slice G i a).filter fun y => ∀ k ∈ univ.erase i, y k ≠ w k
    have d : Disjoint A T := by
      apply disjoint_left.mpr
      intro y hy yt
      obtain ⟨k,e⟩ := hit _ (mem_filter.mp hy).1 w hw
      have ki : k ≠ i := by
        rintro rfl
        exact ne (e.symm.trans (mem_filter.mp hy).2)
      exact (mem_filter.mp yt).2 k (mem_erase.mpr ⟨ki,mem_univ _⟩) e
    have inc : A ∪ T ⊆ slice G i a := by
      apply union_subset _ (filter_subset _ _)
      exact fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have u : wt A + wt T ≤ wt (slice G i a) := by
      unfold wt
      have r := card_le_card inc
      rw [card_union_of_disjoint d] at r
      exact_mod_cast r
    have low : (1:ℝ)/27 ≤ (1-2/(q:ℝ))^(univ.erase i).card := by
      have k := (card_le_univ (univ.erase i))
      have z := survival hq (k.trans hr) (c:=2) (by decide)
      norm_num at z
      simpa using z
    have rem := (mul_le_mul_of_nonneg_right low (nonneg (slice G i a))).trans
      (excluded hq law w _ _ (child i a))
    change _ ≤ wt T at rem
    linarith only [u,rem]
  have cap := avoided.trans (mul_le_mul_of_nonneg_left (one i a) (by norm_num))
  have lower : wt G ≤ 100*q*wt B := by
    have z : (q:ℝ)*wt A ≤ 98/100*wt G := by
      apply (mul_le_mul_of_nonneg_left cap pq.le).trans
      field_simp
      linarith only [pg]
    unfold B
    rw [split_one]
    change _ ≤ 100*(q:ℝ)*(wt F - wt A)
    linarith only [h,z]
  have posB : 0 < wt B := by
    by_contra! e
    linarith only [lower,pg,mul_nonpos_of_nonneg_of_nonpos pq.le e]
  have lim (k) (y) (hy : y ∈ B) :
      wt (slice A k (y k)) ≤ 4/(q:ℝ)^2 * wt G := by
    by_cases ki : k=i
    · subst k
      have e : slice A i (y i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        obtain ⟨m,v⟩ := mem_filter.mp hu
        exact (mem_filter.mp hy).2 (v.symm.trans (mem_filter.mp m).2)
      rw [e,show wt (∅ : Words q r) = 0 by simp [wt]]
      positivity
    refine le_trans ?_ (two i a k (y k) ki)
    unfold wt
    apply Nat.cast_le.mpr
    exact card_le_card (fun _ hu => mem_filter.mpr
      ⟨mem_filter.mpr ⟨sub (mem_filter.mp (mem_filter.mp hu).1).1,
        (mem_filter.mp (mem_filter.mp hu).1).2⟩,(mem_filter.mp hu).2⟩)
  have h2 : wt A ≤ 2000 * (4/(q:ℝ)^2 * wt G) * L :=
    control hq hr law B G A root ((filter_subset _ _).trans sub) posB lower
      (fun _ u _ v => hit _ (mem_filter.mp u).1 _ (mem_filter.mp v).1)
      _ (by positivity) lim
  have ll : 0 ≤ L := Real.log_nonneg (by linarith)
  have up := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2000)) ll)
  have exact' : (q:ℝ)^2 * wt F ≤ 16000000*L^2*wt G := by
    field_simp at up
    linarith only [up]
  change 20000000*L^2 ≤ (q:ℝ) at scale
  linarith only [exact',mul_le_mul_of_nonneg_right scale pg.le,
    mul_lt_mul_of_pos_right h pq,mul_pos pq pg]

end
end MmsReveal

theorem mms_bounded_degree_word_gap (q r D : ℕ) (hq : 100 ≤ q) (hr : r ≤ q+1)
    (scale : 20000000*(Real.log (100*(q:ℝ)))^2 ≤ q)
    (deg : 1000*D ≤ q) (size : 8*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    (R : Finset ((Fin r × Fin q) × (Fin r × Fin q)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (V F : Finset (Fin r → Fin q)) (valid : ∀ x, x ∈ V ↔ ∀ i j, ((i,x i),(j,x j)) ∉ R)
    (sub : F ⊆ V)
    (hit : ∀ x ∈ F, ∀ y ∈ F, ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x ∈ F, x i ≠ a) :
    100*q*F.card ≤ 99*V.card := by
  obtain ⟨Q,root,child,law,first,second⟩ :=
    mms_forbidden_light_reveal r q D hq hr deg size R sep sym bound V valid
  have h := MmsReveal.word_limit hq (by simpa using hr) scale (Q:=Q) law F V root sub child first second hit weak
  unfold MmsReveal.wt at h
  exact_mod_cast h
