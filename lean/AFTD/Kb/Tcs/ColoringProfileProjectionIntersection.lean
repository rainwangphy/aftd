import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_intersection

Topic: information   Node: cd1b909c5ee5

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. In the reversed case use the budget from the upper contact after inserting R. Before rounding away the two demotion bounds for S, keep the quadratic residual at its actual intersection with T. Scale back from r using the upper bound on the intermediate budget. Completing a square excludes every grid load above j+z, and the sign of the slope excludes loads below j. Rational checks in experiment 91667.

Let F be a finite set of rows on Fin n with ColoringProjection.Budget z F E at z>0. Append R,S,T, and let r<z satisfy IsGraphIndepRadius for the resulting covered graph. Write s,t,u for the respective cardinalities of R,S,T times z. Assume s≤t≤u<1. Suppose E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l) for all nonnegative integer multiples l,k of z with l≤k, l≤s, k≤t and k≤u. Let j be a nonnegative integer multiple of z with j+z≤s. Write x=1−s+j,y=1−t+j,w=1−u+j. If 1−z<y+w<1, x+yw<1−z, and 1<x+z+(y+z)(w+z), then z times the cardinality of T∩S equals j or j+z.
-/

namespace ColoringLoads
open Finset ColoringHigh ColoringProjection
noncomputable section

lemma residual {z s k L E x y H C Y : ℝ}
    (zp : 0 < z) (ks : k ≤ s) (large : s+L ≤ 1)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (paid : H+x+y ≤ E)
    (demoteD : C ≤ (1-z)*(E-H-y)) (demoteO : C ≤ (1-z)*(E-H-x))
    (pos : 0 < 1-(s-k+x))
    (step : (1-(s-k+x))*Y = H+k*(s-k+x)+(1-(s-k+x))*y+C)
    (fail : L < Y) :
    ∃ m : ℝ, 0 ≤ m ∧ (1-s+k)*(L+k)-k < E+(2*k-s+L-z)*m-m^2 := by
  let m := min x y
  have mn : 0 ≤ m := le_min xn yn
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := min_le_right _ _
  have ce : C ≤ (1-z)*(E-H-x-y+m) := by
    rcases le_total x y with h|h
    · unfold m
      rw [min_eq_left h,show E-H-x-y+x = E-H-y by ring]
      exact demoteD
    unfold m
    rw [min_eq_right h,sub_add_cancel]
    exact demoteO
  have ca : C ≤ E-H-x-y+(1-z)*m := by
    linarith only [ce,mul_nonneg zp.le (sub_nonneg.mpr paid)]
  have ab : 0 ≤ 1-k-L := by linarith only [ks,large]
  have xy : m^2 ≤ x*y := by rw [sq]; exact mul_le_mul mx my mn xn
  refine ⟨m,mn,?_⟩
  linarith only [step,ca,xy,mul_le_mul_of_nonneg_left mx ab,
    mul_le_mul_of_nonneg_left my (sub_nonneg.mpr ks),mul_lt_mul_of_pos_left fail pos]

set_option maxHeartbeats 1500000 in
lemma observe {n : ℕ} {F : Finset (Finset (Fin n))} {S T : Finset (Fin n)}
    {z E L : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert T (insert S F))) z)
    (zl : z < 1) (bd : Budget z F E) (small : E < 1-(S.card:ℝ)*z)
    (large : (S.card:ℝ)*z+L ≤ 1) (target : L < 1-(T.card:ℝ)*z) :
    let s := (S.card:ℝ)*z
    let k := ((T ∩ S).card:ℝ)*z
    ∃ m : ℝ, 0 ≤ m ∧ (1-s+k)*(L+k)-k < E+(2*k-s+L-z)*m-m^2 := by
  have zp := hr.1
  obtain ⟨W,_,hW⟩ := coloring_profile_indep_recurrence F z
  obtain ⟨V,_,hV⟩ := coloring_profile_indep_recurrence (insert S F) z
  obtain ⟨U,evU,hU⟩ := coloring_profile_indep_recurrence (insert T (insert S F)) z
  have r : Rec F z W := hW
  have r' : Rec (insert S F) z V := hV
  have r'' : Rec (insert T (insert S F)) z U := hU
  have ok := safe_budget zp zl bd W r
  have pos (A) := (ok A).1
  have allV (A : Finset (Fin n)) : 0 < V A := by
    rw [eval_row r r' pos]
    apply mul_pos _ (pos _)
    have ch := (toQueries zp (safe_budget zp zl bd) univ W r).2 (A \ S) (A ∩ S)
      (by simp [disjoint_left]; tauto) (subset_univ _)
    have ct := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (inter_subset_right (s₁ := A) (s₂ := S)))) zp.le
    linarith only [ch,ct,small]
  have eq := eval_row r' r'' allV univ
  rw [evU,hr.2.1,univ_inter] at eq
  have tight := (mul_eq_zero.mp eq.symm).resolve_right (allV _).ne'
  let G := univ \ T
  let B := G \ S
  let Q := univ \ G
  let I := Q ∩ S
  let O := Q \ S
  let D := G ∩ S
  have qt : Q = T := by ext; simp [Q,G]
  obtain ⟨gd,go,gi,doo,di,io,full,card⟩ := partitions G S
  change Disjoint B D at gd
  change Disjoint B O at go
  change Disjoint B I at gi
  change Disjoint D O at doo
  change Disjoint D I at di
  change Disjoint I O at io
  change univ \ B = I ∪ D ∪ O at full
  change I.card + D.card = S.card at card
  have mm := projected zp zl r ok gd doo di io full
  have nn := projected zp zl r ok go doo.symm io.symm di.symm
    (by rw [full,union_right_comm])
  rw [cross_reverse] at nn
  have paid := (ok B).2
  have sep : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  rw [full,split_charge sep,split_charge di.symm] at paid
  have cut : (I.card:ℝ)*z + (D.card:ℝ)*z = (S.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have xn := nonneg_charge zp r pos B D
  have yn := nonneg_charge zp r pos B O
  have hn := nonneg_charge zp r pos B I
  have ip : 0 ≤ (I.card:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) zp.le
  have dp : 0 ≤ (D.card:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) zp.le
  have fail : L < charge (insert S F) V z G Q := by
    rw [qt]
    unfold G
    linarith only [tight,target]
  have sub : (S.card:ℝ)*z - (I.card:ℝ)*z = (D.card:ℝ)*z := by linarith only [cut]
  have rem : 0 < 1-((S.card:ℝ)*z-(I.card:ℝ)*z+charge F W z B D) := by
    linarith only [paid,ip,small,hn,yn]
  have out := residual zp (show (I.card:ℝ)*z ≤ (S.card:ℝ)*z by linarith only [cut,dp])
    large xn yn paid mm nn rem (by rw [sub]; exact eval_queries r r' pos G (allV G)) fail
  unfold I at out
  rw [qt] at out
  exact out
end
end ColoringLoads

namespace ColoringLoads
open Finset ColoringHigh ColoringProjection
noncomputable section

lemma trial {n : ℕ} {F : Finset (Finset (Fin n))} {S T : Finset (Fin n)}
    {z E L r : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert T (insert S F))) r)
    (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) (sm : r < z)
    (small : E < 1-(S.card:ℝ)*z)
    (large : (S.card:ℝ)*z+L ≤ 1) (target : L ≤ 1-(T.card:ℝ)*z) (el : E ≤ L) :
    let s := (S.card:ℝ)*z
    let k := ((T ∩ S).card:ℝ)*z
    ∃ m : ℝ, 0 ≤ m ∧ (1-s+k)*(L+k)-k < E+(2*k-s+L-z)*m-m^2 := by
  intro s k
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr sm
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have b := (shrink zp bd qp qb.le).2
  rw [eq] at b
  have small' : q*E < 1-(S.card:ℝ)*r := by
    rw [← eq]
    linarith only [mul_lt_mul_of_pos_left small qp,qb]
  have large' : (S.card:ℝ)*r+q*L ≤ 1 := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left large qp.le,qb]
  have target' : q*L < 1-(T.card:ℝ)*r := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left target qp.le,qb]
  obtain ⟨a,an,ha⟩ := observe hr (sm.trans zl) b small' large' target'
  let m := a/q
  have mq : q*m = a := mul_div_cancel₀ _ qp.ne'
  refine ⟨m,div_nonneg an qp.le,?_⟩
  apply (mul_lt_mul_iff_right₀ (mul_pos qp qp)).mp
  rw [← mq,← eq] at ha
  unfold s k
  linarith only [ha,mul_le_mul_of_nonneg_left el (mul_nonneg qp.le (sub_nonneg.mpr qb.le))]

lemma apart {z l k : ℝ} (zp : 0 < z) (gl : grid z l) (gk : grid z k) (kl : k < l) :
    k+z ≤ l := by
  obtain ⟨m,rfl⟩ := gl
  obtain ⟨n,rfl⟩ := gk
  have mn : (n:ℝ) < m := (mul_lt_mul_iff_left₀ zp).mp kl
  have h : n < m := by exact_mod_cast mn
  have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from h)
  linarith only [mul_le_mul_of_nonneg_right h' zp.le]

lemma near {z j k g m : ℝ} (zp : 0 < z) (gj : grid z j) (gk : grid z k)
    (gp : 0 < g) (gz : g < z) (mn : 0 ≤ m)
    (gap : (k-j-z)*(k-j+g) < (2*(k-j-z)+g)*m-m^2) :
    k = j ∨ k = j+z := by
  rcases lt_trichotomy k j with h|h|h
  · have d := apart zp gj gk h
    have pm : 0 ≤ (k-j-z)*(k-j+g) := mul_nonneg_of_nonpos_of_nonpos
      (by linarith only [h,zp]) (by linarith only [d,gz])
    linarith only [gap,pm,sq_nonneg m,
      mul_nonpos_of_nonpos_of_nonneg (show 2*(k-j-z)+g ≤ 0 by linarith only [h,gz,zp]) mn]
  · exact Or.inl h
  have d := apart zp gk gj h
  rcases d.eq_or_lt with hk|hk
  · exact Or.inr hk.symm
  have d' := apart zp gk (gj.add (show grid z z from ⟨1,by simp⟩)) hk
  have a := mul_le_mul_of_nonneg_right (show z ≤ k-j-z by linarith only [d']) zp.le
  have b := mul_self_le_mul_self gp.le gz.le
  linarith only [a,b,gap,sq_nonneg (2*(k-j-z)+g-2*m),sq_nonneg z]
end
end ColoringLoads

namespace ColoringLoads
open Finset ColoringHigh ColoringProjection
noncomputable section
lemma first {z s t u E j : ℝ} {n : ℕ} (zp : 0 < z) (sn : s = (n:ℝ)*z)
    (st : s ≤ t) (tu : t ≤ u) (ul : u < 1) (test : tests z E s t u)
    (gj : grid z j) (js : j+z ≤ s)
    (low : 1-s+j+(1-t+j)*(1-u+j) < 1-z)
    (high : 1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)))
    (gp : 1-z < (1-t+j)+(1-u+j)) (gz : (1-t+j)+(1-u+j) < 1) :
    let B := (1-t+(j+z))*(1-u+(j+z))-(j+z)
    Allows z E B n ∧ B ≤ 1-u ∧ B < 1-t := by
  intro B
  have jn := gj.nonneg zp
  have gk := gj.add (show grid z z from ⟨1,by simp⟩)
  have kt := js.trans st
  have ku := kt.trans tu
  have bl : B ≤ 1-u := by
    unfold B
    linarith only [mul_nonneg (sub_nonneg.mpr kt)
      (show 0 ≤ 1-u+(j+z) by linarith only [ul,jn,zp])]
  have bt : B < 1-t := by
    unfold B
    have nz : j+z < u := by
      by_contra! bad
      have sl : 1-s+j = 1-z := by linarith only [js,st,tu,bad]
      linarith only [sl,low,mul_nonneg (show 0 ≤ 1-t+j by linarith only [tu,ul,jn])
        (show 0 ≤ 1-u+j by linarith only [ul,jn])]
    linarith only [mul_pos (sub_pos.mpr nz) (show 0 < 1-t+(j+z) by linarith only [tu,ul,jn,zp])]
  refine ⟨⟨?_,?_,?_,?_⟩,bl,bt⟩
  · linarith only [sn,st,tu,ul]
  · linarith only [sn,st,bt]
  · unfold B
    linarith only [sn,low,jn,zp,mul_neg_of_pos_of_neg zp (sub_neg.mpr gz),
      mul_nonneg zp.le (show 0 ≤ 1-z by linarith only [js,st,tu,ul,jn])]
  intro i hi
  let l := (i:ℝ)*z
  have gl : grid z l := ⟨i,rfl⟩
  have ls : l ≤ s := by rw [sn]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zp.le
  change E ≤ (1-(n:ℝ)*z+l)*B-l*((n:ℝ)*z-l)
  rw [← sn]
  rcases le_or_gt l j with h|h
  · have cmp := test l j gl gj h ls (by linarith only [kt,zp]) (by linarith only [ku,zp])
    unfold chain at cmp
    have pp : 0 ≤ 1-s+l := by linarith only [gl.nonneg zp,st,tu,ul]
    have le : (1-t+j)*(1-u+j)-j ≤ B := by
      unfold B
      linarith only [mul_lt_mul_of_pos_left gp zp]
    linarith only [cmp,mul_le_mul_of_nonneg_left le pp]
  have cmp := test (j+z) (j+z) gk gk le_rfl js kt ku
  unfold chain at cmp
  have order := apart zp gl gj h
  have nonneg : 0 ≤ 1-s+l+B+(j+z)-1 := by
    unfold B
    linarith only [order,high]
  unfold B at nonneg ⊢
  linarith only [cmp,mul_nonneg (sub_nonneg.mpr order) nonneg]

end
end ColoringLoads

open Finset ColoringHigh ColoringProjection in
theorem coloring_profile_projection_intersection {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r j : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (sm : r < z) (gj : grid z j) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    let k := ((T ∩ S).card:ℝ)*z
    s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    j+z ≤ s → 1-z < (1-t+j)+(1-u+j) → (1-t+j)+(1-u+j) < 1 →
    1-s+j+(1-t+j)*(1-u+j) < 1-z →
    1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) →
    k = j ∨ k = j+z := by
  intro s t u k st tu ul test js gp gz low high
  have zl : z < 1 := by linarith only [gj.nonneg zp,js,st,tu,ul]
  obtain ⟨al,bl,bt⟩ := ColoringLoads.first zp (show s = (R.card:ℝ)*z from rfl)
    st tu ul test gj js low high gp gz
  have cap : t+(1-u) ≤ 1 := by linarith only [tu]
  obtain ⟨m,mn,h⟩ := ColoringLoads.trial hr zp zl (Budget.add bd al) sm bt cap le_rfl bl
  let g := (1-t+j)+(1-u+j)+z-1
  have g1 : 0 < g := by unfold g; linarith only [gp]
  have g2 : g < z := by unfold g; linarith only [gz]
  apply ColoringLoads.near zp gj (show grid z k from ⟨_,rfl⟩) g1 g2 mn
  unfold g k t u
  linarith only [h]
