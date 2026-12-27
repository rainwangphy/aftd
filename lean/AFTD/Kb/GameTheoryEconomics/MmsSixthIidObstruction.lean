import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSixthIidAuction
import AFTD.Kb.GameTheoryEconomics.MmsSixthSharedObstruction
import AFTD.Kb.GameTheoryEconomics.MmsSeventhAuction
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSixthSharedComparison
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation

/-!
# mms_sixth_iid_obstruction

Topic: fair_division   Node: 83bec5cddb7c

Provenance: original. Related work: OP-4106, IN-3050. Direction 3 of the subadditive_one_sixth_mms campaign. Uses the AFTD charge auction of mms_seventh_auction. The once-hit row comes from mms_sixth_shared_obstruction. Experiment 84264.

For any positive natural number n and real c with 19n ≤ 20c, there exist a finite type α of goods with decidable equality, a monotone winning predicate W on finite subsets of α and a finite set C of 2n pairwise disjoint finite subsets of α. Every pair {x,y} loses, including when x=y. For every class E in C and every list f of five finite sets of goods, if every f(j) loses under W then some x in E lies in none of them. The picking tariff profile type MmsVII.Profile n W C is nonempty. For these same goods, W and C, there exists a real δ > 0 such that for every real l with 0 < l < δ there exists a natural M₀ such that for every natural M ≥ M₀ there exist a finite outcome type ι, probabilities q on ι with all masses nonnegative and summing to one, and rival vectors Y assigning each outcome a bid in Fin (M+1) on each good. For every picking tariff profile p of type MmsVII.Profile n W C let F be its bundle charge MmsVII.charge W C p.q p.p. Both conclusions hold for this same law and every such p. First, for every response vector x with entries in Fin (M+2), the q-weighted mean over outcomes a of MmsSeventhAuction.payment F l c x (Y a) strictly exceeds 1 + l c |α| + l. This payment adds l c times total response bids to the charge on strictly won goods and subtracts l times the total rival bid. Second, MmsIid.Offer F l c q Y is false, meaning that no finite mixture of targets and independent sample counts meets the unit score bound.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace MmsIidBarrier
open Finset MmsSixthSharedTrials MmsBids MmsSeventhAuction
open scoped Classical
noncomputable section
variable {n L M V : ℕ}
abbrev Goods (n L : ℕ) := G (2*n) 5 L
abbrev Row (n L : ℕ) := Prof n (2*n) 5 L

-- On one tenth of the draws all tags have the same positive price.
-- At that level exactly one index of blue pairs is expensive.
def blue (j : Fin L) (e : Goods n L) : Prop :=
  ∃ b w, e = (e.1,Sum.inr (b,true,j,w))

def ask (V : ℕ) (j : Fin L) (e : Goods n L) : ℕ :=
  if e ∈ tags (2*n) 5 L then (j.val+1)*V else if blue j e then V else 0

def active (cap : L*V ≤ M) (j : Fin L) (e : Goods n L) : Fin (M+1) :=
  ⟨ask V j e, by
    have a : (j.val + 1)*V ≤ L*V := Nat.mul_le_mul_right V j.isLt
    have b : V ≤ L*V := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt j.isLt)
    unfold ask
    split_ifs <;> omega⟩

def draw (cap : L*V ≤ M) : Option (Fin L) → Goods n L → Fin (M+1)
  | none => fun _ => 0
  | some j => active cap j

def prob : Option (Fin L) → ℝ
  | none => 9/10
  | some _ => 1/(10*L)

lemma prob_zero (a : Option (Fin L)) : 0 ≤ prob a := by
  cases a <;> simp only [prob] <;> positivity

lemma prob_sum (h : 0 < L) : ∑ a : Option (Fin L), prob a = 1 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast h
  rw [Fintype.sum_option]
  simp only [prob,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma high (p : Row n L) (hn : 0 < n) : 25 ≤ 1 / p.q := by
  have agg : (5:ℝ)*60*(∑ E ∈ rows (2*n) 5 L, p.rate false E) ≤ ((2*n:ℕ):ℝ)*6 := by
    rw [mul_sum]
    have unit (E) (he : E ∈ rows (2*n) 5 L) : (5:ℝ)*60*p.rate false E ≤ 6 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      simpa using tariff i 5 false (.inl rfl) (.inr ⟨rfl,rfl⟩) (p.tariff false _ he)
    simpa only [sum_const,nsmul_eq_mul,rowcard] using sum_le_sum unit
  have clip : (n:ℝ)*p.q ≤ ∑ E ∈ rows (2*n) 5 L, p.rate false E := by
    rw [← p.qsum]
    exact sum_le_sum fun _ _ => min_le_left _ _
  rw [le_div_iff₀ p.pos]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  push_cast at agg
  linarith only [agg,clip]

-- A coordinate priced at b can defeat at most b/V levels.
def hits (V b : ℕ) (j : Fin L) (e : Goods n L) : Prop :=
  0 < ask V j e ∧ ask V j e ≤ b

lemma capacity (hV : 0 < V) (b : ℕ) (e : Goods n L) :
    (∑ j : Fin L, if hits V b j e then (V:ℝ) else 0) ≤ b := by
  let A : Finset (Fin L) := univ.filter fun j => hits V b j e
  suffices A.card*V ≤ b by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact_mod_cast this
  by_cases he : e ∈ tags (2*n) 5 L
  · have ct : A.card ≤ (range (b/V)).card := by
      refine card_le_card_of_injOn Fin.val (fun j hj => mem_range.mpr ?_) Fin.val_injective.injOn
      have t := ((mem_filter.mp hj).2).2
      rw [ask,if_pos he] at t
      exact (Nat.le_div_iff_mul_le hV).mpr t
    rw [card_range] at ct
    exact (Nat.le_div_iff_mul_le hV).mp ct
  have hit (j : Fin L) (hj : j ∈ A) : blue j e ∧ V ≤ b := by
    obtain ⟨a,d⟩ := (mem_filter.mp hj).2
    simp only [ask, if_neg he] at a d
    split_ifs at a d with g
    · exact ⟨g,d⟩
    exact False.elim (lt_irrefl _ a)
  rcases A.eq_empty_or_nonempty with z | ⟨j,hj⟩
  · simp [z]
  have only : A ⊆ {j} := by
    intro k hk
    obtain ⟨u,w,a⟩ := (hit k hk).1
    obtain ⟨t,v,d⟩ := (hit j hj).1
    have eq := a.symm.trans d
    simp at eq
    exact mem_singleton.mpr (by tauto)
  have a := card_le_card only
  rw [card_singleton] at a
  exact (Nat.mul_le_mul_right V a).trans (by simpa using (hit j hj).2)

lemma per_level (p : Row n L) (hn : 0 < n) (hV : 0 < V) (cap : L*V ≤ M)
    (x : Goods n L → Fin (M+2)) (j : Fin L) :
    25*(V:ℝ) ≤ V*fee p (won x (active cap j)) +
      25*∑ e, if hits V (x e).val j e then (V:ℝ) else 0 := by
  let U := won x (active cap j)
  by_cases h : ∃ e, hits V (x e).val j e
  · obtain ⟨e,he⟩ := h
    have a : (V:ℝ) ≤ ∑ z, if hits V (x z).val j z then (V:ℝ) else 0 := by
      refine le_trans ?_ (single_le_sum (f:=fun z => if hits V (x z).val j z then (V:ℝ) else 0)
        (fun _ _ => by split <;> positivity) (mem_univ e))
      rw [if_pos he]
    have b : 0 ≤ fee p U := MmsVII.charge_ge p.pos p.le _ _ _
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) b) (by gcongr)
  push Not at h
  have free (e) (he : e ∈ U) : ask V j e = 0 := by
    have a : ask V j e < (x e).val := (mem_filter.mp he).2
    exact Nat.eq_zero_of_not_pos fun b => h e ⟨b,a.le⟩
  have z : (U ∩ tags (2*n) 5 L).card = 0 := by
    apply ztag
    intro e he t
    simpa [ask,t,hV.ne'] using free e he
  have miss (i : Fin (2*n)) : hole i U := by
    refine ⟨j,fun b w he => ?_⟩
    have t : blue j ((i,Sum.inr (b,true,j,w)) : Goods n L) := ⟨b,w,rfl⟩
    simpa [ask,t,hV.ne'] using free _ he
  have fail := sparseCopy (S:=U) (by omega) fun i => .inr ⟨z,.inr (miss i)⟩
  change _ ≤ (V:ℝ) * fee p U + _
  rw [big p fail,mul_comm (25:ℝ)]
  apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (high p hn) (by positivity))
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split <;> positivity)

lemma mean_fee (p : Row n L) (hn : 0 < n) (hL : 0 < L) (hV : 0 < V) (cap : L*V ≤ M)
    (x : Goods n L → Fin (M+2)) (a : ℝ) (ha : 5/2 ≤ a * L * V) :
    5/2 ≤ (∑ i, fee p (won x (draw cap i)) * prob i) + a * cost x := by
  have cols : (∑ j, ∑ e, if hits V (x e).val j e then (V:ℝ) else 0) ≤ cost x := by
    rw [sum_comm]
    exact sum_le_sum fun e _ => capacity hV _ _
  have all := sum_le_sum (s := univ) fun j _ => per_level p hn hV cap x j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
    ← mul_sum,← mul_sum] at all
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hv : (0:ℝ) < V := by exact_mod_cast hV
  have nn : 0 ≤ fee p (won x (draw cap none)) := MmsVII.charge_ge p.pos p.le _ _ _
  rw [Fintype.sum_option]
  simp only [prob, draw, ← sum_mul]
  refine le_trans ?_ (add_le_add (le_add_of_nonneg_left (mul_nonneg nn (by norm_num : (0:ℝ) ≤ 9/10))) le_rfl)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10*L*V by positivity)
  have iden (z : ℝ) : 10*L*V*(z*(1/(10*(L:ℝ)))) = V*z := by field_simp
  rw [mul_add (10*(L:ℝ)*V),iden]
  linarith only [all,cols,mul_le_mul_of_nonneg_right ha (cost_nonneg x)]

lemma active_bound (cap : L*V ≤ M) (j : Fin L) :
    cost (active (n:=n) cap j) ≤
      10*(n:ℝ)*(j.val+1:ℝ)*V + 4*(n:ℝ)*Fintype.card (Word 5)*V := by
  let A : Finset (Goods n L) := univ.filter (blue j)
  have ct : (tags (2*n) 5 L).card = 2*n*5 := by
    rw [tags,card_product,card_image_of_injective _ (by intro x y h; simpa using h)]
    simp
  have ca : (A.card:ℝ) ≤ 4*(n:ℝ)*Fintype.card (Word 5) := by
    let pack : Fin (2*n) × Bool × Word 5 → Goods n L :=
      fun t => (t.1,Sum.inr (t.2.1,true,j,t.2.2))
    have sub : A ⊆ univ.image pack := by
      intro e he
      obtain ⟨b,w,h⟩ := (mem_filter.mp he).2
      exact mem_image.mpr ⟨(e.1,b,w),mem_univ _,h.symm⟩
    have k := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at k
    have := (Nat.cast_le (α:=ℝ)).mpr k
    push_cast at this
    linarith only [this]
  have up : cost (active (n:=n) cap j) ≤
      ∑ e : Goods n L, ((if e ∈ tags (2*n) 5 L then ((j.val:ℝ)+1)*V else 0) +
        (if blue j e then (V:ℝ) else 0)) := by
    apply sum_le_sum
    intro e _
    change (ask V j e : ℝ) ≤ _
    unfold ask
    split_ifs <;> push_cast <;> simp
  refine up.trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ct]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ca (Nat.cast_nonneg _))
  push_cast
  exact le_of_eq (by ring)

lemma stairs (L : ℕ) :
    (∑ j : Fin L, ((j.val:ℝ)+1)) = (L:ℝ)*(L+1)/2 := by
  let f (j : Fin L) : ℝ := j.val+1
  have twice : (∑ j, f j) + (∑ j, f j) = (L:ℝ)*(L+1) := by
    conv_lhs =>
      rhs
      rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin L))]
    rw [← sum_add_distrib]
    have pair (j : Fin L) : f j + f (Fin.revPerm j) = (L:ℝ)+1 := by
      have h : j.val + 1 + ((Fin.rev j).val + 1) = L+1 := by rw [Fin.val_rev]; omega
      simp only [f, Fin.revPerm_apply]
      exact_mod_cast h
    simp_rw [pair]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change ∑ j, f j = _
  linarith

lemma mean_cost (hL : 0 < L) (size : 400*(5 + 2*Fintype.card (Word 5)) ≤ L)
    (cap : L*V ≤ M) :
    (∑ i, cost (draw (n:=n) cap i) * prob i) ≤ (51/100:ℝ)*n*L*V := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have sz : 400*(5+2*(Fintype.card (Word 5):ℝ)) ≤ L := by exact_mod_cast size
  have bound : 5 + 4*(Fintype.card (Word 5):ℝ) ≤ L/10 := by
    linarith only [sz, Nat.cast_nonneg (α:=ℝ) (Fintype.card (Word 5))]
  have all := sum_le_sum (s := univ) fun j => fun _ => active_bound (n:=n) cap j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,← mul_sum,stairs] at all
  rw [Fintype.sum_option]
  simp only [draw,prob,← sum_mul]
  rw [show cost (fun _ : Goods n L => (0:Fin (M+1))) = 0 by simp [cost],zero_mul,zero_add,
    ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [all,mul_le_mul_of_nonneg_right bound
    (show 0 ≤ (n:ℝ)*L*V by positivity)]

lemma excess (hn : 0 < n) (hL : 0 < L) (size : 400*(5 + 2*Fintype.card (Word 5)) ≤ L)
    (p : Row n L) (c l : ℝ) (hc : 19*(n:ℝ) ≤ 20*c) (hl : 0 < l)
    (tiny : l*(1+c*Fintype.card (Goods n L)) < 1/20)
    (hV : 0 < V) (low : 5/2 ≤ l*c*L*V) (up : l*c*L*V ≤ 51/20)
    (cap : L*V ≤ M) (x : Goods n L → Fin (M+2)) :
    1 + l*c*Fintype.card (Goods n L) + l <
      ∑ i, payment (fee p) l c x (draw cap i) * prob i := by
  have a := mean_fee p hn hL hV cap x (l*c) low
  have b := mul_le_mul_of_nonneg_left (mean_cost (n:=n) hL size cap) hl.le
  have d := mul_le_mul_of_nonneg_right hc (show 0 ≤ l*L*V by positivity)
  have eq : (∑ i, payment (fee p) l c x (draw cap i) * prob i) =
      (∑ i, fee p (won x (draw cap i)) * prob i) + l*c*cost x -
      l*(∑ i, cost (draw (n:=n) cap i) * prob i) := by
    simp only [payment,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,
      ← mul_sum,prob_sum hL,mul_one]
  rw [eq]
  linarith only [a,b,d,up,tiny]

end
end MmsIidBarrier

theorem mms_sixth_iid_obstruction (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 19*(n:ℝ) ≤ 20*c) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop)
      (C : Finset (Finset α)), Monotone W ∧ (∀ x y : α, ¬ W {x,y}) ∧
      C.card = 2*n ∧ Set.PairwiseDisjoint (C : Set (Finset α)) id ∧
      (∀ E ∈ C, ∀ f : Fin 5 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ E, ∀ j, x ∉ f j) ∧
      Nonempty (MmsVII.Profile n W C) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < δ → ∃ M₀ : ℕ, ∀ M ≥ M₀,
        ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℝ) (Y : ι → α → Fin (M+1)),
          (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧ ∀ p : MmsVII.Profile n W C,
            (∀ x : α → Fin (M+2), 1 + l*c*Fintype.card α + l <
              ∑ a, MmsSeventhAuction.payment (MmsVII.charge W C p.q p.p) l c x (Y a) * q a) ∧
            ¬ MmsIid.Offer (MmsVII.charge W C p.q p.p) l c q Y := open MmsIidBarrier MmsSixthSharedTrials in by
  classical
  obtain ⟨L,large⟩ := exists_gt (400*(5 + 2*Fintype.card (Word 5)))
  have hL : 0 < L := Nat.zero_lt_of_lt large
  have : NeZero L := ⟨hL.ne'⟩
  have size : 400*(5 + 2*Fintype.card (Word 5)) ≤ L := large.le
  obtain ⟨mono,pair,ct,dis,rank,_,profile,_⟩ := MmsSixthSharedTrials.result
    (r:=2*n) (m:=5) (L:=L) hn c hc 5 (by decide) (by decide) (.inr ⟨rfl,rfl⟩) size
  refine ⟨Goods n L,inferInstance,inferInstance,W,rows (2*n) 5 L,mono,pair,ct,dis,rank,profile,?_⟩
  have pos : 0 < c := by linarith only [hc, (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  let m := Fintype.card (Goods n L)
  refine ⟨(1/20)/(1+c*m+c*L),by positivity,?_⟩
  intro l hl small
  have bound := (lt_div_iff₀ (by positivity)).mp small
  have slack : l*(1+c*m) < 1/20 := by
    linarith only [bound, show 0 ≤ l*c*L by positivity]
  have step : l*c*L < 1/20 := by
    linarith only [bound, show 0 ≤ l*(1+c*m) by positivity]
  let a := l*c*L
  have ha : 0 < a := by unfold a; positivity
  let V := ⌊(5/2)/a⌋₊ + 1
  have low : 5/2 ≤ a*V := by
    have s := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((5/2)/a))
    unfold V
    push_cast
    linarith only [s]
  have up : a*V ≤ 51/20 := by
    have s := (le_div_iff₀ ha).mp (Nat.floor_le (show 0 ≤ (5/2)/a by positivity))
    change a < 1/20 at step
    unfold V
    push_cast
    linarith only [s,step]
  refine ⟨L*V,fun M cap => ⟨Option (Fin L),inferInstance,prob,draw cap,prob_zero,prob_sum hL,?_⟩⟩
  intro p
  have bad := excess hn hL size p c l hc hl slack (V:=V) (Nat.succ_pos ⌊(5/2)/a⌋₊) low up cap
  refine ⟨bad,fun ok => ?_⟩
  obtain ⟨x,hx⟩ := MmsIid.extract _ l c (mul_pos hl pos).le prob prob_zero (prob_sum hL) (draw cap) ok
  exact (not_le_of_gt (bad x)) (hx.trans (le_add_of_nonneg_right hl.le))
