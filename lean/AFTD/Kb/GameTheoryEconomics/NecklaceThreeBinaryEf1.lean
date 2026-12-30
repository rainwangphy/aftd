import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFairRoundingDiscrepancy
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# necklace_three_binary_ef1

Topic: fair_division   Node: 06f3ad15ff0c

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.2. Three recipients with any number of colors and a common binary valuation, allowing common scaling and nonnegative color offsets. The sharp cut consequence uses the classical continuous necklace theorem outside Lean.

For all natural n and k, take n beads colored by k colors, a nonnegative integer quota q(c) for every color, a single common value function v on the beads shared by all three recipients with v(b) equal to 0 or 1 on each bead, a real number u, and a nonnegative matrix of real shares x with three rows and n columns. Every column sums to one. For every recipient i and color c the sum of x(i,b) on that color is q(c), and each row i has equal total fractional value ∑ b, v(b)x(i,b) = u under that function. Then there exists one map σ from the beads to the three recipients using only positive shares x(σ(b),b). Each recipient gets exactly q(c) beads of every color c. For every choice of nonnegative real numbers w(c) and every δ ≥ 0 the same assignment is EF1 for the common values w(color(b)) + δ v(b).
-/

namespace NeckBinary
open Finset NecklacePivot

abbrev Mat (n : ℕ) := (Fin 3 × Fin n) → ℝ

noncomputable def Net {n : ℕ} (v : Fin n → ℝ) (d : Mat n) (i : Fin 3) :=
  ∑ b, v b * d (i, b)

def Bal {n k : ℕ} (color : Fin n → Fin k) (d : Mat n) : Prop :=
  (∀ b, ∑ i : Fin 3, d (i, b) = 0) ∧
  ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), d (i, b) = 0

/-- A positive coordinate gives a step to a strictly smaller support.
Choose the largest ratio so that no coordinate becomes negative. -/
private lemma one_side {n : ℕ} {y d : Mat n} (hy : 0 ≤ y)
    (hd : ∀ e, y e = 0 → d e = 0)
    (hmin : ∀ c : ℝ, 0 ≤ (fun e => y e + c * d e) →
      (supp y).card ≤ (supp (fun e => y e + c * d e)).card)
    (e : Fin 3 × Fin n) : d e ≤ 0 := by
  by_contra! he
  have pos (r : Fin 3 × Fin n) (hr : r ∈ supp y) : 0 < y r :=
    lt_of_le_of_ne (hy r) (mem_supp.mp hr).symm
  have he' : e ∈ supp y := mem_supp.mpr (fun h => he.ne' (hd e h))
  obtain ⟨j, hj, best⟩ := exists_max_image (supp y) (fun r => d r / y r) ⟨e, he'⟩
  let a := d j / y j
  have ha : 0 < a := (div_pos he (pos e he')).trans_le (best e he')
  let z : Mat n := fun r => y r + (-(1 / a)) * d r
  have step (r : Fin 3 × Fin n) : z r = y r - d r / a := by
    unfold z
    ring
  have fixed (r : Fin 3 × Fin n) (hr : y r = 0) : z r = 0 := by
    simp [z, hr, hd r hr]
  have hz : 0 ≤ z := by
    intro r
    change 0 ≤ z r
    by_cases hr : y r = 0
    · exact (fixed r hr).ge
    have hs := mem_supp.mpr hr
    rw [step, sub_nonneg, div_le_iff₀ ha, mul_comm]
    exact (div_le_iff₀ (pos r hs)).mp (best r hs)
  have sub : supp z ⊆ supp y := by
    intro r hr
    exact mem_supp.mpr (fun h => (mem_supp.mp hr) (fixed r h))
  have hzero : z j = 0 := by
    rw [step, sub_eq_zero, eq_div_iff ha.ne', mul_comm]
    exact div_mul_cancel₀ _ (pos j hj).ne'
  have same : supp z = supp y :=
    eq_of_subset_of_card_le sub (hmin (-(1 / a)) hz)
  have hj' : j ∈ supp z := by rw [same]; exact hj
  exact (mem_supp.mp hj') hzero

/-- Restrict to a minimal support while keeping all column sums, color quotas
and target values. A balanced direction of zero net value on that support vanishes. -/
lemma extreme {n k : ℕ} (color : Fin n → Fin k) (q : Fin k → ℕ)
    (v : Fin n → ℝ) (h : ℕ) (x : Fin 3 → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b) (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = (h : ℝ)) :
    ∃ y : Mat n, 0 ≤ y ∧ (∀ b, ∑ i : Fin 3, y (i, b) = 1) ∧
      (∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), y (i, b) = (q c : ℝ)) ∧
      (∀ i, Net v y i = (h : ℝ)) ∧ (∀ i b, y (i, b) ≠ 0 → 0 < x i b) ∧
      ∀ d : Mat n, Bal color d → (∀ i, Net v d i = 0) →
        (∀ e, y e = 0 → d e = 0) → d = 0 := by
  classical
  let ok (y : Mat n) : Prop :=
    0 ≤ y ∧ (∀ b, ∑ i : Fin 3, y (i, b) = 1) ∧
    (∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), y (i, b) = (q c : ℝ)) ∧
    (∀ i, Net v y i = (h : ℝ)) ∧ (∀ i b, y (i, b) ≠ 0 → 0 < x i b)
  let P (m : ℕ) : Prop := ∃ y : Mat n, ok y ∧ (supp y).card = m
  have init : ∃ m, P m := by
    let a : Mat n := fun e => x e.1 e.2
    refine ⟨(supp a).card, a, ?_, rfl⟩
    exact ⟨fun e => hx e.1 e.2, hc, hq, he,
      fun i b hne => lt_of_le_of_ne (hx i b) hne.symm⟩
  obtain ⟨y, hy, hsize⟩ := Nat.find_spec init
  have minimal (z : Mat n) (hz : ok z) : (supp y).card ≤ (supp z).card := by
    rw [hsize]
    exact Nat.find_min' init ⟨z, hz, rfl⟩
  obtain ⟨h0, hcol, hquota, hval, hsupp⟩ := hy
  refine ⟨y, h0, hcol, hquota, hval, hsupp, ?_⟩
  intro d hd hn hs
  have hm (c : ℝ) (hz : 0 ≤ (fun e => y e + c * d e)) :
      (supp y).card ≤ (supp (fun e => y e + c * d e)).card := by
    apply minimal
    refine ⟨hz, ?_, ?_, ?_, ?_⟩
    · intro b
      change (∑ i : Fin 3, (y (i, b) + c * d (i, b))) = 1
      rw [sum_add_distrib, ← mul_sum, hcol b, hd.1 b, mul_zero, add_zero]
    · intro i r
      change (∑ b ∈ univ.filter (fun b => color b = r),
        (y (i, b) + c * d (i, b))) = (q r : ℝ)
      rw [sum_add_distrib, ← mul_sum, hquota i r, hd.2 i r, mul_zero, add_zero]
    · intro i
      change (∑ b, v b * (y (i, b) + c * d (i, b))) = (h : ℝ)
      have hmul (b : Fin n) : v b * (y (i, b) + c * d (i, b)) =
          v b * y (i, b) + c * (v b * d (i, b)) := by ring
      simp_rw [hmul]
      rw [sum_add_distrib, ← mul_sum]
      change Net v y i + c * Net v d i = (h : ℝ)
      rw [hval i, hn i, mul_zero, add_zero]
    · intro i b hne
      apply hsupp i b
      intro hyb
      apply hne
      simp [hyb, hs (i, b) hyb]
  have hsneg (e : Fin 3 × Fin n) (hy0 : y e = 0) : (-d) e = 0 := by
    simp [hs e hy0]
  have hmneg (c : ℝ) : 0 ≤ (fun e => y e + c * (-d) e) →
      (supp y).card ≤ (supp (fun e => y e + c * (-d) e)).card := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hm (-c)
  funext e
  exact le_antisymm (one_side h0 hs hm e) (neg_nonpos.mp (one_side h0 hsneg hmneg e))

end NeckBinary


namespace NeckBinary
open Finset
noncomputable section
variable {n k : ℕ}

def T (i j r : Fin 3) : ℝ := (if i = r then 1 else 0) - (if j = r then 1 else 0)
def arc (i j : Fin 3) (b : Fin n) : Mat n :=
  fun e => if e.2 = b then T i j e.1 else 0
def Integral (d : Mat n) := ∀ e, ∃ m : ℤ, d e = (m:ℝ)
def On (d x : Mat n) := ∀ e, x e = 0 → d e = 0

lemma eq3 (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (p : Fin 3) : p = i ∨ p = j ∨ p = l := by omega

lemma sum3 (f : Fin 3 → ℝ) (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∑ r, f r = f i + f j + f l := by
  have e : (univ : Finset (Fin 3)) = {l,i,j} := by
    ext r
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases eq3 i j l ij il jl r with h|h|h <;> simp [h]
  rw [e, sum_insert (by simp [il.symm,jl.symm]), sum_pair ij]
  exact add_comm _ _

lemma arc_col (i j : Fin 3) (b a : Fin n) : ∑ r, arc i j b (r,a) = 0 := by
  by_cases e : a = b
  · simp [arc, e, T, sum_sub_distrib]
  · simp [arc,e]

lemma arc_row (color : Fin n → Fin k) (i j r : Fin 3) (b : Fin n) (c : Fin k) :
    ∑ a ∈ univ.filter (fun a => color a = c), arc i j b (r,a) =
      if color b = c then T i j r else 0 := by
  simp [arc]

lemma arc_net (v : Fin n → ℝ) (i j r : Fin 3) (b : Fin n) :
    Net v (arc i j b) r = v b * T i j r := by
  simp [Net,arc,mul_ite]

lemma arc_int (i j : Fin 3) (b : Fin n) : Integral (arc i j b) := by
  rintro ⟨r,a⟩
  simp only [arc,T]
  split_ifs <;> first | (refine ⟨0,?_⟩; norm_num; done) | (refine ⟨1,?_⟩; norm_num; done) | exact ⟨-1,by norm_num⟩

lemma arc_on {d : Mat n} {i j : Fin 3} {b : Fin n}
    (a : d (i,b) ≠ 0) (b' : d (j,b) ≠ 0) : On (arc i j b) d := by
  rintro ⟨r,c⟩ h
  by_cases e : c = b
  · subst c
    have u : i ≠ r := fun h' => a (by rw [h']; exact h)
    have w : j ≠ r := fun h' => b' (by rw [h']; exact h)
    simp [arc,T,u,w]
  · simp [arc,e]

lemma net_add (v : Fin n → ℝ) (a b : Mat n) (r : Fin 3) :
    Net v (a+b) r = Net v a r + Net v b r := by
  simp only [Net,Pi.add_apply,mul_add,sum_add_distrib]

lemma make_move {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat n}
    {i j l : Fin 3} (ij : i ≠ j) (il : i ≠ l)
    {a b c : Fin n} (ha : color a = color b) (hc : color c = color b)
    (va : v a = 1) (vb : v b = 0) (vc : v c = 0 ∨ v c = 1)
    (u : On (arc i j a) d) (w : On (arc l i b) d) (z : On (arc j l c) d) :
    ∃ p : Fin 3, i ≠ p ∧ ∃ m : Mat n, Bal color m ∧ Integral m ∧ On m d ∧
      ∀ r, Net v m r = T i p r := by
  let m := arc i j a + arc l i b + arc j l c
  have bal : Bal color m := by
    constructor
    · intro h
      simp only [m,Pi.add_apply,sum_add_distrib,arc_col,add_zero]
    · intro r h
      simp only [m,Pi.add_apply,sum_add_distrib,arc_row,ha,hc]
      by_cases e : color b = h <;> simp [e,T]
  have ints : Integral m := by
    intro e
    obtain ⟨x,hx⟩ := arc_int i j a e
    obtain ⟨y,hy⟩ := arc_int l i b e
    obtain ⟨q,hq⟩ := arc_int j l c e
    exact ⟨x+y+q,by simp [m,hx,hy,hq]⟩
  have supp : On m d := by
    intro e he
    simp [m,u e he,w e he,z e he]
  rcases vc with h|h
  · refine ⟨j,ij,m,bal,ints,supp,fun r => ?_⟩
    simp [m,net_add,arc_net,va,vb,h]
  · refine ⟨l,il,m,bal,ints,supp,fun r => ?_⟩
    simp [m,net_add,arc_net,va,vb,h,T]

lemma transfer {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat n}
    (hv : ∀ b, v b = 0 ∨ v b = 1) (bal : Bal color d)
    (i : Fin 3) (hi : Net v d i ≠ 0) :
    ∃ p : Fin 3, i ≠ p ∧ ∃ m : Mat n, Bal color m ∧ Integral m ∧ On m d ∧
      ∀ r, Net v m r = T i p r := by
  obtain ⟨g,hg⟩ : ∃ g : Fin k, (∑ b ∈ univ.filter (fun b => color b = g), v b * d (i,b)) ≠ 0 := by
    by_contra! no
    apply hi
    unfold Net
    rw [← sum_fiberwise _ color (fun b => v b * d (i,b))]
    exact sum_eq_zero fun g _ => no g
  have find (h : ℝ) (f : ∃ b, color b = g ∧ v b = h ∧ d (i,b) ≠ 0) :
      ∃ j b, i ≠ j ∧ color b = g ∧ v b = h ∧ d (i,b) ≠ 0 ∧ d (j,b) ≠ 0 := by
    obtain ⟨b,bg,bh,bi⟩ := f
    by_contra! no
    apply bi
    rw [← bal.1 b]
    exact (sum_eq_single i (fun j _ hji => no j b hji.symm bg bh bi)
      (fun e => (e (mem_univ i)).elim)).symm
  obtain ⟨j,a,ij,ag,va,ai,aj⟩ := find 1 (by
    by_contra! no
    apply hg
    apply sum_eq_zero
    intro b hb
    rcases hv b with h|h
    · rw [h,zero_mul]
    · rw [no b (mem_filter.mp hb).2 h,mul_zero])
  obtain ⟨l,b,il,bg,vb,bi,bl⟩ := find 0 (by
    by_contra! no
    apply hg
    rw [← bal.2 i g]
    apply sum_congr rfl
    intro b hb
    rcases hv b with h|h
    · rw [no b (mem_filter.mp hb).2 h,mul_zero]
    · rw [h,one_mul])
  by_cases e : j = l
  · subst l
    exact make_move ij ij (ag.trans bg.symm) (ag.trans bg.symm) va vb (hv a)
      (arc_on ai aj) (arc_on bl bi) (arc_on aj aj)
  by_cases h : ∃ c, color c = g ∧ d (j,c) ≠ 0 ∧ d (l,c) ≠ 0
  · obtain ⟨c,cg,cj,cl⟩ := h
    exact make_move ij il (ag.trans bg.symm) (cg.trans bg.symm) va vb (hv c)
      (arc_on ai aj) (arc_on bl bi) (arc_on cj cl)
  by_cases k₁ : ∃ c, color c = g ∧ v c = 1 ∧ d (i,c) ≠ 0 ∧ d (l,c) ≠ 0
  · obtain ⟨c,cg,vc,ci,cl⟩ := k₁
    exact make_move il il (cg.trans bg.symm) (cg.trans bg.symm) vc vb (hv c)
      (arc_on ci cl) (arc_on bl bi) (arc_on cl cl)
  by_cases k₀ : ∃ c, color c = g ∧ v c = 0 ∧ d (i,c) ≠ 0 ∧ d (j,c) ≠ 0
  · obtain ⟨c,cg,vc,ci,cj⟩ := k₀
    exact make_move ij ij (ag.trans cg.symm) (ag.trans cg.symm) va vc (hv a)
      (arc_on ai aj) (arc_on cj ci) (arc_on aj aj)
  exfalso
  apply hg
  have eq (c : Fin n) (cg : color c = g) : v c * d (i,c) = -d (j,c) := by
    have col := bal.1 c
    rw [sum3 (fun r => d (r,c)) i j l ij il e] at col
    rcases hv c with vc|vc
    · rw [vc,zero_mul]
      by_cases zj : d (j,c) = 0
      · simp [zj]
      have zi : d (i,c) = 0 := Classical.byContradiction fun u => k₀ ⟨c,cg,vc,u,zj⟩
      have zl : d (l,c) = 0 := Classical.byContradiction fun u => h ⟨c,cg,zj,u⟩
      linarith
    · rw [vc,one_mul]
      by_cases zl : d (l,c) = 0
      · linarith
      have zi : d (i,c) = 0 := Classical.byContradiction fun u => k₁ ⟨c,cg,vc,u,zl⟩
      have zj : d (j,c) = 0 := Classical.byContradiction fun u => h ⟨c,cg,u,zl⟩
      linarith
  rw [sum_congr rfl (fun c hc => eq c (mem_filter.mp hc).2),sum_neg_distrib,bal.2,neg_zero]

lemma bal_add {color : Fin n → Fin k} {a b : Mat n} (ha : Bal color a) (hb : Bal color b) :
    Bal color (a+b) := by
  exact ⟨fun j => by simp only [Pi.add_apply,sum_add_distrib,ha.1,hb.1,add_zero],
    fun i c => by simp only [Pi.add_apply,sum_add_distrib,ha.2,hb.2,add_zero]⟩

lemma int_add {a b : Mat n} (ha : Integral a) (hb : Integral b) :
    Integral (a+b) := by
  intro e
  obtain ⟨m,hm⟩ := ha e
  obtain ⟨l,hl⟩ := hb e
  exact ⟨m+l,by simp [hm,hl]⟩

lemma on_add {a b d : Mat n} (ha : On a d) (hb : On b d) : On (a+b) d :=
  fun e h => by simp [ha e h,hb e h]

lemma scale {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat n}
    (i j : Fin 3) (z : ℤ)
    (get : z ≠ 0 → ∃ a : Mat n, Bal color a ∧ Integral a ∧ On a d ∧
       ∀ r, Net v a r = T i j r) :
    ∃ b : Mat n, Bal color b ∧ Integral b ∧ On b d ∧
       ∀ r, Net v b r = z * T i j r := by
  by_cases hz : z = 0
  · refine ⟨0,?_,fun _ => ⟨0,by simp⟩,fun _ _ => rfl,?_⟩
    · simp [Bal]
    · simp [Net,hz]
  obtain ⟨a,hb,hi,ho,hv⟩ := get hz
  refine ⟨fun e => z * a e,⟨fun b => ?_,fun i c => ?_⟩,?_,?_,?_⟩
  · rw [← mul_sum,hb.1,mul_zero]
  · rw [← mul_sum,hb.2,mul_zero]
  · intro e
    obtain ⟨s,eq⟩ := hi e
    exact ⟨z*s,by simp [eq]⟩
  · exact fun e h => by simp [ho e h]
  · intro r
    rw [← hv r]
    unfold Net
    simp only [mul_left_comm _ (z:ℝ),← mul_sum]

lemma lift {color : Fin n → Fin k} {v : Fin n → ℝ} {d : Mat n}
    (hv : ∀ b, v b = 0 ∨ v b = 1) (bal : Bal color d)
    (h : ∀ r, ∃ z : ℤ, Net v d r = (z:ℝ)) :
    ∃ m : Mat n, Bal color m ∧ Integral m ∧ On m d ∧ ∀ r, Net v m r = Net v d r := by
  by_cases all : ∀ i, Net v d i = 0
  · exact ⟨0,by simp [Bal],fun _ => ⟨0,by simp⟩,fun _ _ => rfl,fun i => by rw [all i]; simp [Net]⟩
  push Not at all
  obtain ⟨i,hi⟩ := all
  obtain ⟨j,ij,a,ba,ia,oa,ma⟩ := transfer hv bal i hi
  obtain ⟨l,il,jl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    have f : ∀ x y : Fin 3, ∃ z, x ≠ z ∧ y ≠ z := by decide
    exact f i j
  obtain ⟨z,hz⟩ := h i
  obtain ⟨s,hs⟩ := h l
  obtain ⟨A,bA,iA,oA,mA⟩ := scale (color := color) (v := v) (d := d) i j z
    (fun _ => ⟨a,ba,ia,oa,ma⟩)
  obtain ⟨B,bB,iB,oB,mB⟩ := scale (color := color) (v := v) (d := d) l j s (by
    intro ne
    obtain ⟨p,lp,b,bb,ib,ob,mb⟩ := transfer hv bal l (by rw [hs]; exact_mod_cast ne)
    rcases eq3 i j l ij il jl p with e|e|e
    · subst p
      refine ⟨b+a,bal_add bb ba,int_add ib ia,on_add ob oa,fun r => ?_⟩
      rw [net_add,mb,ma]
      unfold T
      ring
    · exact ⟨b,bb,ib,ob,by rwa [e] at mb⟩
    · exact (lp e.symm).elim)
  refine ⟨A+B,bal_add bA bB,int_add iA iB,on_add oA oB,fun r => ?_⟩
  have sum : ∑ u, Net v d u = 0 := by
    unfold Net
    rw [sum_comm]
    simp_rw [← mul_sum,bal.1,mul_zero,sum_const_zero]
  rw [sum3 _ i j l ij il jl] at sum
  rw [net_add,mA,mB,← hz,← hs]
  rcases eq3 i j l ij il jl r with e|e|e <;> subst r <;>
    simp [T,ij,il,jl,Ne.symm ij,Ne.symm il,Ne.symm jl] <;> linarith

end
end NeckBinary

open NeckBinary Finset in
lemma necklace_three_binary_integer_rounding {n k : ℕ} (color : Fin n → Fin k)
    (q : Fin k → ℕ) (v : Fin n → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (h : ℕ) (x : Fin 3 → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = (h:ℝ)) :
    ∃ σ : Fin n → Fin 3, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i, ∑ b ∈ bundle_of σ i, v b = (h:ℝ) := by
  obtain ⟨y,py,cy,qy,my,sy,extreme⟩ := NeckBinary.extreme color q v h x hx hc hq he
  obtain ⟨σ,hs,qs⟩ := necklace_quota_rounding q color (fun i b => y (i,b))
    (fun i b => py _) cy qy
  let s : Mat n := fun e => if σ e.2 = e.1 then 1 else 0
  have sy' : On s y := by
    rintro ⟨i,b⟩ e
    have ne : σ b ≠ i := fun f => (hs b).ne' (by rw [f]; exact e)
    simp [s,ne]
  have cs (b) : ∑ i, s (i,b) = 1 := by simp [s]
  have qu (i c) : ∑ b ∈ univ.filter (fun b => color b = c), s (i,b) = (q c : ℝ) := by
    simp only [s, ← sum_filter]
    rw [filter_filter]
    simp only [← filter_filter, sum_const,nsmul_eq_mul,mul_one]
    have e : ((univ.filter (fun b => color b = c)).filter (fun b => σ b = i)) =
        (bundle_of σ i).filter (fun b => color b = c) := by
      ext b
      simp [bundle_of,and_comm]
    rw [e,qs]
  have is : Integral s := by
    intro e
    unfold s
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have ns (i) : Net v s i = ∑ b ∈ bundle_of σ i, v b := by
    simp [Net,s,bundle_of,sum_filter,mul_ite]
  let d := y - s
  have bd : Bal color d := by
    exact ⟨fun b => by simp only [d,Pi.sub_apply,sum_sub_distrib,cy,cs,sub_self],
      fun i c => by simp only [d,Pi.sub_apply,sum_sub_distrib,qy,qu,sub_self]⟩
  have sub (a b : Mat n) (i) : Net v (a-b) i = Net v a i - Net v b i := by
    simp only [Net,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have ints (i) : ∃ z : ℤ, Net v d i = z := by
    have f : ∀ b, ∃ z : ℤ, v b = ↑z := by
      intro b
      rcases hv b with e|e
      · exact ⟨0,by simpa using e⟩
      · exact ⟨1,by simpa using e⟩
    choose u hu using f
    refine ⟨(h:ℤ) - ∑ b ∈ bundle_of σ i, u b,?_⟩
    rw [show d = y - s from rfl,sub,my,ns]
    simp [hu]
  obtain ⟨m,bm,im,om,mm⟩ := NeckBinary.lift hv bd ints
  have eq : d - m = 0 := by
    apply extreme
    · exact ⟨fun b => by simp only [Pi.sub_apply,sum_sub_distrib,bd.1,bm.1,sub_self],
        fun i c => by simp only [Pi.sub_apply,sum_sub_distrib,bd.2,bm.2,sub_self]⟩
    · intro i
      rw [sub,mm,sub_self]
    · intro e he
      have z : d e = 0 := by simp [d,he,sy' e he]
      simp [z,om e z]
  have iy : Integral y := by
    have E : y = m+s := sub_eq_iff_eq_add.mp (show y-s = m from sub_eq_zero.mp eq)
    rw [E]
    exact int_add im is
  have full (b) : 1 ≤ y (σ b,b) := by
    obtain ⟨z,hz⟩ := iy (σ b,b)
    have zp := hs b
    rw [hz] at zp ⊢
    have hzp : (0:ℤ) < z := by exact_mod_cast zp
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have same : y = s := by
    funext e
    obtain ⟨i,b⟩ := e
    have total := cy b
    by_cases g : σ b = i
    · subst i
      have p := single_le_sum (s := univ) (f := fun j => y (j,b))
        (fun j _ => py _) (mem_univ (σ b))
      simpa [s] using le_antisymm (p.trans total.le) (full b)
    · have p := sum_le_sum_of_subset_of_nonneg (f := fun j => y (j,b))
        (subset_univ ({σ b,i} : Finset (Fin 3))) (fun j _ _ => py _)
      rw [sum_pair g,total] at p
      have z : y (i,b) = 0 := le_antisymm (by linarith [full b]) (py _)
      simp [s,g,z]
  refine ⟨σ,fun b => sy _ _ (hs b).ne',qs,fun i => ?_⟩
  rw [← ns,← same,my]

namespace NecklaceBinaryPad
open Finset

/-- Transport the integral-load theorem to disjoint unions of finite types. -/
private lemma round_finite {E C : Type} [Fintype E] [Fintype C] [DecidableEq C]
    (color : E → C) (q : C → ℕ) (v : E → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (h : ℕ) (x : Fin 3 → E → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = (h : ℝ)) :
    ∃ σ : E → Fin 3, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, (∑ b, if σ b = i ∧ color b = c then (1 : ℕ) else 0) = q c) ∧
      ∀ i, (∑ b, if σ b = i then v b else 0) = (h : ℝ) := by
  let e := (Fintype.equivFin E).symm
  let f := Fintype.equivFin C
  have quota (i : Fin 3) (j : Fin (Fintype.card C)) :
      ∑ b ∈ univ.filter (fun b => f (color (e b)) = j), x i (e b) =
        (q (f.symm j) : ℝ) := by
    obtain ⟨c, rfl⟩ := f.surjective j
    rw [sum_filter, f.symm_apply_apply]
    simp only [f.injective.eq_iff]
    exact (e.sum_comp (fun a => if color a = c then x i a else 0)).trans
      (by simpa only [sum_filter] using hq i c)
  have mass (i : Fin 3) : ∑ b, v (e b) * x i (e b) = (h : ℝ) :=
    (e.sum_comp (fun a => v a * x i a)).trans (he i)
  obtain ⟨τ, ht, hn, hm⟩ := necklace_three_binary_integer_rounding
    (fun b => f (color (e b))) (fun j => q (f.symm j))
    (fun b => v (e b)) (fun b => hv (e b)) h
    (fun i b => x i (e b)) (fun i b => hx i (e b)) (fun b => hc (e b)) quota mass
  let σ (a : E) := τ (e.symm a)
  have onE (b : Fin (Fintype.card E)) : σ (e b) = τ b := by simp [σ]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [onE]
    exact ht b
  · intro i c
    have t := hn i (f c)
    rw [bundle_of, filter_filter, card_filter] at t
    rw [← e.sum_comp (fun a => if σ a = i ∧ color a = c then (1 : ℕ) else 0)]
    simpa only [onE, f.injective.eq_iff, Equiv.symm_apply_apply] using t
  · intro i
    have t := hm i
    rw [bundle_of, sum_filter] at t
    rw [← e.sum_comp (fun a => if σ a = i then v a else 0)]
    simpa only [onE] using t

/-- At most two ones suffice to make the common load integral. -/
private lemma padding {n : ℕ} (v : Fin n → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (u : ℝ) (x : Fin 3 → Fin n → ℝ) (hc : ∀ b, ∑ i, x i b = 1)
    (he : ∀ i, ∑ b, v b * x i b = u) :
    ∃ (h : ℕ) (w : Fin 3 → ℝ), (∀ r, w r = 0 ∨ w r = 1) ∧
      u + (∑ r, w r * (1 / 3)) = (h : ℝ) := by
  classical
  let s := (univ.filter fun b => v b = 1).card
  have total : (∑ b, v b) = (s : ℝ) := by
    calc
      _ = ∑ b, if v b = 1 then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun b _ => ?_
        rcases hv b with h | h <;> simp [h]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hu : 3 * u = (s : ℝ) := by
    calc
      _ = ∑ _i : Fin 3, u := by simp
      _ = ∑ i : Fin 3, ∑ b, v b * x i b := by simp_rw [he]
      _ = ∑ b, v b := by
        rw [sum_comm]
        simp_rw [← mul_sum, hc, mul_one]
      _ = _ := total
  obtain ⟨h, d, hd, eq⟩ : ∃ h d : ℕ, d ≤ 2 ∧ s + d = 3 * h :=
    ⟨(s+2)/3, 3*((s+2)/3)-s, by omega, by omega⟩
  let w (r : Fin 3) : ℝ := if r.val < d then 1 else 0
  have hw : ∑ r, w r = (d : ℝ) := by
    unfold w
    rw [Fin.sum_univ_three]
    interval_cases d <;> norm_num
  have real_eq : (s : ℝ) + (d : ℝ) = 3 * (h : ℝ) := by exact_mod_cast eq
  refine ⟨h, w, ?_, ?_⟩
  · intro r
    unfold w
    split <;> simp
  · rw [← sum_mul, hw]
    linarith only [hu, real_eq]

end NecklaceBinaryPad

open Finset NecklaceBinaryPad in
/-- Add one extra color with three beads, shared uniformly. Each recipient
gets one such bead after rounding, so removing them costs at most one in
any load comparison. -/
lemma necklace_three_binary_rounding {n k : ℕ} (color : Fin n → Fin k)
    (q : Fin k → ℕ) (v : Fin n → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (u : ℝ) (x : Fin 3 → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = u) :
    ∃ σ : Fin n → Fin 3, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, |(∑ b ∈ bundle_of σ i, v b) - (∑ b ∈ bundle_of σ j, v b)| ≤ 1 := by
  obtain ⟨h, w, hw, eq⟩ := padding v hv u x hc he
  let tag : Fin n ⊕ Fin 3 → Fin k ⊕ Unit :=
    Sum.elim (fun b => Sum.inl (color b)) (fun _ => Sum.inr ())
  let quota : Fin k ⊕ Unit → ℕ := Sum.elim q (fun _ => 1)
  let val' : Fin n ⊕ Fin 3 → ℝ := Sum.elim v w
  let y (i : Fin 3) : Fin n ⊕ Fin 3 → ℝ := Sum.elim (x i) (fun _ => 1 / 3)
  have binary : ∀ b, val' b = 0 ∨ val' b = 1 := by
    rintro (b | r)
    · exact hv b
    · exact hw r
  have nonneg : ∀ i b, 0 ≤ y i b := by
    rintro i (b | r)
    · exact hx i b
    · change (0 : ℝ) ≤ 1 / 3
      norm_num
  have cols : ∀ b, ∑ i, y i b = 1 := by
    rintro (b | r)
    · exact hc b
    · norm_num [y]
  have quotas : ∀ i c, ∑ b ∈ univ.filter (fun b => tag b = c), y i b =
      (quota c : ℝ) := by
    rintro i (c | u)
    · simpa [sum_filter, Fintype.sum_sum_type, tag, y, quota] using hq i c
    · cases u
      simp [sum_filter, Fintype.sum_sum_type, tag, y, quota]
  have values (i : Fin 3) : ∑ b, val' b * y i b = (h : ℝ) := by
    rw [Fintype.sum_sum_type]
    change (∑ b, v b * x i b) + (∑ r, w r * (1 / 3)) = (h : ℝ)
    rw [he i]
    exact eq
  obtain ⟨τ, hτ, counts, loads⟩ := round_finite tag quota val' binary h y
    nonneg cols quotas values
  let σ (b : Fin n) := τ (Sum.inl b)
  have dummy (i : Fin 3) :
      (univ.filter (fun r : Fin 3 => τ (Sum.inr r) = i)).card = 1 := by
    rw [card_filter]
    have eq' := counts i (Sum.inr ())
    rw [Fintype.sum_sum_type] at eq'
    simpa [tag, quota] using eq'
  have load (i : Fin 3) : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧
      (∑ b ∈ bundle_of σ i, v b) + a = (h : ℝ) := by
    obtain ⟨r, hr⟩ := card_eq_one.mp (dummy i)
    refine ⟨w r, hw r, ?_⟩
    have t := loads i
    rw [Fintype.sum_sum_type] at t
    change (∑ b, if σ b = i then v b else 0) +
      (∑ s, if τ (Sum.inr s) = i then w s else 0) = (h : ℝ) at t
    have one : (∑ s, if τ (Sum.inr s) = i then w s else 0) = w r := by
      rw [← sum_filter, hr, sum_singleton]
    rw [one] at t
    rwa [bundle_of, sum_filter]
  refine ⟨σ, fun b => hτ (Sum.inl b), ?_, ?_⟩
  · intro i c
    rw [bundle_of, filter_filter, card_filter]
    have eq' := counts i (Sum.inl c)
    rw [Fintype.sum_sum_type] at eq'
    simpa [σ, tag, quota] using eq'
  · intro i j
    obtain ⟨a, ha, ea⟩ := load i
    obtain ⟨b, hb, eb⟩ := load j
    rw [abs_le]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      constructor <;> linarith only [ea, eb]

open Finset in
theorem necklace_three_binary_ef1 {n k : ℕ} (color : Fin n → Fin k)
    (q : Fin k → ℕ) (v : Fin n → ℝ) (hv : ∀ b, v b = 0 ∨ v b = 1)
    (u : ℝ) (x : Fin 3 → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (he : ∀ i, ∑ b, v b * x i b = u) :
    ∃ σ : Fin n → Fin 3, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ (w : Fin k → ℝ) (δ : ℝ), (∀ c, 0 ≤ w c) → 0 ≤ δ →
        is_ef1_necklace_splitting (fun b => w (color b) + δ * v b) σ := by
  obtain ⟨σ,hs,cnt,bd⟩ := necklace_three_binary_rounding color q v hv u x hx hc hq he
  refine ⟨σ,hs,cnt,?_⟩
  intro w δ hw hδ i j
  have eq (i) : (∑ b ∈ bundle_of σ i, (w (color b) + δ * v b)) =
      (∑ c, (q c:ℝ) * w c) + δ * ∑ b ∈ bundle_of σ i, v b := by
    rw [sum_add_distrib,← mul_sum]
    congr 1
    calc
      _ = ∑ c, ∑ _b ∈ (bundle_of σ i).filter (fun b => color b = c), w c := by
        simp_rw [sum_filter]
        rw [sum_comm]
        simp
      _ = _ := by simp_rw [sum_const,nsmul_eq_mul,cnt]
  by_cases pos : ∃ b ∈ bundle_of σ j, v b = 1
  · obtain ⟨b,hb,eb⟩ := pos
    refine Or.inr ⟨b,hb,?_⟩
    rw [sum_erase_eq_sub hb]
    dsimp only
    rw [eq,eq,eb,mul_one]
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (bd j i)).2 hδ
    linarith [hw (color b)]
  · left
    have z : ∑ b ∈ bundle_of σ j, v b = 0 :=
      sum_eq_zero (fun b hb => (hv b).resolve_right fun e => pos ⟨b,hb,e⟩)
    dsimp only
    rw [eq,eq,z,mul_zero]
    exact add_le_add le_rfl (mul_nonneg hδ (sum_nonneg fun b _ => by
      rcases hv b with e|e <;> simp [e]))
