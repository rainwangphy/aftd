import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_three_kernel_gap

Topic: combinatorics   Node: 06f80a09da65

Provenance: helper lemma. IN-3717, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Obstruction to a sharp positive semidefinite bound at t=3. Experiments 97234–97237. A bound on this method, not a disproof of the conjecture.

For n≥5 let K be any real matrix indexed by permutations of n symbols with nonnegative quadratic form, and nonpositive off-diagonal entries on pairs sharing a subsequence of length three. Then the sum of all entries is at most 19149/3199 times its trace. This is strictly below 6, the ratio required to reach n!/6 with a positive semidefinite certificate of this form.
-/

namespace UTheta
open UBound Finset

lemma five (n : ℕ) (h : 5 ≤ n) :
    ∃ p : Word n → Word 5, ∀ (a b : Word n) (x y z : Fin 5),
      ((p a).symm x < (p a).symm y ∧ (p a).symm y < (p a).symm z) →
      ((p b).symm x < (p b).symm y ∧ (p b).symm y < (p b).symm z) →
      3 ≤ ulam_lcs n a b := by
  classical
  let j : Fin 5 → Fin n := fun x => ⟨x.val, lt_of_lt_of_le x.isLt h⟩
  have hj : Function.Injective j := by
    intro x y e
    exact Fin.ext (congrArg (Fin.val (n:=n)) e)
  have rank (a : Word n) : ∃ q : Word 5, ∀ x y : Fin 5,
      q.symm x < q.symm y ↔ a.symm (j x) < a.symm (j y) := by
    let t : Fin 5 → Fin n := fun x => a.symm (j x)
    have ht : Function.Injective t := a.symm.injective.comp hj
    let S := univ.image t
    have hs : S.card = 5 := by
      rw [show S = univ.image t from rfl, card_image_of_injective _ ht,
        card_univ, Fintype.card_fin]
    let i : Fin 5 → ↥S := fun x => ⟨t x, mem_image_of_mem t (mem_univ x)⟩
    have bi : Function.Bijective i := by
      constructor
      · intro x y e
        exact ht (congrArg Subtype.val e)
      · rintro ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy
        exact ⟨x, Subtype.ext rfl⟩
    let o : Fin 5 ≃o ↥S := S.orderIsoOfFin hs
    refine ⟨o.toEquiv.trans (Equiv.ofBijective i bi).symm, ?_⟩
    intro x y
    change o.symm (i x) < o.symm (i y) ↔ i x < i y
    exact o.symm.lt_iff_lt
  choose p hp using rank
  refine ⟨p, ?_⟩
  intro a b x y z ha hb
  have axy := (hp a x y).mp ha.1
  have ayz := (hp a y z).mp ha.2
  have axz := lt_trans axy ayz
  have bxy := (hp b x y).mp hb.1
  have byz := (hp b y z).mp hb.2
  have bxz := lt_trans bxy byz
  let W : Finset (Fin n) := {j x, j y, j z}
  have wc : W.card = 3 := by
    have xy : j x ≠ j y := fun e => axy.ne (congrArg a.symm e)
    have yz : j y ≠ j z := fun e => ayz.ne (congrArg a.symm e)
    have xz : j x ≠ j z := fun e => axz.ne (congrArg a.symm e)
    simp [W, xy, xz, yz]
  have hw : ∀ u ∈ W, ∀ v ∈ W, a.symm u < a.symm v ↔ b.symm u < b.symm v := by
    intro u hu v hv
    simp only [W, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
  rw [← wc]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ W,hw⟩)

end UTheta

namespace UTheta
open UBound Finset

abbrev inc (p : Word 5) (x y z : Fin 5) : Prop :=
  p.symm x < p.symm y ∧ p.symm y < p.symm z

def score (a b : Word 5) : ℤ :=
    4 * (if inc b (a 0) (a 1) (a 2) then 1 else 0)
  - 6 * (if inc b (a 0) (a 2) (a 1) then 1 else 0)
  - 7 * (if inc b (a 1) (a 2) (a 0) then 1 else 0)
  +     (if inc b (a 1) (a 3) (a 0) then 1 else 0)
  + 3 * (if inc b (a 2) (a 0) (a 1) then 1 else 0)
  +     (if inc b (a 2) (a 3) (a 0) then 1 else 0)
  -     (if inc b (a 2) (a 4) (a 1) then 1 else 0)
  -     (if inc b (a 3) (a 4) (a 1) then 1 else 0)
  + 2 * (if inc b (a 4) (a 3) (a 2) then 1 else 0)

-- Normalize the first word to the identity. The table needs just the 120
-- possibilities for the positions of its letters in the second word.
private def thetaAt (w : List (Fin 5)) (x : Fin 5) := w[x.val]?.getD 0
private def thetaInv (p : Fin 5 → Fin 5) (x : Fin 5) : Fin 5 :=
  if p 0 = x then 0 else if p 1 = x then 1 else if p 2 = x then 2
  else if p 3 = x then 3 else 4

private def thetaSum (p : Fin 5 → Fin 5) : ℤ :=
    4 * (if p 0 < p 1 ∧ p 1 < p 2 then 1 else 0)
  - 6 * (if p 0 < p 2 ∧ p 2 < p 1 then 1 else 0)
  - 7 * (if p 1 < p 2 ∧ p 2 < p 0 then 1 else 0)
  +     (if p 1 < p 3 ∧ p 3 < p 0 then 1 else 0)
  + 3 * (if p 2 < p 0 ∧ p 0 < p 1 then 1 else 0)
  +     (if p 2 < p 3 ∧ p 3 < p 0 then 1 else 0)
  -     (if p 2 < p 4 ∧ p 4 < p 1 then 1 else 0)
  -     (if p 3 < p 4 ∧ p 4 < p 1 then 1 else 0)
  + 2 * (if p 4 < p 3 ∧ p 3 < p 2 then 1 else 0)

private abbrev thetaEntry (p : Fin 5 → Fin 5) : Prop :=
  ((∀ x, p x = x) ∨
    (∀ x y z : Fin 5, x < y → y < z → ¬ (p x < p y ∧ p y < p z))) →
    thetaSum p + thetaSum (thetaInv p) =
      4 * (((if p 2 = 2 then 1 else 0) - (if p 2 = 3 then 1 else 0)) -
        ((if p 3 = 2 then 1 else 0) - (if p 3 = 3 then 1 else 0)))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3600 in
private lemma thetaCheck : ∀ w ∈ (List.finRange 5).permutations', thetaEntry (thetaAt w) := by
  decide +kernel

lemma cert (a b : Word 5)
    (h : a = b ∨ ∀ x y z, inc a x y z → ¬ inc b x y z) :
    score a b + score b a =
      4 * (((if a 2 = b 2 then 1 else 0) - (if a 2 = b 3 then 1 else 0)) -
        ((if a 3 = b 2 then 1 else 0) - (if a 3 = b 3 then 1 else 0))) := by
  let p : Word 5 := a.trans b.symm
  have listed : List.ofFn p ∈ (List.finRange 5).permutations' := by
    rw [List.mem_permutations',List.ofFn_eq_map]
    exact p.map_finRange_perm
  have readBack : thetaAt (List.ofFn p) = ⇑p := by
    funext x
    fin_cases x <;> rfl
  have inv : thetaInv p = ⇑p.symm := by
    funext x
    obtain ⟨y,rfl⟩ := p.surjective x
    rw [p.symm_apply_apply]
    simp only [thetaInv,p.injective.eq_iff]
    fin_cases y <;> decide
  have ok : (∀ x, p x = x) ∨
      (∀ x y z : Fin 5, x < y → y < z → ¬ (p x < p y ∧ p y < p z)) := by
    rcases h with e|bad
    · left
      intro x
      change b.symm (a x) = x
      rw [e,b.symm_apply_apply]
    right
    intro x y z xy yz
    exact bad (a x) (a y) (a z) (by simpa only [inc,Equiv.symm_apply_apply] using And.intro xy yz)
  have slot (x y : Fin 5) : p x = y ↔ a x = b y := by
    change b.symm (a x) = y ↔ a x = b y
    rw [← b.injective.eq_iff, b.apply_symm_apply]
  have check := thetaCheck _ listed
  rw [readBack] at check
  have eq := check ok
  simp only [inv,slot] at eq
  exact eq

end UTheta

namespace UTheta
open UBound Finset
noncomputable section

abbrev W := Word 5
abbrev T := Fin 5 × Fin 5 × Fin 5
abbrev Func := W → W → ℝ

def ok (a b : W) := a = b ∨ ∀ x y z, inc a x y z → ¬inc b x y z
lemma ok.flip {a b : W} (h : ok a b) : ok b a := by
  rcases h with e|g
  · exact .inl e.symm
  · exact .inr fun x y z m f => g x y z f m

def distinct (t : T) := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
instance (t : T) : Decidable (distinct t) := by unfold distinct; infer_instance
def ordered (a : W) (t : T) := inc a t.1 t.2.1 t.2.2
instance (a : W) (t : T) : Decidable (ordered a t) := by
  unfold ordered inc; infer_instance
def act (a : W) : Equiv.Perm T := Equiv.prodCongr a (Equiv.prodCongr a a)
lemma act_dist (a : W) (t : T) : distinct (act a t) ↔ distinct t := by
  simp [distinct,act]

def eqv : Func := fun a b => if a = b then 1 else 0
def tr (a : W) (t : T) : ℝ := if ordered a t then 1 else 0
def good (t : T) : ℝ := if distinct t then 1 else 0
def centered (a : W) (t : T) := 6 * tr a t - good t
def atpos (t : T) (a : W) (u : T) : ℝ := if act a t = u then 1 else 0
def pair (t : T) : Func := fun a b => tr b (act a t) + tr a (act b t)
def dot {ι : Type} [Fintype ι] (f g : W → ι → ℝ) : Func :=
  fun a b => ∑ x, f a x * g b x

lemma sum_good : ∑ t, good t = 60 := by
  simp only [good, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show (univ.filter distinct).card = 60 by decide +kernel]
  norm_num

lemma sum_tr (a : W) : ∑ t, tr a t = 10 := by
  rw [← Equiv.sum_comp (act a) (tr a)]
  simp only [tr,ordered,act,Equiv.prodCongr_apply,Prod.map,inc,Equiv.symm_apply_apply,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show (univ.filter (fun t : T => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card = 10 by
    decide +kernel]
  norm_num

lemma present {a : W} {t : T} (h : ordered a t) : distinct t :=
  ⟨fun e => h.1.ne (congrArg a.symm e),fun e => (lt_trans h.1 h.2).ne
    (congrArg a.symm e),fun e => h.2.ne (congrArg a.symm e)⟩

lemma mix (a : W) (t : T) : tr a t * good t = tr a t := by
  by_cases h : ordered a t
  · simp [good,present h]
  · simp [tr,h]

lemma tt {a b : W} (h : ok a b) : dot tr tr a b = 10 * eqv a b := by
  rcases h with rfl | f
  · have id (t : T) : tr a t * tr a t = tr a t := by unfold tr; split <;> simp
    simp only [dot,id,sum_tr,eqv,if_true]
    norm_num
  have ne : a ≠ b := by
    rintro rfl
    have op : inc a (a 0) (a 1) (a 2) := by simp [inc]
    exact f _ _ _ op op
  rw [eqv,if_neg ne,mul_zero]
  refine Finset.sum_eq_zero ?_
  intro t _
  by_cases h : ordered a t
  · have n : ¬ordered b t := f _ _ _ h
    simp [tr,n]
  · simp [tr,h]

lemma cc {a b : W} (h : ok a b) : dot centered centered a b = 360 * eqv a b - 60 := by
  have g (t : T) : good t * good t = good t := by unfold good; split <;> simp
  have e (t : T) : centered a t * centered b t =
      36 * (tr a t * tr b t) - 6 * (tr a t * good t) - 6 * (tr b t * good t) +
        good t * good t := by unfold centered; ring
  have w := tt h
  unfold dot at *
  simp only [e,g,mix,sum_add_distrib,sum_sub_distrib,← mul_sum,w,sum_good,sum_tr]
  ring

lemma aa {a b : W} (h : ok a b) (t : T) (ht : distinct t) :
    dot (atpos t) (atpos t) a b = eqv a b := by
  have iff : act b t = act a t ↔ a = b := by
    refine ⟨fun e => ?_,fun e => by rw [e]⟩
    rcases h with h|bad
    · exact h
    have ex : ∀ x, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 → a x = b x := by
      simp only [act,Equiv.prodCongr_apply,Prod.map,Prod.mk.injEq] at e
      rintro x (rfl|rfl|rfl)
      · exact e.1.symm
      · exact e.2.1.symm
      · exact e.2.2.symm
    obtain ⟨x,y,z,xy,yz,X,Y,Z⟩ : ∃ x y z : Fin 5, x < y ∧ y < z ∧
        (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ∧
        (y = t.1 ∨ y = t.2.1 ∨ y = t.2.2) ∧
        (z = t.1 ∨ z = t.2.1 ∨ z = t.2.2) := by
      have test : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r →
          ∃ x y z : Fin 5, x < y ∧ y < z ∧ (x = p ∨ x = q ∨ x = r) ∧
            (y = p ∨ y = q ∨ y = r) ∧ (z = p ∨ z = q ∨ z = r) := by decide +kernel
      exact test _ _ _ ht.1 ht.2.1 ht.2.2
    exfalso
    apply bad (a x) (a y) (a z)
    · simpa only [inc,Equiv.symm_apply_apply] using And.intro xy yz
    · rw [ex x X,ex y Y,ex z Z]
      simpa only [inc,Equiv.symm_apply_apply] using And.intro xy yz
  have f : act a t = act b t ↔ a = b := eq_comm.trans iff
  simp [dot,atpos,eqv,f]

lemma atc (a b : W) (t : T) (ht : distinct t) :
    dot (atpos t) centered a b = 6 * tr b (act a t) - 1 := by
  simp [dot,atpos,ite_mul,centered,good,(act_dist a t).mpr ht]

def feature (t : T) (r : ℝ) (a : W) (u : T) := 7 * centered a u - r * atpos t a u

lemma feature_eq {a b : W} (h : ok a b) (t : T) (ht : distinct t)
    (r : ℝ) (hr : r * r = 36) :
    dot (feature t r) (feature t r) a b =
      17676 * eqv a b - 2940 - 7 * r * (6 * pair t a b - 2) := by
  have e (u : T) : feature t r a u * feature t r b u =
      49 * (centered a u * centered b u) + 36 * (atpos t a u * atpos t b u) -
        7 * r * (atpos t a u * centered b u + atpos t b u * centered a u) := by
    unfold feature
    rw [← hr]
    ring
  have d := cc h
  have k := aa h t ht
  have m := atc a b t ht
  have n := atc b a t ht
  unfold dot at *
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,d,k,m,n,pair]
  ring

def contrast (a : W) (x : Fin 5) : ℝ :=
  (if a 2 = x then 1 else 0) - (if a 3 = x then 1 else 0)

lemma combine {a b : W} (h : ok a b) :
    4 * dot contrast contrast a b =
    4 * pair (0,1,2) a b - 6 * pair (0,2,1) a b - 7 * pair (1,2,0) a b +
    pair (1,3,0) a b + 3 * pair (2,0,1) a b + pair (2,3,0) a b -
    pair (2,4,1) a b - pair (3,4,1) a b + 2 * pair (4,3,2) a b := by
  have z := congrArg (Int.cast : ℤ → ℝ) (cert a b h)
  simp only [score,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ite,Int.cast_one,
    Int.cast_zero,Int.cast_ofNat] at z
  have v : dot contrast contrast a b = contrast a (b 2) - contrast a (b 3) := by
    simp [dot,contrast,mul_sub,mul_ite,sum_sub_distrib]
  rw [v]
  simp only [contrast,pair,tr,ordered,act,Equiv.prodCongr_apply,Prod.map]
  linarith only [z]

def square (t : T) (r : ℝ) := dot (feature t r) (feature t r)

-- Nonnegative combination of Gram matrices.
def matrix : Func :=
  1008 • dot contrast contrast +
  4 • square (0,1,2) 6 +
  6 • square (0,2,1) (-6) +
  7 • square (1,2,0) (-6) +
  square (1,3,0) 6 +
  3 • square (2,0,1) 6 +
  square (2,3,0) 6 +
  square (2,4,1) (-6) +
  square (3,4,1) (-6) +
  2 • square (4,3,2) 6

lemma matrix_eq {a b : W} (h : ok a b) :
    matrix a b = 459576 * eqv a b - 76776 := by
  simp only [matrix,Pi.add_apply,Pi.smul_apply,square]
  norm_num only [nsmul_eq_mul]
  have h0 := feature_eq h (0,1,2) (by decide) 6 (by norm_num)
  have h1 := feature_eq h (0,2,1) (by decide) (-6) (by norm_num)
  have h2 := feature_eq h (1,2,0) (by decide) (-6) (by norm_num)
  have h3 := feature_eq h (1,3,0) (by decide) 6 (by norm_num)
  have h4 := feature_eq h (2,0,1) (by decide) 6 (by norm_num)
  have h5 := feature_eq h (2,3,0) (by decide) 6 (by norm_num)
  have h6 := feature_eq h (2,4,1) (by decide) (-6) (by norm_num)
  have h7 := feature_eq h (3,4,1) (by decide) (-6) (by norm_num)
  have h8 := feature_eq h (4,3,2) (by decide) 6 (by norm_num)
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  linear_combination 252 * combine h

variable {ι : Type} [Fintype ι]
def mass (p : ι → W) (K : ι → ι → ℝ) (A : Func) : ℝ :=
  ∑ i, ∑ j, K i j * A (p i) (p j)
lemma mass_add (p : ι → W) (K : ι → ι → ℝ) (A B : Func) :
    mass p K (A+B) = mass p K A + mass p K B := by
  simp [mass,mul_add,sum_add_distrib]
lemma mass_smul (p : ι → W) (K : ι → ι → ℝ) (A : Func) (k : ℕ) :
    mass p K (k • A) = k * mass p K A := by
  simp only [mass,Pi.smul_apply]
  simp only [nsmul_eq_mul,Finset.mul_sum,mul_left_comm]

def nonneg (K : ι → ι → ℝ) := ∀ f : ι → ℝ, 0 ≤ ∑ i, ∑ j, K i j * (f i * f j)

lemma mass_dot (p : ι → W) {K : ι → ι → ℝ} (hk : nonneg K)
    {α : Type} [Fintype α] (v : W → α → ℝ) :
    0 ≤ mass p K (dot v v) := by
  unfold mass dot
  simp only [Finset.mul_sum]
  have aux (i : ι) : ∑ j, ∑ x, K i j * (v (p i) x * v (p j) x) =
      ∑ x, ∑ j, K i j * (v (p i) x * v (p j) x) := sum_comm
  simp only [aux]
  rw [sum_comm]
  exact sum_nonneg fun x _ => hk (fun i => v (p i) x)

lemma mass_matrix (p : ι → W) {K : ι → ι → ℝ} (hk : nonneg K) :
    0 ≤ mass p K matrix := by
  have v := mass_dot p hk contrast
  have w (t : T) (r : ℝ) := mass_dot p hk (feature t r)
  simp only [matrix,mass_add,mass_smul,square]
  norm_num only [Nat.cast_ofNat]
  linarith only [v,w (0,1,2) 6,
    w (0,2,1) (-6),
    w (1,2,0) (-6),
    w (1,3,0) 6,
    w (2,0,1) 6,
    w (2,3,0) 6,
    w (2,4,1) (-6),
    w (3,4,1) (-6),
    w (4,3,2) 6]

end
end UTheta

namespace UTheta
open UBound Finset
noncomputable section
variable {a b : W}

lemma cc_lower (h : ¬ok a b) : -24 ≤ dot centered centered a b := by
  unfold ok at h
  push Not at h
  obtain ⟨_,x,y,z,f,g⟩ := h
  have dn : 1 ≤ dot tr tr a b := by
    calc
      1 = tr a (x,y,z) * tr b (x,y,z) := by
        have h1 : ordered a (x,y,z) := f
        have h2 : ordered b (x,y,z) := g
        simp [tr,h1,h2]
      _ ≤ _ := single_le_sum (f:=fun u => tr a u * tr b u)
        (fun u _ => by unfold tr; split_ifs <;> norm_num) (mem_univ _)
  have id (t : T) : good t * good t = good t := by unfold good; split <;> simp
  have e (t : T) : centered a t * centered b t =
      36 * (tr a t * tr b t) - 6 * (tr a t * good t) - 6 * (tr b t * good t) +
        good t * good t := by unfold centered; ring
  unfold dot at *
  simp only [e,id,mix,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_good,sum_tr]
  linarith only [dn]

lemma feature_lower (h : ¬ok a b) (t : T) (ht : distinct t)
    (r : ℝ) (hr : r = 6 ∨ r = -6) : -1596 ≤ square t r a b := by
  have hr2 : r * r = 36 := by rcases hr with rfl|rfl <;> norm_num
  have e (u : T) : feature t r a u * feature t r b u =
      49 * (centered a u * centered b u) + 36 * (atpos t a u * atpos t b u) -
        7 * r * (atpos t a u * centered b u + atpos t b u * centered a u) := by
    unfold feature
    rw [← hr2]
    ring
  have d := cc_lower h
  have k : 0 ≤ dot (atpos t) (atpos t) a b := by
    exact sum_nonneg fun _ _ => by unfold atpos; split_ifs <;> norm_num
  have m := atc a b t ht
  have n := atc b a t ht
  unfold square
  unfold dot at *
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,m,n]
  rcases hr with rfl | rfl <;> unfold tr at * <;> split_ifs <;> linarith only [k,d]

lemma contrast_lower : -2 ≤ dot contrast contrast a b := by
  have v : dot contrast contrast a b = contrast a (b 2) - contrast a (b 3) := by
    simp [dot,contrast,mul_sub,mul_ite,sum_sub_distrib]
  rw [v]
  unfold contrast
  split_ifs <;> norm_num

lemma matrix_lower (a b : W) : -76776 ≤ matrix a b := by
  by_cases h : ok a b
  · rw [matrix_eq h]
    unfold eqv
    split <;> norm_num
  simp only [matrix,Pi.add_apply,Pi.smul_apply]
  norm_num only [nsmul_eq_mul]
  linarith only [contrast_lower (a:=a) (b:=b),
    feature_lower h (0,1,2) (by decide) 6 (.inl rfl),
    feature_lower h (0,2,1) (by decide) (-6) (.inr rfl),
    feature_lower h (1,2,0) (by decide) (-6) (.inr rfl),
    feature_lower h (1,3,0) (by decide) 6 (.inl rfl),
    feature_lower h (2,0,1) (by decide) 6 (.inl rfl),
    feature_lower h (2,3,0) (by decide) 6 (.inl rfl),
    feature_lower h (2,4,1) (by decide) (-6) (.inr rfl),
    feature_lower h (3,4,1) (by decide) (-6) (.inr rfl),
    feature_lower h (4,3,2) (by decide) 6 (.inl rfl)]

end
end UTheta

open UBound UTheta Finset

theorem ulam_three_kernel_gap (n : ℕ) (hn : 5 ≤ n)
    (K : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ)
    (psd : ∀ f : Equiv.Perm (Fin n) → ℝ, 0 ≤ ∑ i, ∑ j, K i j * (f i * f j))
    (support : ∀ i j, i ≠ j → 3 ≤ ulam_lcs n i j → K i j ≤ 0) :
    3199 * (∑ i, ∑ j, K i j) ≤ 19149 * ∑ i, K i i := by
  classical
  obtain ⟨p,hp⟩ := UTheta.five n hn
  have e (i j) : K i j * UTheta.matrix (p i) (p j) ≤
      459576 * (if i = j then K i i else 0) - 76776 * K i j := by
    by_cases f : i = j
    · subst j
      rw [matrix_eq (.inl rfl), UTheta.eqv, if_pos rfl, if_pos rfl]
      exact le_of_eq (by ring)
    rw [if_neg f]
    by_cases z : K i j ≤ 0
    · have h := mul_le_mul_of_nonpos_left (matrix_lower (p i) (p j)) z
      linarith only [h]
    have bad : ∀ x y t, inc (p i) x y t → ¬ inc (p j) x y t :=
      fun x y t a b => z (support _ _ f (hp i j x y t a b))
    have ne : p i ≠ p j := by
      intro h
      have ord : inc (p i) (p i 0) (p i 1) (p i 2) := by simp [inc]
      exact bad _ _ _ ord (by rw [← h]; exact ord)
    rw [matrix_eq (.inr bad), UTheta.eqv, if_neg ne]
    exact le_of_eq (by ring)
  have tot := (mass_matrix (K:=K) p psd).trans
    (sum_le_sum fun i _ => sum_le_sum fun j _ => e i j)
  simp only [sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true] at tot
  linarith only [tot]
