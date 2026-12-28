import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfBundlePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_weighted_price_gap

Topic: fair_division   Node: 8e91c35a8c78

Provenance: original. Related work: OP-13, arXiv:1807.10684. Limits of price certificates for OP-13. Compare arXiv:2607.17811, Theorem 4.3 and Appendix B.2, on the obstruction to EF1 and fractional Pareto optimality. Here only prices have the weighted maximum form, with integral bundle demand in place of itemwise support.

Use three additive agents, five items, and zero-based indices. The profile v has rows (251,−1039,−2,1,−620), (224,−286,−166,49,−167), (251,−286,−755,2,−15). Set e = 22022 (item owners in order) and p = (6,−11,−2,2,−4). Define corners a by starting with owners 22012, moving good 0 to agent 0 on the first bit and chore 1 to agent 1 on the second bit. An allocation B clears at prices q for profile r if B is EF1 for the common price row q and, for each agent, every subset strictly preferred at r to its own bundle costs strictly more than that bundle. The theorem asserts the conjunction of ALL the following conclusions, in order.
(1) For each item, all entries in its column of v are strictly positive or all are strictly negative.
(2) For every agent the additive value at v is injective on the 32 subsets.
(3) The profile v has weakly common signs (MannaCycle.same).
(4) The corners a form a maximizing price cell for v and items 0,1 (MannaWindow.cell).
(5) Agent 2 values item 0 positively and item 1 negatively at v.
(6) The price-window EF1 failure pattern MannaWindow.pattern holds at v,a.
(7) MannaWindow.rescue holds at v,a, meaning some complete EF1 Pareto-efficient allocation meets the respective own utility floors from corners 00,11,10 for agents 0,1,2.
(8) Allocation e clears at p for v.
(9) For every q = (G,−C,−X,Y,−Z) with G positive, C,X,Z nonnegative, 100X ≤ G, 15Z ≤ G, C ≤ 6Y and 5C ≤ 6G, every allocation B fails to clear at q for v.
(10) For every real profile r satisfying |rᵢₜ−vᵢₜ| ≤ 1/12 at every entry, both assertions hold. First, e clears at p for r. Second, for every vector of three strictly positive real agent weights w and for every allocation B, B fails to clear for r at the prices qₜ = maxᵢ wᵢrᵢₜ.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 3500

namespace MannaBidGap
open Finset MixedManna MannaSplit MannaWindow
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![251,-1039,-2,1,-620],![224,-286,-166,49,-167],![251,-286,-755,2,-15]]
noncomputable def v (i : I) (t : G) : ℝ := u i t
def a : Corners 5 := fun r s => ![if r then 0 else 2, if s then 1 else 2, 0,1,2]
def e : Alloc := ![2,2,0,2,2]
def p : G → ℤ := ![6,-11,-2,2,-4]
def bidMarket (r : I → G → ℝ) (q : G → ℝ) (B : Alloc) :=
  fair (fun _ => q) B ∧ ∀ i (S : Finset G),
    value r B i i < ∑ t ∈ S, r i t →
      (∑ t ∈ allocation_bundle B i, q t) < ∑ t ∈ S, q t

abbrev clears := bidMarket v

def cone (q : G → ℝ) :=
  0 < q 0 ∧ q 1 ≤ 0 ∧ q 2 ≤ 0 ∧ q 4 ≤ 0 ∧
    -100*q 2 ≤ q 0 ∧ -15*q 4 ≤ q 0 ∧ -q 1 ≤ 6*q 3 ∧ -5*q 1 ≤ 6*q 0

noncomputable def bids (r : I → G → ℝ) (w : I → ℝ) (t : G) :=
  max (w 0*r 0 t) (max (w 1*r 1 t) (w 2*r 2 t))

def near (r : I → G → ℝ) := ∀ i t, |r i t - v i t| ≤ 1/12

theorem inside (r : I → G → ℝ) (d : near r) (w : I → ℝ) (h : ∀ i, 0 < w i) :
    cone (bids r w) := by
  let g := bids r w
  have h0 (t) : w 0*r 0 t ≤ g t := le_max_left _ _
  have h1 (t) : w 1*r 1 t ≤ g t := (le_max_left _ _).trans (le_max_right _ _)
  have h2 (t) : w 2*r 2 t ≤ g t := (le_max_right _ _).trans (le_max_right _ _)
  have bound (i : I) (t : G) (a : ℤ) (ha : u i t = a) :
      -(1/12 : ℝ) ≤ r i t - a ∧ r i t - a ≤ 1/12 := by
    have dd := abs_le.mp (d i t)
    unfold v at dd
    rw [ha] at dd
    exact dd
  have a := bound 0 0 251 (by decide)
  have b := bound 2 0 251 (by decide)
  have c := bound 0 2 (-2) (by decide)
  have e := bound 2 4 (-15) (by decide)
  have f := bound 1 1 (-286) (by decide)
  have j := bound 1 3 49 (by decide)
  have k := bound 2 1 (-286) (by decide)
  norm_num only [Int.cast_ofNat,Int.cast_neg] at a b c e f j k
  have nn (t : G) (ht : t = 1 ∨ t = 2 ∨ t = 4) : g t ≤ 0 := by
    have neg : ∀ s : G, s = 1 ∨ s = 2 ∨ s = 4 → ∀ i, u i s ≤ -1 := by decide
    have np (i) : w i * r i t ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (h i).le
      have ni : v i t ≤ -1 := by unfold v; exact_mod_cast neg _ ht i
      linarith only [(abs_le.mp (d i t)).2, ni]
    exact max_le (np 0) (max_le (np 1) (np 2))
  change cone g
  refine ⟨lt_of_lt_of_le (mul_pos (h 0) (by linarith only [a.1])) (h0 0),
    nn 1 (by decide),nn 2 (by decide),nn 4 (by decide),?_,?_,?_,?_⟩
  · have le : -100*r 0 2 ≤ r 0 0 := by linarith only [a.1,c.1]
    linarith only [h0 0,h0 2,mul_le_mul_of_nonneg_left le (h 0).le]
  · have le : -15*r 2 4 ≤ r 2 0 := by linarith only [b.1,e.1]
    linarith only [h2 0,h2 4,mul_le_mul_of_nonneg_left le (h 2).le]
  · have le : -(r 1 1) ≤ 6*r 1 3 := by linarith only [f.1,j.1]
    linarith only [h1 1,h1 3,mul_le_mul_of_nonneg_left le (h 1).le]
  have le : -5*r 2 1 ≤ 6*r 2 0 := by linarith only [b.1,k.1]
  linarith only [h2 0,h2 1,mul_le_mul_of_nonneg_left le (h 2).le]

theorem stable (r : I → G → ℝ) (d : near r) (q : G → ℝ) (B : Alloc)
    (inj : ∀ i, Function.Injective (fun S : Finset G => ∑ t ∈ S, v i t)) :
    bidMarket r q B ↔ clears q B := by
  have err (i) (S : Finset G) : |(∑ t ∈ S, r i t) - ∑ t ∈ S, v i t| ≤ 5/12 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ t ∈ S, |r i t - v i t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ S, (1/12 : ℝ) := sum_le_sum fun t _ => d i t
      _ ≤ 5/12 := by
        have h : S.card ≤ 5 := by simpa [G] using card_le_univ S
        rw [sum_const,nsmul_eq_mul]
        linarith only [(show (S.card : ℝ) ≤ 5 by exact_mod_cast h)]
  have lt (i) (S T : Finset G) (h : (∑ t ∈ S, v i t) < ∑ t ∈ T, v i t) :
      (∑ t ∈ S, r i t) < ∑ t ∈ T, r i t := by
    have z : (∑ t ∈ S, u i t) < ∑ t ∈ T, u i t := by
      unfold v at h
      exact_mod_cast h
    have hh : (∑ t ∈ S, v i t) + 1 ≤ ∑ t ∈ T, v i t := by
      unfold v
      exact_mod_cast Int.add_one_le_of_lt z
    linarith only [hh,(abs_le.mp (err i S)).2,(abs_le.mp (err i T)).1]
  constructor
  · exact fun m => ⟨m.1, fun i S h => m.2 i S (lt _ _ _ h)⟩
  rintro ⟨fairq,h⟩
  refine ⟨fairq,?_⟩
  intro i S pref
  apply h i S
  unfold value at pref ⊢
  rcases lt_trichotomy (∑ t ∈ allocation_bundle B i, v i t) (∑ t ∈ S, v i t) with a|a|a
  · exact a
  · rw [inj i a] at pref
    exact False.elim (lt_irrefl _ pref)
  exact False.elim ((lt _ _ _ a).not_ge pref.le)

def ray (a b c : Bool) : G → ℤ :=
  ![300, if a then -360 else 0, if b then -3 else 0, if a then 60 else 0, if c then -20 else 0]
def extraGoodRay : G → ℤ := ![0,0,0,1,0]

theorem lerp (L : (G → ℝ) →ₗ[ℝ] ℝ) (x y z : G → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (h : b ≤ a)
    (hx : L x ≤ 0) (hy : L y ≤ 0)
    (eq : ∀ t, a*z t = (a-b)*x t + b*y t) : L z ≤ 0 := by
  have e : a • z = (a-b) • x + b • y := funext eq
  have c := congrArg L e
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at c
  apply nonpos_of_mul_nonpos_right _ ha
  rw [c]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy)

theorem polar (q : G → ℝ) (h : cone q) (L : (G → ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ a b c, L (fun t => (ray a b c t : ℝ)) ≤ 0)
    (hu : L (fun t => (extraGoodRay t : ℝ)) ≤ 0) : L q ≤ 0 := by
  obtain ⟨pos,nc,nx,nz,bx,bz,cy,cg⟩ := h
  let D := fun x y z : ℝ => (![q 0,-6*y,-x,y,-z] : G → ℝ)
  have vertex (a b c : Bool) : L (D (if b then q 0/100 else 0)
      (if a then q 0/5 else 0) (if c then q 0/15 else 0)) ≤ 0 := by
    have h' : D (if b then q 0/100 else 0) (if a then q 0/5 else 0)
        (if c then q 0/15 else 0) = (q 0/300) • (fun t => (ray a b c t : ℝ)) := by
      funext t
      fin_cases t <;> simp [D,ray,smul_eq_mul]
      all_goals split_ifs <;> ring
    rw [h',map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hr a b c)
  have zstep (a b : Bool) :
      L (D (if b then q 0/100 else 0) (if a then q 0/5 else 0) (-q 4)) ≤ 0 := by
    apply lerp _ _ _ _ (q 0/15) (-q 4) (by positivity) (by linarith) (by linarith)
      (vertex a b false) (vertex a b true)
    intro t; fin_cases t <;> simp [D] <;> (try split_ifs) <;> ring
  have xstep (a : Bool) : L (D (-q 2) (if a then q 0/5 else 0) (-q 4)) ≤ 0 := by
    apply lerp _ _ _ _ (q 0/100) (-q 2) (by positivity) (by linarith) (by linarith)
      (zstep a false) (zstep a true)
    intro t; fin_cases t <;> simp [D] <;> (try split_ifs) <;> ring
  have ystep : L (D (-q 2) (-q 1/6) (-q 4)) ≤ 0 := by
    apply lerp _ _ _ _ (q 0/5) (-q 1/6) (by positivity) (by linarith) (by linarith)
      (xstep false) (xstep true)
    intro t; fin_cases t <;> simp [D] <;> ring
  have eq : q = D (-q 2) (-q 1/6) (-q 4) + (q 3+q 1/6) • (fun t => (extraGoodRay t : ℝ)) := by
    funext t
    fin_cases t <;> simp [extraGoodRay,D,smul_eq_mul] <;> ring
  conv_lhs => rw [eq,map_add,map_smul,smul_eq_mul]
  exact add_nonpos ystep (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu)

structure Ticket where
  i : I
  S : Finset G
  j : I
  T : Finset G
  m : ℕ
  n : ℕ

def idx (B : Alloc) : ℕ :=
  81*(B 0).val + 27*(B 1).val + 9*(B 2).val + 3*(B 3).val + (B 4).val

def pair (B : Alloc) : I × I :=
  match idx B with
  | 58 => (2,0)
  | 173 => (0,2)
  | 176 => (0,2)
  | _ => (0,0)

def ticket (B : Alloc) (x : Option G) : Ticket :=
  match idx B with
  | 58 =>
    if x = some 0 then ⟨1,{2,3},2,{4},1,1⟩ else
    ⟨0,{0},0,{0},1,0⟩
  | 173 =>
    if x = some 0 then ⟨0,{4},0,{4},1,0⟩ else
    if x = some 1 then ⟨0,{2,4},1,{0,1},1,1⟩ else
    ⟨0,∅,0,∅,1,0⟩
  | 176 =>
    if x = some 0 then ⟨0,{4},0,{4},1,0⟩ else
    if x = some 1 then ⟨1,∅,1,∅,1,0⟩ else
    ⟨0,∅,0,∅,1,0⟩
  | 1 => ⟨0,{2},0,{2},1,0⟩
  | 2 => ⟨0,{2},0,{2},1,0⟩
  | 4 => ⟨0,{2,4},1,∅,1,1⟩
  | 8 => ⟨0,{2,4},2,∅,1,1⟩
  | 11 => ⟨0,∅,0,∅,1,0⟩
  | 14 => ⟨0,{2},1,∅,1,1⟩
  | 17 => ⟨0,{2},1,{0,1},1,1⟩
  | 19 => ⟨0,∅,0,∅,1,0⟩
  | 22 => ⟨0,∅,2,{1},1,1⟩
  | 25 => ⟨0,∅,2,{1},1,1⟩
  | 27 => ⟨0,∅,0,∅,1,0⟩
  | 30 => ⟨0,∅,0,∅,1,0⟩
  | 54 => ⟨0,∅,0,∅,1,0⟩
  | 60 => ⟨0,∅,0,∅,1,0⟩
  | 91 => ⟨1,∅,1,∅,1,0⟩
  | 94 => ⟨1,∅,1,∅,1,0⟩
  | 109 => ⟨0,∅,1,∅,2,1⟩
  | 110 => ⟨0,∅,1,∅,2,1⟩
  | 112 => ⟨1,{4},1,{4},1,0⟩
  | 113 => ⟨1,∅,1,∅,1,0⟩
  | 116 => ⟨2,∅,1,∅,2,1⟩
  | 117 => ⟨0,{2},1,{4},1,1⟩
  | 120 => ⟨1,{2},1,{2},1,0⟩
  | 122 => ⟨1,{2},1,{2},1,0⟩
  | 125 => ⟨2,∅,1,∅,2,1⟩
  | 126 => ⟨0,{2},2,{4},1,1⟩
  | 129 => ⟨1,∅,1,∅,1,0⟩
  | 130 => ⟨1,{4},1,{4},1,0⟩
  | 132 => ⟨0,{2},2,{4},1,1⟩
  | 133 => ⟨1,∅,2,{1},1,1⟩
  | 148 => ⟨1,∅,1,∅,1,0⟩
  | 151 => ⟨1,∅,1,∅,1,0⟩
  | 182 => ⟨2,∅,2,∅,1,0⟩
  | 188 => ⟨2,∅,2,∅,1,0⟩
  | 212 => ⟨2,∅,2,∅,1,0⟩
  | 215 => ⟨2,∅,2,∅,1,0⟩
  | 217 => ⟨1,{0,1},2,{4},1,1⟩
  | 218 => ⟨0,∅,2,∅,2,1⟩
  | 220 => ⟨1,∅,2,{4},1,1⟩
  | 223 => ⟨2,∅,2,∅,1,0⟩
  | 224 => ⟨2,{4},2,{4},1,0⟩
  | 225 => ⟨0,∅,2,{4},1,1⟩
  | 228 => ⟨1,∅,2,∅,2,1⟩
  | 230 => ⟨1,∅,2,∅,2,1⟩
  | 231 => ⟨2,∅,2,∅,1,0⟩
  | 233 => ⟨2,{4},2,{4},1,0⟩
  | _ => ⟨0,∅,0,∅,1,0⟩

def cut (B : Alloc) (i : I) (x : Option G) :=
  match x with
  | none => allocation_bundle B i
  | some t => (allocation_bundle B i).erase t

def score {R : Type} [CommRing R] (B : Alloc) (x : Option G) (D : Ticket) (q : G → R) : R :=
  D.m * ((∑ t ∈ D.S, q t) - ∑ t ∈ allocation_bundle B D.i, q t) +
  D.n * ((∑ t ∈ D.T, q t) - ∑ t ∈ allocation_bundle B D.j, q t) +
  (∑ t ∈ cut B (pair B).1 x, q t) - ∑ t ∈ cut B (pair B).2 x, q t

noncomputable def form (B : Alloc) (x : Option G) (D : Ticket) : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun := score B x D
  map_add' := by intro q r; simp only [score,Pi.add_apply,sum_add_distrib]; ring
  map_smul' := by
    intro a r
    simp only [score,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    ring

def bundleBill (r : G → ℤ) (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, r t
def bad (r : G → ℤ) (B : Alloc) (i j : I) :=
  bundleBill r B i < bundleBill r B j ∧ ∀ t : G,
    bundleBill r B i - (if B t = i then r t else 0) < bundleBill r B j - (if B t = j then r t else 0)

def valid (B : Alloc) (x : Option G) (d : Ticket) :=
  0 < d.m ∧ bundleBill (u d.i) B d.i < ∑ t ∈ d.S, u d.i t ∧
  bundleBill (u d.j) B d.j < ∑ t ∈ d.T, u d.j t ∧
  (∀ a b c, score B x d (ray a b c) ≤ 0) ∧ score B x d extraGoodRay ≤ 0

def check (B : Alloc) :=
  (∃ i j, bad (u i) B i j) ∨ (valid B none (ticket B none) ∧
    ∀ t, valid B (some t) (ticket B (some t)))

theorem table : ∀ r s t d g : I, check ![r,s,t,d,g] := by
  unfold check valid bad
  decide +kernel

theorem badOf (B : Alloc) (i j : I) (h : bad (u i) B i j) : fails v B i j := by
  have conv (k) : value v B i k = (bundleBill (u i) B k : ℝ) := by simp [value,bundleBill,v]
  refine ⟨by rw [conv,conv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,conv,conv]
  have z := h.2 t
  unfold v
  split_ifs at z ⊢ <;> exact_mod_cast z

theorem positive (B : Alloc) (q : G → ℝ) (m : clears q B)
    (x : Option G) (D : Ticket) (h : valid B x D)
    (b : (∑ t ∈ cut B (pair B).2 x, q t) ≤ ∑ t ∈ cut B (pair B).1 x, q t) :
    0 < form B x D q := by
  have buy (i : I) (S : Finset G) (h : bundleBill (u i) B i < ∑ t ∈ S, u i t) :
      0 < (∑ t ∈ S, q t) - ∑ t ∈ allocation_bundle B i, q t := by
    apply sub_pos.mpr
    apply m.2 i S
    unfold bundleBill at h
    unfold value v
    exact_mod_cast h
  have first := mul_pos (show (0:ℝ) < D.m by exact_mod_cast h.1) (buy _ _ h.2.1)
  have second := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.n) (buy _ _ h.2.2.1).le
  change 0 < score B x D q
  unfold score
  linarith only [first,second,b]

theorem actual (B : Alloc) (q : G → ℝ) (m : clears q B) : fair v B := by
  intro i j
  by_cases ne : i = j
  · exact Or.inl (by rw [ne])
  have buy (S : Finset G) (h : (∑ t ∈ S, q t) ≤ ∑ t ∈ allocation_bundle B i, q t) :
      (∑ t ∈ S, v i t) ≤ value v B i i := le_of_not_gt fun s => h.not_gt (m.2 i S s)
  rcases m.1 i j with weak|⟨x,hx,price⟩
  · exact Or.inl (buy _ weak)
  refine Or.inr ⟨x,hx,?_⟩
  rcases mem_union.mp hx with hi|hj
  · have hj : x ∉ allocation_bundle B j := fun h =>
      ne (((mem_filter.mp hi).2 : B x = i).symm.trans (mem_filter.mp h).2)
    change (∑ t ∈ (allocation_bundle B j).erase x, q t) ≤
      ∑ t ∈ (allocation_bundle B i).erase x, q t at price
    rw [erase_eq_of_notMem hj,sum_erase_eq_sub hi] at price ⊢
    have bought := buy (insert x (allocation_bundle B j)) (by
      rw [sum_insert hj]; linarith only [price])
    rw [sum_insert hj] at bought
    unfold value at bought
    linarith only [bought]
  have hi : x ∉ allocation_bundle B i := fun h =>
    ne (((mem_filter.mp h).2 : B x = i).symm.trans (mem_filter.mp hj).2)
  rw [erase_eq_of_notMem hi] at price ⊢
  exact buy _ price

theorem no (q : G → ℝ) (h : cone q) (B : Alloc) : ¬ clears q B := by
  intro bidMarket
  have chk : check B := by
    have e : B = ![B 0,B 1,B 2,B 3,B 4] := by funext i; fin_cases i <;> rfl
    rw [e]; exact table _ _ _ _ _
  rcases chk with ⟨i,j,w⟩|good
  · have f := badOf _ _ _ w
    rcases actual B q bidMarket i j with z|⟨t,ht,z⟩
    · exact f.1.not_ge z
    exact (f.2 t ht).not_ge z
  have all (x : Option G) : valid B x (ticket B x) := by
    cases x with
    | none => exact good.1
    | some t => exact good.2 t
  have ex : ∃ x : Option G, (∑ t ∈ cut B (pair B).2 x, q t) ≤
      ∑ t ∈ cut B (pair B).1 x, q t := by
    rcases bidMarket.1 (pair B).1 (pair B).2 with ok | ⟨t,_,ok⟩
    · exact ⟨none,ok⟩
    exact ⟨some t,ok⟩
  obtain ⟨x,hx⟩ := ex
  have upper (r : G → ℤ) (hr : score B x (ticket B x) r ≤ 0) :
      form B x (ticket B x) (fun t => (r t : ℝ)) ≤ 0 := by
    change score B x (ticket B x) (fun t => (r t : ℝ)) ≤ 0
    have up : ((score B x (ticket B x) r : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr hr
    simpa only [score,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_sum,Int.cast_natCast,Int.cast_zero] using up
  obtain ⟨hr,hu⟩ := (all x).2.2.2
  exact (positive _ _ bidMarket _ _ (all x) hx).not_ge
    (polar q h _ (fun a b c => upper _ (hr a b c)) (upper _ hu))
def need (r : G → ℤ) (B : Alloc) (i : I) (S : Finset G) :=
  (bundleBill (u i) B i ≤ ∑ t ∈ S, u i t → bundleBill r B i ≤ ∑ t ∈ S, r t) ∧
  (bundleBill (u i) B i < ∑ t ∈ S, u i t → bundleBill r B i < ∑ t ∈ S, r t)

theorem signed : rescue v a ∧ clears (fun t => (p t : ℝ)) e := by
  have lo : bundleBill (u 0) (a false false) 0 ≤ bundleBill (u 0) e 0 ∧
      bundleBill (u 1) (a true true) 1 ≤ bundleBill (u 1) e 1 ∧
      bundleBill (u 2) (a true false) 2 ≤ bundleBill (u 2) e 2 := by decide +kernel
  have cv (B : Alloc) (i) : value v B i i = (bundleBill (u i) B i : ℝ) := by simp [value,v,bundleBill]
  have hf : fair (fun (_ : I) t => (p t : ℝ)) e := by
    have ok : ∀ i j : I, bundleBill p e j ≤ bundleBill p e i ∨
        ∃ t ∈ allocation_bundle e i ∪ allocation_bundle e j,
          (∑ x ∈ (allocation_bundle e j).erase t, p x) ≤
          ∑ x ∈ (allocation_bundle e i).erase t, p x := by decide +kernel
    intro i j
    rcases ok i j with h|⟨t,mem,h⟩
    · left
      unfold value
      unfold bundleBill at h
      dsimp only
      exact_mod_cast h
    refine Or.inr ⟨t,mem,?_⟩
    dsimp only
    exact_mod_cast h
  have buys : ∀ i, ∀ S ∈ (univ : Finset G).powerset, need p e i S := by
    unfold need
    decide +kernel
  have db : ∀ i (S : Finset G), (value v e i i ≤ ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle e i, (p t : ℝ)) ≤ ∑ t ∈ S, (p t : ℝ)) ∧
      (value v e i i < ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle e i, (p t : ℝ)) < ∑ t ∈ S, (p t : ℝ)) := by
    intro i S
    obtain ⟨w,s⟩ := buys i S (mem_powerset.mpr (subset_univ _))
    unfold value v
    unfold bundleBill at w s
    constructor
    · exact_mod_cast w
    exact_mod_cast s
  refine ⟨mixed_manna_window_of_bundle_prices 5 _ _ _ _ ?_ ?_ ?_ hf db,
    hf,fun i S => (db i S).2⟩
  · rw [cv,cv]; exact_mod_cast lo.1
  · rw [cv,cv]; exact_mod_cast lo.2.1
  rw [cv,cv]; exact_mod_cast lo.2.2

theorem premise : MannaCycle.same v ∧ cell v 0 1 a ∧ 0 < v 2 0 ∧ v 2 1 < 0 ∧ pattern v a := by
  refine ⟨?_,?_,by unfold v; exact_mod_cast (show 0 < u 2 0 by decide),by unfold v; exact_mod_cast (show u 2 1 < 0 by decide),?_⟩
  · let b : G → Bool := ![true,false,false,true,false]
    have h : ∀ i t, if b t then 0 ≤ u i t else u i t ≤ 0 := by decide +kernel
    refine ⟨b,?_⟩
    intro i t
    have l := h i t
    unfold v
    split_ifs at l ⊢ <;> exact_mod_cast l
  · refine ⟨by decide,by decide,by decide,by decide,?_⟩
    have h : ∀ x y t i, u i t ≤ u (a x y t) t := by decide +kernel
    intro x y t i
    unfold v
    exact_mod_cast h x y t i
  refine ⟨?_,Or.inr ?_,Or.inr ?_,Or.inl ?_⟩
  all_goals
    apply badOf
    unfold bad
    decide +kernel
end MannaBidGap
open MannaBidGap Finset

theorem mixed_manna_weighted_price_gap :
    (∀ t, (∀ i, 0 < MannaBidGap.v i t) ∨ (∀ i, MannaBidGap.v i t < 0)) ∧
    (∀ i, Function.Injective (fun S : Finset (Fin 5) => ∑ t ∈ S, MannaBidGap.v i t)) ∧
    MannaCycle.same MannaBidGap.v ∧ MannaWindow.cell MannaBidGap.v 0 1 MannaBidGap.a ∧
    0 < MannaBidGap.v 2 0 ∧ MannaBidGap.v 2 1 < 0 ∧
    MannaWindow.pattern MannaBidGap.v MannaBidGap.a ∧ MannaWindow.rescue MannaBidGap.v MannaBidGap.a ∧
    MannaBidGap.clears (fun t => (MannaBidGap.p t : ℝ)) MannaBidGap.e ∧
    (∀ q, MannaBidGap.cone q → ∀ B, ¬ MannaBidGap.clears q B) ∧
    ∀ r : Fin 3 → Fin 5 → ℝ, MannaBidGap.near r →
      MannaBidGap.bidMarket r (fun t => (MannaBidGap.p t : ℝ)) MannaBidGap.e ∧
      ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → ∀ B, ¬ MannaBidGap.bidMarket r (MannaBidGap.bids r w) B := by
  obtain ⟨s,c,g,b,f⟩ := MannaBidGap.premise
  obtain ⟨res,m⟩ := MannaBidGap.signed
  have inj : ∀ i, Function.Injective (fun S : Finset (Fin 5) => ∑ t ∈ S, MannaBidGap.v i t) := by
    have uniq : ∀ i, ∀ S ∈ (univ : Finset (Fin 5)).powerset,
        ∀ T ∈ (univ : Finset (Fin 5)).powerset,
        (∑ t ∈ S, MannaBidGap.u i t) = (∑ t ∈ T, MannaBidGap.u i t) → S = T := by
      decide +kernel
    intro i S T h
    apply uniq i _ (mem_powerset.mpr (subset_univ S)) _ (mem_powerset.mpr (subset_univ T))
    change (∑ t ∈ S, (MannaBidGap.u i t : ℝ)) = (∑ t ∈ T, (MannaBidGap.u i t : ℝ)) at h
    exact_mod_cast h
  refine ⟨?_,inj,s,c,g,b,f,res,m,MannaBidGap.no,?_⟩
  · have sig : ∀ t, (∀ i, 0 < MannaBidGap.u i t) ∨ (∀ i, MannaBidGap.u i t < 0) := by
      decide +kernel
    intro t
    unfold MannaBidGap.v
    rcases sig t with h|h
    · left; intro i; exact_mod_cast h i
    right; intro i; exact_mod_cast h i
  intro r d
  refine ⟨(MannaBidGap.stable _ d _ _ inj).mpr m,?_⟩
  intro w h B hb
  exact MannaBidGap.no _ (MannaBidGap.inside _ d w h) _ ((MannaBidGap.stable _ d _ _ inj).mp hb)
