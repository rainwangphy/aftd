import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticRectangle
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticAtomCover
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockOrderedAtoms
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_projected_rectangle

Topic: social_choice   Node: aee2bd460d86

Provenance: helper lemma. OP-4157, IN-2762. Private comparison with one shared clock. See state/campaigns/condorcet_four_tools/twenty.md and tangent/layout.md. Exact comparison experiments 78866, 78936, 79121, 79173, 79188 and 79270.

Nonnegativity of the terminal price difference on the full unit cube follows from the integer comparison with the projected tensor and cancelled row factors. The check also supports the other three tasks.
-/

section
namespace ClockGrid.SlopeFast
open LateSign
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- A height array uses the original 10⁻¹⁰ units. -/
abbrev Net := Fin 4 → Fin 3 → ℤ

def mix (a b : ℤ) (p q : Net) : Net := fun i j => a*p i j + b*q i j

def node (m : Sheet) : ℕ → Cut
  | 0 => ⟨0,fun _ _ => 0⟩
  | n+1 => mesh m (n+1)

/-- The two slopes on an interval of length r−l carry the same denominator.
The quartic coefficients are a/6, b/6, c/6 in increasing order. -/
def lead (a b c l r : ℤ) :=
  a*10000000000000000000000 + b*100000000000*(2*l+r) + c*(3*l*l+2*l*r+r*r)

def heights (m : Sheet) (a b c : ℤ) (i : ℕ) : Net :=
  let x := node m i
  let y := node m (i+1)
  let l := x.atTick
  let r := y.atTick
  mix ((r-l)*lead a b c l r) ((r-l)*lead a b c r l) x.ht y.ht

def pooled (m : Sheet) (a b c : ℤ) : ℕ → Net
  | 0 => fun _ _ => 0
  | i+1 => mix 1 1 (pooled m a b c i) (heights m a b c i)

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def grid (p : Net) (u v : α) := gapAt ⟨0,p⟩ u v

def weighted (m : Sheet) (u v : α) (a b c : ℤ) :=
  act m.t (qAt m.t u) (dAt m.t v)*cst (a+b+c) 5 -
    cst 1 5999999999999999999999999999999999 *
      grid (pooled m a b c (m.cuts.length+1)) u v

def total (m : Sheet) (u v : α) (p : ℕ → α) :=
  p 0+act m.t (qAt m.t u) (dAt m.t v)*linF p+
    weighted m u v 6 (-4) 1*bend0 p+
    weighted m u v 0 4 (-2)*bend1 p+
    weighted m u v 0 0 1*bend2 p
end

lemma interp_mix (a b x y z w t : ℝ) :
    interp t (a*x+b*y) (a*z+b*w) = a*interp t x z + b*interp t y w := by
  unfold interp
  ring

lemma grid_mix (a b : ℤ) (p q : Net) (u v : ℝ) :
    grid (mix a b p q) u v = a*grid p u v+b*grid q u v := by
  have h (i j) : (cst (mix a b p q i j) 9999999999 : ℝ) =
      a*cst (p i j) 9999999999+b*cst (q i j) 9999999999 := by
    simp only [mix,cst]; push_cast; ring
  simp only [grid,gapAt,height,h,interp_mix]

lemma grid_zero (u v : ℝ) : grid (fun _ _ => 0) u v = 0 := by
  norm_num [grid,gapAt,height,interp,cst]

lemma node_eq (m : Sheet) (u v : ℝ) (i : ℕ) :
    (xi m i : ℝ) = ((node m i).atTick : ℝ)/100000000000 ∧
    eta m u v i = grid (node m i).ht u v := by
  cases i with
  | zero => norm_num [xi,eta,node,cst,grid_zero]
  | succ i =>
    constructor
    · norm_num [xi,mark,node,cst]
    · rfl

def primitive (a b c f t : ℝ) := f*(a*t^2+2*b*t^3+3*c*t^4)

lemma piece_eq (a b c l r : ℤ) (f x y : ℝ) :
    let u := (l:ℝ)/100000000000
    let v := (r:ℝ)/100000000000
    let g := primitive ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6) f
    pieceF ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6) u v (u*f+x) (v*f+y) =
      g v-g u + (1/6000000000000000000000000000000000) *
        ((((r-l)*lead a b c l r:ℤ):ℝ)*x+(((r-l)*lead a b c r l:ℤ):ℝ)*y) := by
  simp only [pieceF,dform,pw_real,primitive,lead,cst]
  push_cast
  ring

def summands (m : Sheet) (u v f a b c : ℝ) (i : ℕ) :=
  let z := fun j => (xi m j : ℝ)
  let y := fun j => z j*f + eta m u v j
  pieceF a b c (z i) (z (i+1)) (y i) (y (i+1))

lemma summed (m : Sheet) (u v f : ℝ) (a b c : ℤ) (n : ℕ) :
    accum (summands m u v f ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6)) n =
      primitive ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6) f (xi m n) +
      (1/6000000000000000000000000000000000)*grid (pooled m a b c n) u v := by
  induction n with
  | zero => norm_num [accum,pooled,grid_zero,primitive,xi,cst]
  | succ n ih =>
    rw [accum,ih,pooled,grid_mix,summands]
    have h := node_eq m u v n
    have g := node_eq m u v (n+1)
    simp only [h.1,h.2,g.1,g.2,heights,grid_mix,piece_eq,Int.cast_one,one_mul]
    ring

lemma weighted_eq (m : Sheet) (u v : ℝ) (a b c : ℤ) :
    weighted m u v a b c = amount m u v ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6) := by
  have h : (xi m (m.cuts.length+1) : ℝ) = 1 := by
    norm_num [xi,mesh,Nat.add_sub_cancel,List.getD_eq_default _ _ le_rfl,mark,cst]
  let f := act m.t (qAt m.t u) (dAt m.t v)
  change weighted m u v a b c = f*dform ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6) one -
    accum (summands m u v f ((a:ℝ)/6) ((b:ℝ)/6) ((c:ℝ)/6)) (m.cuts.length+1)
  rw [summed,h]
  simp only [weighted,dform,pw_real,one,primitive,f,cst]
  push_cast
  ring

lemma total_eq (m : Sheet) (u v : ℝ) (p : ℕ → ℝ) :
    total m u v p = totalF m u v p := by
  norm_num [total,totalF,weighted_eq,one,cst]

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_act map_q map_d map_gapAt

lemma map_total (m u v p) :
    φ.f (total m u v p) = total m (φ.f u) (φ.f v) (fun i => φ.f (p i)) := by
  simp [total,weighted,grid,linF,bend0,bend1,bend2]
end
end
end ClockGrid.SlopeFast
end

section
namespace ClockGrid.SlopeFast
open LateSign ClockFive
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

/-- Extract the integer numerator of a symmetric tensor entry before lifting
any of the price coefficients into the packed polynomial algebra. -/
def hit (i j : Fin 5) : ℤ := if i = j then 1 else 0

def multiplicity (i j k : Fin 5) (p : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  hit i a*(hit j b*hit k c+hit j c*hit k b) +
  hit i b*(hit j a*hit k c+hit j c*hit k a) +
  hit i c*(hit j a*hit k b+hit j b*hit k a)

def numerator (i j k : Fin 5) : List ℤ → List (Fin 5 × Fin 5 × Fin 5) → ℤ
  | z::l, p::t => z*multiplicity i j k p + numerator i j k l t
  | _, _ => 0

def unitRow (i : Fin 5) : Row := fun j => (hit i j : ℝ)

lemma extract (i j k : Fin 5) (l : List ℤ) (t : List (Fin 5 × Fin 5 × Fin 5)) :
    (cst (numerator i j k l t) 599999999999 : ℝ) =
      comb one 0 (unitRow i) (unitRow j) (unitRow k) (scalars l) t := by
  induction l generalizing t with
  | nil => simp [numerator,scalars,comb,cst]
  | cons z l ih =>
    cases t with
    | nil => simp [numerator,comb,cst]
    | cons p t =>
      simp only [scalars,List.map_cons,comb] at ih ⊢
      rw [← ih]
      simp only [numerator,Nat.zero_sub,pw,one_eq,sym3,unitRow,multiplicity,cst]
      push_cast
      ring

section polynomials
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def column (m : Tile) (u v : α) (i j k : Fin 5) (p : ℕ) :=
  let h := fun s f => cst (numerator i j k (m.tab s f p) (indices p)) 599999999999
  interp v (interp u (h false false) (h false true)) (interp u (h true false) (h true true))

def bill (m : Sheet) (u v : α) (p : ℕ → α) :=
  if affineTable m.t then p 0+act m.t (qAt m.t u) (dAt m.t v)*p 1 else total m u v p

def quick (m : Sheet) (u v : α) (a b c : Fin 5 → α) :=
  bill m u v (rowsF m.t u v a b c)

def price (m : Sheet) (u v : α) (i j k : Fin 5) :=
  bill m u v (column m.t u v i j k)

/-- The same twenty prices serve all row triples. Sort the indices before
applying the moments so that the six permutations share a calculation. -/
def entry (m : Sheet) (u v : α) (i j k : Fin 5) :=
  if i ≤ j then
    if j ≤ k then price m u v i j k
    else if i ≤ k then price m u v i k j
    else price m u v k i j
  else
    if i ≤ k then price m u v j i k
    else if j ≤ k then price m u v j k i
    else price m u v k j i

def dot (a f : Fin 5 → α) := a 0*f 0+a 1*f 1+a 2*f 2+a 3*f 3

def matrix (m : Sheet) (u v : α) (i : Fin 5) (b c : Fin 5 → α) :=
  dot b fun j => dot c (entry m u v i j)

def project (m : Sheet) (u v : α) (a b c : Fin 5 → α) :=
  dot a fun i => matrix m u v i b c
end polynomials

lemma quick_eq (m : Sheet) (u v : ℝ) (a b c : Row) :
    quick m u v a b c = target m u v a b c := by
  unfold quick bill
  split
  · rename_i h
    have h0 := vanish m.t h u v a b c
    simp [target,totalF,linF,bend0,bend1,bend2,h0 2 (by simp),h0 3 (by simp),h0 4 (by simp)]
  · rw [total_eq,target]

lemma price_eq (m : Sheet) (u v : ℝ) (i j k : Fin 5) :
    price m u v i j k = target m u v (unitRow i) (unitRow j) (unitRow k) := by
  have e : column m.t u v i j k = rowsF m.t u v (unitRow i) (unitRow j) (unitRow k) := by
    funext p
    simp only [column,rowsF,extract]
  rw [price,e]
  exact quick_eq _ _ _ _ _ _

lemma allowed (l : List ℤ) (t : List (Fin 5 × Fin 5 × Fin 5))
    (h : ∀ p ∈ t, p.1.val < 4 ∧ p.2.1.val < 4 ∧ p.2.2.val < 4) : uses 4 l t = true := by
  induction l generalizing t with
  | nil => simp [uses]
  | cons z l ih =>
    cases t with
    | nil => simp [uses]
    | cons p t =>
      rw [uses,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨Or.inr (decide_eq_true (h p (by simp))), ih t
        (fun q hq => h q (List.mem_cons_of_mem p hq))⟩

lemma legal (m : Sheet) (u v : ℝ) : Valid 4 (target m u v) := by
  have g (s f j) := valid_comb (n := 4) (m.t.tab s f j) (indices j)
    (allowed _ _ (by unfold indices; split <;> decide))
  have h (j : ℕ) : Valid 4 (rowP m u v j) :=
    ((g false false j).interpolate (g false true j) u).interpolate
      ((g true false j).interpolate (g true true j) u) v
  have lin := (((h 1).sub (h 2)).sub (h 3)).sub (h 4)
  have b := (h 2).add ((h 3).smul (cst 3 1))
  have c := ((h 2).add ((h 3).smul (cst 3 0))).add ((h 4).smul (cst 6 0))
  exact ((((h 0).add (lin.smul (act m.t (qAt m.t u) (dAt m.t v)))).add
    ((h 2).smul (amount m u v one (cst (-2) 2) (cst 1 5)))).add
    (b.smul (amount m u v (cst 0 0) (cst 2 2) (cst (-1) 2)))).add
    (c.smul (amount m u v (cst 0 0) (cst 0 0) (cst 1 5)))

lemma entry_eq (m : Sheet) (u v : ℝ) (i j k : Fin 5) :
    entry m u v i j k = target m u v (unitRow i) (unitRow j) (unitRow k) := by
  have h := legal m u v
  have flip (a b c : Row) : target m u v a c b = target m u v a b c := by
    rw [h.cy a c b,h.sw c b a,h.cy a b c]
  unfold entry
  split
  · split
    · exact price_eq _ _ _ _ _ _
    split
    · rw [price_eq,flip]
    · rw [price_eq,h.cy]
  split
  · rw [price_eq,h.sw]
  split
  · rw [price_eq,h.cy (unitRow i) (unitRow j) (unitRow k)]
  · rw [price_eq,h.sw,h.cy (unitRow i) (unitRow j) (unitRow k)]

lemma linear {F : Plane} (h : Valid 4 F) (a b c : Row) :
    dot a (fun i => F (unitRow i) b c) = F a b c := by
  obtain ⟨x,e⟩ := h.lin b c
  have coord (i : Fin 5) : F (unitRow i) b c = x i := by
    rw [e]
    simp [unitRow,hit]
  have ha : ∀ i : Fin 5, i.val < 4 → a i = obsF (a 0) (a 1) (a 2) (a 3) i := by
    intro i hi
    fin_cases i <;> first | rfl | exact False.elim ((by decide : ¬ (4 : ℕ) < 4) hi)
  simp only [dot,coord]
  rw [h.eq _ _ _ _ ha,e,Fin.sum_univ_succ,Fin.sum_univ_four]
  change a 0*x 0+a 1*x 1+a 2*x 2+a 3*x 3 =
    x 0*a 0+(x 1*a 1+x 2*a 2+x 3*a 3+x 4*zeroF)
  rw [zero_eq]
  ring

lemma matrix_eq (m : Sheet) (u v : ℝ) (i : Fin 5) (b c : Row) :
    matrix m u v i b c = target m u v (unitRow i) b c := by
  have h := legal m u v
  have col (j : Fin 5) : dot c (entry m u v i j) = target m u v (unitRow j) c (unitRow i) := by
    have f : entry m u v i j = fun k => target m u v (unitRow k) (unitRow i) (unitRow j) := by
      funext k
      rw [entry_eq,h.cy (unitRow k)]
    rw [f,linear h,h.cy c,h.cy (unitRow i)]
  unfold matrix
  simp only [col]
  rw [linear h,h.cy (unitRow i)]

lemma project_eq (m : Sheet) (u v : ℝ) (a b c : Row) :
    project m u v a b c = target m u v a b c := by
  unfold project
  simp only [matrix_eq]
  exact linear (legal m u v) a b c

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_interp map_act map_total map_q map_d map_rowsF

@[local simp] lemma map_bill (m u v p) :
    φ.f (bill m u v p) = bill m (φ.f u) (φ.f v) (fun i => φ.f (p i)) := by
  unfold bill; split <;> simp

lemma map_quick (m u v a b c) : φ.f (quick m u v a b c) = quick m (φ.f u) (φ.f v)
    (fun i => φ.f (a i)) (fun i => φ.f (b i)) (fun i => φ.f (c i)) := by
  simp [quick]

@[local simp] lemma map_price (m u v i j k) :
    φ.f (price m u v i j k) = price m (φ.f u) (φ.f v) i j k := by
  simp [price,column]
  rfl
@[local simp] lemma map_entry (m u v i j k) :
    φ.f (entry m u v i j k) = entry m (φ.f u) (φ.f v) i j k := by
  unfold entry
  split_ifs <;> simp
@[local simp] lemma map_matrix (m u v i b c) : φ.f (matrix m u v i b c) =
    matrix m (φ.f u) (φ.f v) i (fun j => φ.f (b j)) (fun j => φ.f (c j)) := by
  simp [matrix,dot]
lemma map_project (m u v a b c) : φ.f (project m u v a b c) = project m (φ.f u) (φ.f v)
    (fun i => φ.f (a i)) (fun i => φ.f (b i)) (fun i => φ.f (c i)) := by
  simp [project,dot]
end
end
end ClockGrid.SlopeFast
end

section
namespace ClockGrid.SlopeFast
open LateSign ClockFive
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def single (i : Fin 8) := Light.mask i 0 0

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def ang (m : Sheet) : α :=
  if m.tangent = 15000000000 then cst 3 19 else angle m

def derivative (m : Sheet) (u v : α) (b c : Fin 5 → α) (p : ℕ) :=
  let V := matrix m u v 2 b c
  let N := matrix m u v 3 b c
  match p with
  | 0 => V
  | 1 => V-N
  | _ => N

/-- Clear each input's denominator separately. None of the row pairs
change the two matrices whose entries contain the integrated moments. -/
def value (m : Sheet) (u v : α) (i j : Fin 8) (p : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := ang m
  let r := fun l => Light.row (single l) q t l
  let b := fun l => Light.B (single l) q t l
  let h := derivative m u v (r i) (r j) p
  if p = 2 then h else
    pw (kF q) 4*h + (cst 56 99*bandY m.t q d-cst 60 99*readF m.t q d)*liveF q*b i*b j
end

lemma ang_eq (m : Sheet) : (ang m : ℝ) = angle m := by
  unfold ang
  split
  · rename_i e
    norm_num [angle,e,cst]
  · rfl

lemma dot_obs (a b c d : ℝ) (g : Row) :
    dot (obsF a b c d) g = a*g 0+b*g 1+c*g 2+d*g 3 := rfl

lemma derivative_eq (m : Sheet) (u v : ℝ) (b c : Row) (p : ℕ) :
    derivative m u v b c p = target m u v (diff p) b c := by
  have e := linear (legal m u v) (diff p) b c
  rw [← e]
  match p with
  | 0 => simp only [derivative,diff,dot_obs,one_eq,zero_eq,matrix_eq]; ring
  | 1 => simp only [derivative,diff,dot_obs,one_eq,zero_eq,matrix_eq]; ring
  | _+2 => simp only [derivative,diff,dot_obs,one_eq,zero_eq,matrix_eq]; ring

lemma pair (m : Sheet) (u v s t : ℝ) (a b c : Row) :
    target m u v a (fun i => s*b i) (fun i => t*c i) = s*t*target m u v a b c := by
  simpa only [one_mul] using Light.target_smul m u v 1 s t a b c

lemma scale_eq (m : Sheet) (u v : ℝ) (i j : Fin 8) (p : ℕ) :
    slopeF m u v i j p =
      Light.factor (single i) (qAt m.t u) (angle m) *
      Light.factor (single j) (qAt m.t u) (angle m) * value m u v i j p := by
  have fi : Light.fits (single i) i := (Light.fits_mask i 0 0).1
  have fj : Light.fits (single j) j := (Light.fits_mask j 0 0).1
  simp only [slopeF,value,ang_eq,Light.row_factor fi,Light.row_factor fj,
    Light.inert_factor fi,Light.inert_factor fj,derivative_eq,pair]
  split <;> ring

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_q map_d map_angle map_k map_live map_bandY map_readF
  Light.map_row Light.map_B map_matrix

@[local simp] lemma map_ang (m) : φ.f (ang m) = ang m := by
  unfold ang; split <;> simp
@[local simp] lemma map_derivative (m u v b c p) : φ.f (derivative m u v b c p) =
    derivative m (φ.f u) (φ.f v) (fun j => φ.f (b j)) (fun j => φ.f (c j)) p := by
  unfold derivative; dsimp only; split <;> simp
lemma map_value (m u v i j p) :
    φ.f (value m u v i j p) = value m (φ.f u) (φ.f v) i j p := by
  unfold value; dsimp only; split <;> simp
end

open ClockArea

def space := bitsR 784 41 4

def inspect (m : Sheet) (i j : Fin 8) (p : ℕ) : Bool :=
  Light.admissible m &&
    (value m (ClockArea.fst space) (ClockArea.snd space) i j p).p.good

lemma inspect_true {m : Sheet} {i j : Fin 8} {p : ℕ} (h : inspect m i j p = true)
    {u v : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) :
    0 ≤ slopeF m u v i j p := by
  simp only [inspect,Bool.and_eq_true] at h
  let hv := vR 784 41 4
  let a := value m (first hv) (second hv) i j p
  have good : a.m.p.good = true := by
    have eqn := map_value (asPoly hv) m (first hv) (second hv) i j p
    exact (congrArg (fun f => f.p.good) eqn).trans h.2
  have eqn := map_value (asReal hv u v 0) m (first hv) (second hv) i j p
  rw [scale_eq]
  exact mul_nonneg (mul_nonneg (Light.factor_nn h.1 ul uu _) (Light.factor_nn h.1 ul uu _))
    ((a.nonneg good ul uu vl vu le_rfl zero_le_one).trans_eq eqn)

end
end ClockGrid.SlopeFast
end

section
namespace ClockGrid.LeanerMatrix
open LateSign
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

/-- The two interior rows have a denominator that cannot be cancelled against k. -/
def wide (i j l : Fin 8) := decide (i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3 ∨ l = 2 ∨ l = 3)

def covered (s : Bool) (i : Fin 8) : Prop := i = 2 ∨ i = 3 → s = true

lemma coverage (i j l : Fin 8) :
    covered (wide i j l) i ∧ covered (wide i j l) j ∧ covered (wide i j l) l := by
  simp only [covered,wide,decide_eq_true_eq]
  tauto

def slot (i : Fin 8) := Light.mask i 0 0

section polynomials
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

/-- The common survival is stored as horizon/width. -/
def width (m : Sheet) (q : α) := if m.t.band = 0 then one else kF q
def shrink (m : Sheet) (q : α) := if m.t.band = 0 then kF q else one
def horizon (m : Sheet) (q d : α) :=
  if m.t.band = 0 then lowY q d else bandY m.t q d
def debit (m : Sheet) (q d : α) (e : ℕ) :=
  if m.t.band = 0 then
    match e with
    | 0 => zeroF
    | 1 => lowY q d-L
    | _ => cap0 (lowY q d)
  else Light.fee m q d e

/-- Scale of survival and inactivity. It contains no factor h. -/
def prior (s : Bool) (m : Sheet) (q t : α) :=
  if s then kF q*denomF q t else width m q
def shift (s : Bool) (m : Sheet) (q t : α) :=
  if s then shrink m q*denomF q t else one
def surv (s : Bool) (m : Sheet) (q t : α) (i : Fin 8) :=
  let r := prior s m q t
  match i.val with
  | 0 => r
  | 1 => r*(one-nF q)
  | 2 => r-nF q*(halfF*t*denomF q t)
  | 3 => r-nF q*joinF q t
  | _ => r*(one-nF q*extraF q)
def idle (s : Bool) (m : Sheet) (q t : α) (i : Fin 8) :=
  let r := prior s m q t
  let a := r*(one-nF q*extraF q-q*(hF q-bF q*ggF one q))
  match i.val with
  | 1 => r*(one-kF q)
  | 3 => surv s m q t i-liveF q*jointV q t
  | 5 => a
  | 7 => a
  | _ => surv s m q t i

def spare (i : Fin 8) (q t : α) := if (slot i).seam then one else denomF q t
def needed (i : Fin 8) (q : α) := Light.H (slot i) q
def multiplier (i j l : Fin 8) (q : α) := needed i q*needed j q*needed l q
def priceScale (s : Bool) (m : Sheet) (q t : α) (i j l : Fin 8) :=
  if s then
    pw (width m q) 2*pw (kF q) 7*pw (denomF q t) 4*spare i q t*spare j q t*spare l q t
  else pw (width m q) 9

/-- Evaluate the homogeneous tail by Horner's rule. -/
def tail (x r : α) :=
  let a := cst 293916543 49999999999*x-cst 40166469 999999999*r
  let b := a*x+cst 20186985777 249999999999*pw r 2
  let c := b*x-cst 21612213 999999999*pw r 3
  let d := c*x-cst 1944769519 49999999999*pw r 4
  let e := d*x+cst 45939033 999999999*pw r 5
  let f := e*x-cst 21021021021 49999999999*pw r 6
  f*x+cst 62711768229 124999999999*pw r 7

def cost (r Y x y z : α) :=
  let u := meanF Y x y z
  pw u 4*pw r 3 - tail (cst 50 20*(r-u)) r -
    (cst 1 9*r+cst 3 9*(u-cst 29 49*r))*sqF u Y x y z*pw r 4

def gift (m : Sheet) (q d r x y z : α) (f : Bool) :=
  if m.theta = 0 then zeroF else
    let Y := lowY q d
    let C := if f then L else Y-cap0 Y
    let a := r*L
    part m*quarter Y C*(L*L)*pw r 6*((x-a)+(y-a)+(z-a))

/-- At the upper endpoint, an entirely scaled bill omits the high-degree loss at Z. -/
def net (m : Sheet) (q d D Y Z r x y z : α) (e : ℕ) :=
  let start := D*(Z*(x*y*z)*pw r 3-(delF m.t.br+cst 21 999999999)*pw r 7)
  let bill := if e = 0 then
    (if m.theta = 0 then zeroF else part m*D*cost r Z x y z) +
      (one-part m)*Y*cst 50 28*cost r (r*L) x y z
    else D*cost r Z x y z
  start - bill + D*gift m q d r x y z (decide (e ≤ 1))

def balance (m : Sheet) (q d w g D Y Z r x y z a b c due : α) (e : ℕ) :=
  let P := x*y*z
  let Q := a*b*c
  let read := if e = 0 then zeroF else due*mixT w P Q (jointF one x y z a b c)
  gain w g*(Y*net m q d D Y Z r x y z e) + gapF m.t.br one w *
    (D*pw r 4*(read-Y*KF one w*(P-Q)))

def edge (s : Bool) (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := angle m
  let y := horizon m q d
  let x := surv s m q t
  let b := idle s m q t
  let row := fun f => Light.row (slot f) q t f
  let fee := SlopeFast.project m u v (row i) (row j) (row l)
  multiplier i j l q * balance m q d w (gammaAt m.t u)
    (width m q) y (shift s m q t*y) (prior s m q t)
    (x i) (x j) (x l) (b i) (b j) (b l) (debit m q d e) e -
    gapF m.t.br one w*JF one w*(priceScale s m q t i j l*fee)

def last (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  let f := edge (wide i j l) m u v w i j l
  if m.t.band = 2 ∧ e ≠ 0 then
    let q := qAt m.t u
    let d := dAt m.t v
    let b := readF m.t q d
    b*f 1+(bandY m.t q d-b-kF q*L)*f 0
  else f e
end polynomials

variable {s : Bool} {i j l : Fin 8}

lemma width_eq (m : Sheet) (q : ℝ) : kF q = shrink m q*width m q := by
  by_cases h : m.t.band = 0 <;> simp [shrink,width,h,one_eq]

lemma horizon_eq (m : Sheet) (q d : ℝ) :
    bandY m.t q d = shrink m q*horizon m q d := by
  by_cases h : m.t.band = 0
  · simp only [horizon,shrink,h,↓reduceIte,bandY,lowY,act,interp,lowF,one_eq]
    ring
  · simp [shrink,horizon,h,one_eq]

lemma debit_eq (m : Sheet) (q d : ℝ) (e : ℕ) :
    Light.fee m q d e = shrink m q*debit m q d e := by
  by_cases h : m.t.band = 0
  · have hy := horizon_eq m q d
    simp only [horizon,shrink,h,↓reduceIte] at hy
    match e with
    | 0 => simp [debit,Light.fee,zero_eq,h]
    | 1 => simp [debit,Light.fee,h,hy,shrink]; ring
    | _+2 => simp [debit,Light.fee,h,readF,shrink]
  · simp [debit,shrink,h,one_eq]

def scale (s : Bool) (m : Sheet) (q t : ℝ) :=
  (if s then 1 else shrink m q*denomF q t)*hF q
def residual (i : Fin 8) (q : ℝ) := if (slot i).live then 1 else hF q
def divisor (s : Bool) (m : Sheet) (q t : ℝ) (i j l : Fin 8) :=
  let C := shrink m q
  C^2*(if s then 1 else C*denomF q t)^7*hF q^4*(residual i q*residual j q*residual l q)

lemma scale_eq (s : Bool) (m : Sheet) (q t : ℝ) :
    globalF q t = scale s m q t*prior s m q t := by
  cases s <;> simp [globalF,scale,prior,axis]
  · rw [width_eq m q]; ring
  · ring

lemma shift_eq (s : Bool) (m : Sheet) (q t d : ℝ) :
    axis q t*bandY m.t q d = scale s m q t*(shift s m q t*horizon m q d) := by
  rw [horizon_eq]
  cases s <;> simp [shift,axis,scale,one_eq] <;> ring

lemma mass_eq (hi : covered s i) (m : Sheet) (q t : ℝ) :
    alive q t i = scale s m q t*surv s m q t i ∧
    inert q t i = scale s m q t*idle s m q t i := by
  by_cases h : i = 2 ∨ i = 3
  · have hs := hi h
    rcases h with rfl|rfl <;> constructor <;>
      norm_num [inert,alive,surv,idle,prior,scale,hs,basisF,obsF,globalF,axis,zero_eq] <;> ring
  have m1 := scale_eq s m q t
  have m2 (x : ℝ) : scale s m q t*(prior s m q t*x) = globalF q t*x := by rw [←mul_assoc,←m1]
  have hs : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;>
    norm_num [inert,alive,surv,idle,basisF,obsF,zero_eq,one_eq,m2,←m1] <;>
    simp only [globalF,axis,maxF,lowF,kF,liveF,one_eq] <;> ring

lemma row_eq (i : Fin 8) (q t : ℝ) :
    basisF q t i = fun j => Light.factor (slot i) q t*Light.row (slot i) q t i j :=
  Light.row_factor (Light.fits_mask i 0 0).1 q t

lemma h_prod (i : Fin 8) (q : ℝ) : residual i q*needed i q = hF q := by
  cases e : (slot i).live <;> simp [e,residual,needed,Light.H,one_eq]

lemma price_prod (i : Fin 8) (q t : ℝ) :
    Light.factor (slot i) q t = spare i q t*residual i q := by
  simp [Light.factor,spare,residual,one_eq]

lemma multiplier_eq (s : Bool) (m : Sheet) (q t : ℝ) (i j l : Fin 8) :
    divisor s m q t i j l*multiplier i j l q = (shrink m q)^2*(scale s m q t)^7 := by
  unfold divisor multiplier scale
  calc
    _ = shrink m q^2*(if s then 1 else shrink m q*denomF q t)^7*hF q^4*
        (residual i q*needed i q)*(residual j q*needed j q)*(residual l q*needed l q) := by ring
    _ = _ := by rw [h_prod,h_prod,h_prod]; ring

lemma spare_eq (hi : covered false i) (q t : ℝ) : spare i q t = denomF q t := by
  have hn : i ≠ 3 := by intro h; exact Bool.false_ne_true (hi (Or.inr h))
  simp [spare,slot,Light.mask,hn]

lemma priceScale_eq (hi : covered s i) (hj : covered s j) (hl : covered s l)
    (m : Sheet) (q t : ℝ) :
    divisor s m q t i j l*priceScale s m q t i j l =
      kF q^9*axis q t^4*(Light.factor (slot i) q t*Light.factor (slot j) q t*
        Light.factor (slot l) q t) := by
  simp only [divisor,priceScale,pw_real,axis,price_prod]
  cases s with
  | false =>
    rw [spare_eq hi,spare_eq hj,spare_eq hl,width_eq m q]
    simp only [Bool.false_eq_true,↓reduceIte]
    ring
  | true =>
    simp only [↓reduceIte]
    rw [width_eq m q]
    ring

lemma tail_eq (x r : ℝ) : tail x r = tailF x r := by
  simp only [tail,tailF,pw_real]
  ring

lemma score_eq (br : Bool) (r Z x y z : ℝ) :
    scoreF br r Z x y z = Z*(x*y*z)*pw r 3-(delF br+cst 21 999999999)*pw r 7-cost r Z x y z := by
  simp only [scoreF,cost,tail_eq]
  ring

lemma loss_eq (r Z x y z : ℝ) : lossF r Z x y z = cost r Z x y z := by
  rw [lossF,score_eq]
  ring

lemma gift_eq (m : Sheet) (q d r x y z : ℝ) (f : Bool) :
    correction m q d r x y z f = kF q*gift m q d r x y z f := by
  unfold correction gift
  split <;> (try simp only [zero_eq]) <;> ring

lemma gift_scale (m : Sheet) (s q d r x y z : ℝ) (f : Bool) :
    gift m q d (s*r) (s*x) (s*y) (s*z) f = s^7*gift m q d r x y z f := by
  unfold gift
  split <;> simp only [pw_real,zero_eq] <;> ring

lemma net_eq (m : Sheet) (q d D Y Z r x y z : ℝ) (e : ℕ) :
    net m q d D Y Z r x y z e =
    D*scoreF m.t.br r Z x y z + D*gift m q d r x y z (decide (e ≤ 1)) +
    (if e = 0 then
      (one-part m)*(D*lossF r Z x y z-Y*cst 50 28*lossF r (r*L) x y z)
     else 0) := by
  by_cases h : e = 0
  · by_cases t : m.theta = 0
    · have hp : (part m:ℝ) = 0 := by norm_num [part,cst,t]
      simp only [net,score_eq,loss_eq,h,t,hp,↓reduceIte,one_eq,zero_eq]
      ring
    · simp only [net,score_eq,loss_eq,h,t,↓reduceIte,one_eq]
      ring
  · simp only [net,score_eq,h,↓reduceIte]
    ring

lemma net_scale (m : Sheet) (C F q d D Y Z r x y z : ℝ) (e : ℕ) :
    net m q d (C*D) (C*Y) (F*Z) (F*r) (F*x) (F*y) (F*z) e =
    C*F^7*net m q d D Y Z r x y z e := by
  simp only [net_eq,mul_assoc F r,Light.score_smul,Light.loss_smul,gift_scale]
  split <;> ring

lemma balance_scale (m : Sheet) (C F q d w g D Y Z r x y z a b c due : ℝ) (e : ℕ) :
    balance m q d w g (C*D) (C*Y) (F*Z) (F*r) (F*x) (F*y) (F*z) (F*a) (F*b) (F*c)
      (C*due) e = C^2*F^7*balance m q d w g D Y Z r x y z a b c due e := by
  simp only [balance,net_scale,Light.joint_smul,pw_real,zero_eq,mixT]
  split <;> ring

lemma gross_eq (m : Sheet) (q d w g mu r x y z a b c price : ℝ) (e : ℕ) :
    Light.gross m q d w g mu r x y z a b c price (Light.fee m q d e) e =
      balance m q d w g (kF q) (bandY m.t q d) (mu*bandY m.t q d) r x y z a b c
        (Light.fee m q d e) e -
      gapF m.t.br one w*JF one w*(pw (kF q) 9*pw mu 4*price) := by
  by_cases h : e = 0
  · subst e
    simp only [Light.gross,balance,net_eq,gift_eq,Light.fee,↓reduceIte,zero_eq]
    ring
  · simp only [Light.gross,balance,net_eq,gift_eq,h,↓reduceIte]
    ring

lemma edge_factor (hi : covered s i) (hj : covered s j) (hl : covered s l)
    (m : Sheet) (u v w : ℝ) (e : ℕ) :
    edgeF m u v w i j l e = divisor s m (qAt m.t u) (angle m) i j l*edge s m u v w i j l e := by
  let q := qAt m.t u
  let d := dAt m.t v
  let t := (angle m : ℝ)
  have price (p : ℝ) :
      pw (kF q) 9*pw (axis q t) 4*
          (Light.factor (slot i) q t*Light.factor (slot j) q t*Light.factor (slot l) q t*p) =
      divisor s m q t i j l*(priceScale s m q t i j l*p) := by
    rw [pw_real,pw_real,←mul_assoc,←priceScale_eq hi hj hl m q t,mul_assoc]
  change Light.gross m q d w (gammaAt m.t u) (axis q t) (globalF q t)
    (alive q t i) (alive q t j) (alive q t l) (inert q t i) (inert q t j) (inert q t l)
    (target m u v (basisF q t i) (basisF q t j) (basisF q t l)) (Light.fee m q d e) e = _
  rw [gross_eq,row_eq i,row_eq j,row_eq l,Light.target_smul,price,shift_eq s,scale_eq s,
    (mass_eq hi m q t).1,(mass_eq hj m q t).1,(mass_eq hl m q t).1,
    (mass_eq hi m q t).2,(mass_eq hj m q t).2,(mass_eq hl m q t).2,debit_eq,horizon_eq,
    width_eq m q,balance_scale,←multiplier_eq s m q t i j l]
  simp only [edge,SlopeFast.project_eq]
  ring

lemma last_factor (m : Sheet) (u v w : ℝ) (i j l : Fin 8) (e : ℕ) :
    endF m u v w i j l e =
      divisor (wide i j l) m (qAt m.t u) (angle m) i j l*last m u v w i j l e := by
  obtain ⟨a,b,c⟩ := coverage i j l
  unfold endF last
  dsimp only
  split <;> simp only [edge_factor a b c] <;> ring

lemma divisor_nn {m : Sheet} (hm : Light.admissible m = true) {u : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1)
    (s : Bool) (i j l : Fin 8) :
    0 ≤ divisor s m (qAt m.t u) (angle m) i j l := by
  let q := qAt m.t u
  have hp : 0 ≤ hF q := by
    simpa [Light.factor] using Light.factor_nn hm ul uu ⟨true,false⟩
  have ep : 0 ≤ denomF q (angle m) := by
    simpa [Light.factor] using Light.factor_nn hm ul uu ⟨false,true⟩
  have kp : 0 ≤ kF q := by
    rw [kF_eq,ClockEcho.dg]
    nlinarith only [sq_nonneg (q+59/461)]
  have cp : 0 ≤ shrink m q := by
    unfold shrink; split
    · exact kp
    · rw [one_eq]; exact zero_le_one
  have fp : 0 ≤ (if s then 1 else shrink m q*denomF q (angle m)) := by
    split; exact zero_le_one; exact mul_nonneg cp ep
  have rp (a : Fin 8) : 0 ≤ residual a q := by
    unfold residual; split; exact zero_le_one; exact hp
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg fp _)) (pow_nonneg hp _))
    (mul_nonneg (mul_nonneg (rp i) (rp j)) (rp l))

section
variable {α γ : Type} [Add α] [Sub α] [Mul α] [Cst α] [Add γ] [Sub γ] [Mul γ] [Cst γ] (φ : Hm α γ)
attribute [local simp] map_interp map_q map_d map_angle map_k map_n map_live map_lowY
  map_bandY map_readF map_cut map_del Light.map_H Light.map_row SlopeFast.map_project Light.map_fee

@[local simp] lemma map_width (m q) : φ.f (width m q) = width m (φ.f q) := by
  unfold width; split <;> simp
@[local simp] lemma map_shrink (m q) : φ.f (shrink m q) = shrink m (φ.f q) := by
  unfold shrink; split <;> simp
@[local simp] lemma map_horizon (m q d) : φ.f (horizon m q d) = horizon m (φ.f q) (φ.f d) := by
  unfold horizon; split <;> simp
@[local simp] lemma map_debit (m q d e) : φ.f (debit m q d e) = debit m (φ.f q) (φ.f d) e := by
  unfold debit
  split
  · split <;> simp [zeroF,L,cap0,capF]
  · simp
@[local simp] lemma map_denom (q t) : φ.f (denomF q t) = denomF (φ.f q) (φ.f t) := by
  simp [denomF,bF,hF,ggF]
@[local simp] lemma map_prior (s m q t) : φ.f (prior s m q t) = prior s m (φ.f q) (φ.f t) := by
  unfold prior; split <;> simp
@[local simp] lemma map_shift (s m q t) : φ.f (shift s m q t) = shift s m (φ.f q) (φ.f t) := by
  unfold shift; split <;> simp
@[local simp] lemma map_surv (s m q t i) :
    φ.f (surv s m q t i) = surv s m (φ.f q) (φ.f t) i := by
  fin_cases i <;> norm_num [surv,halfF,extraF,ggF,joinF]
@[local simp] lemma map_idle (s m q t i) :
    φ.f (idle s m q t i) = idle s m (φ.f q) (φ.f t) i := by
  fin_cases i <;> norm_num [idle,extraF,ggF,joinF,jointV,bF,hF]
@[local simp] lemma map_spare (i q t) : φ.f (spare i q t) = spare i (φ.f q) (φ.f t) := by
  unfold spare; split <;> simp
@[local simp] lemma map_multiplier (i j l q) :
    φ.f (multiplier i j l q) = multiplier i j l (φ.f q) := by
  simp [multiplier,needed]
@[local simp] lemma map_priceScale (s m q t i j l) :
    φ.f (priceScale s m q t i j l) = priceScale s m (φ.f q) (φ.f t) i j l := by
  unfold priceScale; split <;> simp
@[local simp] lemma map_tail (x r) : φ.f (tail x r) = tail (φ.f x) (φ.f r) := by
  simp [tail]
@[local simp] lemma map_cost (r Y x y z) :
    φ.f (cost r Y x y z) = cost (φ.f r) (φ.f Y) (φ.f x) (φ.f y) (φ.f z) := by
  simp [cost,meanF,sqF]
@[local simp] lemma map_gift (m q d r x y z f) :
    φ.f (gift m q d r x y z f) =
    gift m (φ.f q) (φ.f d) (φ.f r) (φ.f x) (φ.f y) (φ.f z) f := by
  cases f <;> by_cases h : m.theta = 0 <;>
    simp [h,gift,quarter,part,L,zeroF,halfF,cap0,capF,accel0]
@[local simp] lemma map_net (m q d D Y Z r x y z e) :
    φ.f (net m q d D Y Z r x y z e) = net m (φ.f q) (φ.f d) (φ.f D) (φ.f Y)
      (φ.f Z) (φ.f r) (φ.f x) (φ.f y) (φ.f z) e := by
  by_cases h : m.theta = 0 <;> by_cases he : e = 0 <;> simp [net,h,he,part,zeroF,L]
@[local simp] lemma map_balance (m q d w g D Y Z r x y z a b c due e) :
    φ.f (balance m q d w g D Y Z r x y z a b c due e) =
      balance m (φ.f q) (φ.f d) (φ.f w) (φ.f g) (φ.f D) (φ.f Y) (φ.f Z) (φ.f r)
        (φ.f x) (φ.f y) (φ.f z) (φ.f a) (φ.f b) (φ.f c) (φ.f due) e := by
  unfold balance; dsimp only
  split <;> simp [zeroF,gain,velocity,jointF,mixT,KF,JF,slowF,capF,gapF]
@[local simp] lemma map_edge (s m u v w i j l e) :
    φ.f (edge s m u v w i j l e) = edge s m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  simp [edge,gammaAt,gapF,JF,slowF,capF]
@[local simp] lemma map_last (m u v w i j l e) :
    φ.f (last m u v w i j l e) = last m (φ.f u) (φ.f v) (φ.f w) i j l e := by
  unfold last; dsimp only; split <;> simp [L]

def sample (m : Sheet) (u v z : α) (i j l : Fin 8) (e : ℕ) (a b : ℤ) :=
  last m u v (fastAt a b z) i j l e

lemma map_sample (m u v z i j l e a b) :
    φ.f (sample m u v z i j l e a b) = sample m (φ.f u) (φ.f v) (φ.f z) i j l e a b := by
  simp [sample,fastAt]
end

open ClockArea

/-- Candidate sizes for packed evaluation. All three limits are checked by the evaluator. -/
def dims (m : Sheet) (i j l : Fin 8) (e : ℕ) : ℕ × ℕ × ℕ :=
  let cheap := decide (e = 0 ∧ m.theta = 0)
  if m.t.band = 0 then
    if wide i j l then (2528,106,if cheap then 4 else 9)
    else (1344,52,if cheap then 4 else 9)
  else
    if wide i j l then (2464,104,if cheap then 3 else 10)
    else (1504,61,if cheap then 3 else 10)

def terminalCheck (m : Sheet) (i j l : Fin 8) (e : ℕ) (a b : ℤ) : Bool :=
  let k := dims m i j l e
  let r := bitsR k.1 k.2.1 k.2.2
  Light.admissible m &&
    (sample m (ClockArea.fst r) (ClockArea.snd r) (ClockArea.thd r) i j l e a b).p.good

lemma terminalCheck_true {m : Sheet} {i j l : Fin 8} {e : ℕ} {a b : ℤ}
    (h : terminalCheck m i j l e a b = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z (.last i j l e a b) := by
  simp only [terminalCheck,Bool.and_eq_true] at h
  let k := dims m i j l e
  let hv := vR k.1 k.2.1 k.2.2
  let c := sample m (first hv) (second hv) (third hv) i j l e a b
  have good : c.m.p.good = true := by
    have eqn := map_sample (asPoly hv) m (first hv) (second hv) (third hv) i j l e a b
    exact (congrArg (fun f => f.p.good) eqn).trans h.2
  have eqn := map_sample (asReal hv u v z) m (first hv) (second hv) (third hv) i j l e a b
  rw [read,last_factor]
  exact mul_nonneg (divisor_nn h.1 ul uu _ _ _ _) ((c.nonneg good ul uu vl vu zl zu).trans_eq eqn)

def inspect (m : Sheet) (t : Task) : Bool :=
  match t with
  | .last i j l e a b => terminalCheck m i j l e a b
  | _ => Light.inspect m t

lemma inspect_true {m : Sheet} {t : Task} (h : inspect m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  cases t with
  | last i j l e a b => exact terminalCheck_true h ul uu vl vu zl zu
  | _ => exact Light.inspect_true h ul uu vl vu zl zu

end
end ClockGrid.LeanerMatrix
end

open ClockGrid.LeanerMatrix ClockGrid in
theorem condorcet_clock_projected_rectangle {m : Sheet} {t : Task} (h : ClockGrid.LeanerMatrix.inspect m t = true)
    {u v z : ℝ} (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1) :
    0 ≤ read m u v z t := by
  exact ClockGrid.LeanerMatrix.inspect_true h ul uu vl vu zl zu
