import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInternalLiftFrame
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthRowGain
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_internal_moment_transfer

Topic: elementary_number_theory   Node: 0efead699735

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Moving an internal bit at unrestricted orders on the half-grid.

For two triples of lift polynomials, form the first moment vector plus w times the second in Z/64, with constant coordinate one. The packed linear maps for any finite word carry it to the same combination of the updated triples from any common control.
-/

namespace DiatomicSlot.Pack
open DiatomicLong (radix slot)
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

abbrev R := ZMod 64

def dot (t : Fin 85 → R) (x : ℕ) : R :=
  ∑ i, (slot x i.val : R) * t i

def masks : ℕ → ℕ
  | 0 => 0
  | n+1 => 63 + radix * masks n

def constantmask : ℕ :=
  0x3f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f

def clean (x : ℕ) := Nat.land x constantmask
def add (x y : ℕ) := clean (Nat.add (clean x) (clean y))
def scale (c x : ℕ) := clean (Nat.mul (Nat.mod c 64) (clean x))
def unit (i : ℕ) := (2:ℕ)^(24*i)

noncomputable def blend (w : ℕ) (rs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun r _ k b => add (scale b r) (k (Nat.div b 64))) rs w

lemma clean_def (x : ℕ) : clean x = x &&& constantmask := rfl
lemma add_def (x y : ℕ) : add x y = clean (clean x + clean y) := rfl
lemma scale_def (c x : ℕ) : scale c x = clean ((c%64)*clean x) := rfl
lemma blend_cons (w r : ℕ) (rs : List ℕ) :
    blend w (r::rs) = add (scale w r) (blend (w/64) rs) := rfl

lemma slot_masks (n i : ℕ) : slot (masks n) i = if i<n then 63 else 0 := by
  induction n generalizing i with
  | zero => simp [masks,slot]
  | succ n ih =>
    cases i with
    | zero => rw [DiatomicLong.head,masks,Nat.add_mul_mod_self_left]; simp [radix]
    | succ i =>
      rw [DiatomicLong.tail,masks,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        show 63/radix=0 by decide,zero_add,ih]
      simp

lemma slot_clean (x i : ℕ) : slot (clean x) i = if i<85 then slot x i % 64 else 0 := by
  have hmask : constantmask = masks 85 := by decide +kernel
  have e : slot (clean x) i = slot x i &&& slot (masks 85) i := by
    simp only [slot,clean_def,hmask,radix,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [e,slot_masks]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod _ 6
  · exact Nat.and_zero _

lemma bound (x i : ℕ) : slot (clean x) i < 2048 := by
  rw [slot_clean]
  split
  · exact lt_trans (Nat.mod_lt _ (by decide : 0<64)) (by decide)
  · decide

lemma dot_zero (t : Fin 85 → R) : dot t 0 = 0 := by
  simp [dot,slot]

lemma dot_clean (t : Fin 85 → R) (x : ℕ) : dot t (clean x) = dot t x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [slot_clean,if_pos i.isLt,ZMod.natCast_mod]

lemma dot_add (t : Fin 85 → R) (x y : ℕ) : dot t (add x y) = dot t x + dot t y := by
  rw [← dot_clean t x,← dot_clean t y,add_def,dot_clean]
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs := DiatomicLong.sumSlots (clean x) (clean y) 1 i.val (by decide) (bound x) (bound y)
  simp only [one_mul] at hs
  rw [hs,Nat.cast_add,add_mul]

lemma dot_scale (t : Fin 85 → R) (c x : ℕ) : dot t (scale c x) = (c:R) * dot t x := by
  rw [← dot_clean t x,scale_def,dot_clean]
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs := DiatomicLong.sumSlots 0 (clean x) (c%64) i.val (by omega)
    (by intro j; simp [slot]) (bound x)
  rw [zero_add,show slot 0 i.val = 0 by simp [slot],zero_add] at hs
  rw [hs,Nat.cast_mul,ZMod.natCast_mod,mul_assoc]

lemma slot_unit (i j : ℕ) : slot (unit i) j = if i=j then 1 else 0 := by
  rw [show unit i = radix^i from pow_mul 2 24 i]
  rcases lt_trichotomy i j with h|h|h
  · rw [if_neg h.ne,slot,Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<radix) h)]
    exact Nat.zero_mod _
  · subst j
    rw [if_pos rfl,slot,Nat.div_self (pow_pos (by decide : 0<radix) _)]
    decide
  · rw [if_neg h.ne',← DiatomicLong.lower i _ j h,Nat.mod_self]
    simp [slot]

lemma dot_unit (t : Fin 85 → R) (i : ℕ) (hi : i<85) : dot t (unit i) = t ⟨i,hi⟩ := by
  unfold dot
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin 85)]
  · simp [slot_unit]
  · intro j _ hj
    rw [slot_unit,if_neg (show i≠j.val from fun h => hj (Fin.ext h.symm))]
    simp
  · simp

lemma blend_zero (t : Fin 85 → R) (w : ℕ) (rows : List ℕ)
    (h : ∀ r ∈ rows, dot t r = 0) : dot t (blend w rows) = 0 := by
  induction rows generalizing w with
  | nil => exact dot_zero _
  | cons r rs ih =>
    rw [blend_cons,dot_add,dot_scale,h r (by simp),ih _ (fun s hs => h s (by simp [hs])),mul_zero,zero_add]

end DiatomicSlot.Pack

namespace DiatomicSlot.Move
open DiatomicPair DiatomicLift DiatomicOrigin
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
local notation "M" => DiatomicOrigin.M
lemma subAppend (p q : List ℕ) (j : ℕ) : subs j (p++q) = subs j p ++ subs j q := by simp [subs]
lemma mAppL (p q r : List ℕ) (i : ℕ) :
    M (p++q) r i = M p r i + M q r i := S_app _ _ _
lemma mAppR (p q r : List ℕ) (i : ℕ) :
    M r (p++q) i = M r p i + M r q i := by simp only [DiatomicOrigin.M,L,S_app,S_add]
lemma mMultL (j : ℕ) (p q : List ℕ) (i : ℕ) :
    M (copies j p) q i = j*M p q i := S_copies _ _ _
lemma mMultR (j : ℕ) (p q : List ℕ) (i : ℕ) :
    M p (copies j q) i = j*M p q i := by simp only [DiatomicOrigin.M,L,S_copies,S_mul]
lemma mXY (p q : List ℕ) (i j l : ℕ) :
    M (subs j p) (subs l q) i = N p q (i+(j+l)) := by
  have e (x y : ℕ) : 2*x+j+(2*y+l)+i = 2*(x+y)+(i+(j+l)) := by omega
  simp only [DiatomicOrigin.M,N,L,S_subs,e]
lemma mxE (p q : List ℕ) (i : ℕ) : M (E p) q i =
    M (subs 2 p) q i + M (subs 3 p) q i + M (subs 4 p) q i := by
  simp only [DiatomicOrigin.M,L,S_E,S_subs,S_add]
lemma myE (p q : List ℕ) (i : ℕ) : M q (E p) i =
    M q (subs 2 p) i + M q (subs 3 p) i + M q (subs 4 p) i := by
  simp only [DiatomicOrigin.M,L,S_E,S_subs,S_add]
lemma toO (p q : List ℕ) : O p q = subs 0 p ++ subs 0 q := by simp [O,subs]

lemma leftww (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).w (p.left z).w l =
      1 * N p.w p.w (l+0) +
      2 * N p.w p.u (l+2) +
      2 * N p.w p.u (l+3) +
      2 * N p.w p.u (l+4) +
      1 * N p.u p.u (l+4) +
      2 * N p.u p.u (l+5) +
      3 * N p.u p.u (l+6) +
      2 * N p.u p.u (l+7) +
      1 * N p.u p.u (l+8) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma leftwu (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).w (p.left z).u l =
      5 * N p.w p.u (l+2) +
      (5+(2*(z.d:ℤ))) * N p.w p.u (l+3) +
      (5+(2*(z.d:ℤ))+(2*(z.d:ℤ))) * N p.w p.u (l+4) +
      2 * N p.w p.w (l+0) +
      (2*(z.d:ℤ)) * N p.w p.w (l+1) +
      (2*(z.d:ℤ)) * N p.w p.w (l+2) +
      3 * N p.u p.u (l+4) +
      6 * N p.u p.u (l+5) +
      9 * N p.u p.u (l+6) +
      6 * N p.u p.u (l+7) +
      ((2*(z.d:ℤ))+(2*(z.d:ℤ))) * N p.w p.u (l+5) +
      3 * N p.u p.u (l+8) +
      (2*(z.d:ℤ)) * N p.w p.u (l+6) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma leftwv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).w (p.left z).v l =
      (3+2*(z.c:ℤ)) * N p.w p.u (l+0) +
      (1+2*(z.c:ℤ)) * N p.w p.v (l+0) +
      2 * N p.w p.u (l+2) +
      (2*(z.f:ℤ)) * N p.w p.u (l+3) +
      2 * N p.w p.u (l+4) +
      (2*(z.d:ℤ)) * N p.w p.u (l+6) +
      (3+2*(z.c:ℤ)) * N p.u p.u (l+2) +
      (1+2*(z.c:ℤ)) * N p.u p.v (l+2) +
      (2+(3+2*(z.c:ℤ))) * N p.u p.u (l+4) +
      (2+(2*(z.f:ℤ))) * N p.u p.u (l+5) +
      (4+(2*(z.f:ℤ))) * N p.u p.u (l+6) +
      (2+(2*(z.d:ℤ))) * N p.u p.u (l+8) +
      (3+2*(z.c:ℤ)) * N p.u p.u (l+3) +
      (1+2*(z.c:ℤ)) * N p.u p.v (l+3) +
      (2+(2*(z.f:ℤ))) * N p.u p.u (l+7) +
      (2*(z.d:ℤ)) * N p.u p.u (l+9) +
      (1+2*(z.c:ℤ)) * N p.u p.v (l+4) +
      (2*(z.d:ℤ)) * N p.u p.u (l+10) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma leftuu (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).u (p.left z).u l =
      (3*3) * N p.u p.u (l+4) +
      ((3*3)+(3*3)) * N p.u p.u (l+5) +
      ((3*3)+(3*3)+(3*3)) * N p.u p.u (l+6) +
      ((3*2)+(2*3)) * N p.w p.u (l+2) +
      ((3*(2*(z.d:ℤ)))+(3*2)+(2*3)+((2*(z.d:ℤ))*3)) * N p.w p.u (l+3) +
      ((3*(2*(z.d:ℤ)))+(3*(2*(z.d:ℤ)))+(3*2)+(2*3)+((2*(z.d:ℤ))*3)+((2*(z.d:ℤ))*3)) * N p.w p.u (l+4) +
      ((3*3)+(3*3)) * N p.u p.u (l+7) +
      ((3*(2*(z.d:ℤ)))+(3*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*3)+((2*(z.d:ℤ))*3)) * N p.w p.u (l+5) +
      (3*3) * N p.u p.u (l+8) +
      ((3*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*3)) * N p.w p.u (l+6) +
      (2*2) * N p.w p.w (l+0) +
      ((2*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*2)) * N p.w p.w (l+1) +
      ((2*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*2)) * N p.w p.w (l+2) +
      (((2*(z.d:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(2*(z.d:ℤ)))) * N p.w p.w (l+3) +
      ((2*(z.d:ℤ))*(2*(z.d:ℤ))) * N p.w p.w (l+4) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma leftuv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).u (p.left z).v l =
      (3*(3+2*(z.c:ℤ))) * N p.u p.u (l+2) +
      (3*(1+2*(z.c:ℤ))) * N p.u p.v (l+2) +
      ((3*2)+(3*(3+2*(z.c:ℤ)))) * N p.u p.u (l+4) +
      ((3*(2*(z.f:ℤ)))+(3*2)) * N p.u p.u (l+5) +
      ((3*2)+(3*(2*(z.f:ℤ)))+(3*2)) * N p.u p.u (l+6) +
      ((3*(2*(z.d:ℤ)))+(3*2)) * N p.u p.u (l+8) +
      (3*(3+2*(z.c:ℤ))) * N p.u p.u (l+3) +
      (3*(1+2*(z.c:ℤ))) * N p.u p.v (l+3) +
      ((3*2)+(3*(2*(z.f:ℤ)))) * N p.u p.u (l+7) +
      (3*(2*(z.d:ℤ))) * N p.u p.u (l+9) +
      (3*(1+2*(z.c:ℤ))) * N p.u p.v (l+4) +
      (3*(2*(z.d:ℤ))) * N p.u p.u (l+10) +
      (2*(3+2*(z.c:ℤ))) * N p.w p.u (l+0) +
      (2*(1+2*(z.c:ℤ))) * N p.w p.v (l+0) +
      ((2*2)+((2*(z.d:ℤ))*(3+2*(z.c:ℤ)))) * N p.w p.u (l+2) +
      ((2*(2*(z.f:ℤ)))+((2*(z.d:ℤ))*2)) * N p.w p.u (l+3) +
      ((2*2)+((2*(z.d:ℤ))*(2*(z.f:ℤ)))+((2*(z.d:ℤ))*2)) * N p.w p.u (l+4) +
      ((2*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*2)) * N p.w p.u (l+6) +
      ((2*(z.d:ℤ))*(3+2*(z.c:ℤ))) * N p.w p.u (l+1) +
      ((2*(z.d:ℤ))*(1+2*(z.c:ℤ))) * N p.w p.v (l+1) +
      (((2*(z.d:ℤ))*2)+((2*(z.d:ℤ))*(2*(z.f:ℤ)))) * N p.w p.u (l+5) +
      ((2*(z.d:ℤ))*(2*(z.d:ℤ))) * N p.w p.u (l+7) +
      ((2*(z.d:ℤ))*(1+2*(z.c:ℤ))) * N p.w p.v (l+2) +
      ((2*(z.d:ℤ))*(2*(z.d:ℤ))) * N p.w p.u (l+8) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma leftvv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.left z).v (p.left z).v l =
      ((3+2*(z.c:ℤ))*(3+2*(z.c:ℤ))) * N p.u p.u (l+0) +
      (((3+2*(z.c:ℤ))*(1+2*(z.c:ℤ)))+((1+2*(z.c:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.v (l+0) +
      (((3+2*(z.c:ℤ))*2)+(2*(3+2*(z.c:ℤ)))) * N p.u p.u (l+2) +
      (((3+2*(z.c:ℤ))*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.u (l+3) +
      (((3+2*(z.c:ℤ))*2)+(2*2)+(2*(3+2*(z.c:ℤ)))) * N p.u p.u (l+4) +
      (((3+2*(z.c:ℤ))*(2*(z.d:ℤ)))+(2*2)+((2*(z.f:ℤ))*(2*(z.f:ℤ)))+(2*2)+((2*(z.d:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.u (l+6) +
      ((1+2*(z.c:ℤ))*(1+2*(z.c:ℤ))) * N p.v p.v (l+0) +
      (((1+2*(z.c:ℤ))*2)+(2*(1+2*(z.c:ℤ)))) * N p.u p.v (l+2) +
      (((1+2*(z.c:ℤ))*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*(1+2*(z.c:ℤ)))) * N p.u p.v (l+3) +
      (((1+2*(z.c:ℤ))*2)+(2*(1+2*(z.c:ℤ)))) * N p.u p.v (l+4) +
      (((1+2*(z.c:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(1+2*(z.c:ℤ)))) * N p.u p.v (l+6) +
      ((2*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*2)) * N p.u p.u (l+5) +
      ((2*(2*(z.d:ℤ)))+(2*2)+((2*(z.d:ℤ))*2)) * N p.u p.u (l+8) +
      (((2*(z.f:ℤ))*2)+(2*(2*(z.f:ℤ)))) * N p.u p.u (l+7) +
      (((2*(z.f:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(2*(z.f:ℤ)))) * N p.u p.u (l+9) +
      ((2*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*2)) * N p.u p.u (l+10) +
      ((2*(z.d:ℤ))*(2*(z.d:ℤ))) * N p.u p.u (l+12) := by
  simp only [Triple.left,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightww (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).w (p.right z).w l =
      1 * N p.u p.u (l+0) +
      2 * N p.u p.v (l+0) +
      2 * N p.u p.u (l+2) +
      2 * N p.u p.u (l+3) +
      3 * N p.u p.u (l+4) +
      1 * N p.v p.v (l+0) +
      2 * N p.u p.v (l+2) +
      2 * N p.u p.v (l+3) +
      2 * N p.u p.v (l+4) +
      2 * N p.u p.u (l+5) +
      3 * N p.u p.u (l+6) +
      2 * N p.u p.u (l+7) +
      1 * N p.u p.u (l+8) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightwu (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).w (p.right z).u l =
      (3+2*(z.c:ℤ)) * N p.u p.u (l+0) +
      ((1+2*(z.c:ℤ))+(3+2*(z.c:ℤ))) * N p.u p.v (l+0) +
      (2+(3+2*(z.c:ℤ))) * N p.u p.u (l+2) +
      ((2*(z.f:ℤ))+(3+2*(z.c:ℤ))) * N p.u p.u (l+3) +
      (4+(3+2*(z.c:ℤ))) * N p.u p.u (l+4) +
      (4+(2*(z.d:ℤ))+(2*(z.f:ℤ))) * N p.u p.u (l+6) +
      (1+2*(z.c:ℤ)) * N p.v p.v (l+0) +
      (2+(1+2*(z.c:ℤ))) * N p.u p.v (l+2) +
      ((2*(z.f:ℤ))+(1+2*(z.c:ℤ))) * N p.u p.v (l+3) +
      (2+(1+2*(z.c:ℤ))) * N p.u p.v (l+4) +
      (2*(z.d:ℤ)) * N p.u p.v (l+6) +
      (2+(2*(z.f:ℤ))) * N p.u p.u (l+5) +
      (2+(2*(z.d:ℤ))) * N p.u p.u (l+8) +
      (2+(2*(z.f:ℤ))) * N p.u p.u (l+7) +
      (2*(z.d:ℤ)) * N p.u p.u (l+9) +
      (2*(z.d:ℤ)) * N p.u p.u (l+10) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightwv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).w (p.right z).v l =
      (5+(2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.v (l+2) +
      (5+(2*(z.e:ℤ))) * N p.u p.v (l+3) +
      (8+(2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.v (l+4) +
      2 * N p.u p.u (l+0) +
      (2*(z.e:ℤ)) * N p.u p.u (l+1) +
      (2+(2*(z.e:ℤ))) * N p.u p.u (l+2) +
      4 * N p.u p.v (l+0) +
      ((2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.v (l+1) +
      (3+(2*(z.e:ℤ))) * N p.v p.v (l+2) +
      3 * N p.v p.v (l+3) +
      3 * N p.v p.v (l+4) +
      2 * N p.v p.v (l+0) +
      (2*(z.e:ℤ)) * N p.v p.v (l+1) +
      (6+(2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.v (l+5) +
      (9+(2*(z.e:ℤ))) * N p.u p.v (l+6) +
      (2+(2*(z.e:ℤ))) * N p.u p.u (l+3) +
      (2+(2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.u (l+4) +
      6 * N p.u p.v (l+7) +
      ((2*(z.e:ℤ))+(2*(z.e:ℤ))) * N p.u p.u (l+5) +
      3 * N p.u p.v (l+8) +
      (2*(z.e:ℤ)) * N p.u p.u (l+6) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightuu (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).u (p.right z).u l =
      ((3+2*(z.c:ℤ))*(3+2*(z.c:ℤ))) * N p.u p.u (l+0) +
      (((3+2*(z.c:ℤ))*(1+2*(z.c:ℤ)))+((1+2*(z.c:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.v (l+0) +
      (((3+2*(z.c:ℤ))*2)+(2*(3+2*(z.c:ℤ)))) * N p.u p.u (l+2) +
      (((3+2*(z.c:ℤ))*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.u (l+3) +
      (((3+2*(z.c:ℤ))*2)+(2*2)+(2*(3+2*(z.c:ℤ)))) * N p.u p.u (l+4) +
      (((3+2*(z.c:ℤ))*(2*(z.d:ℤ)))+(2*2)+((2*(z.f:ℤ))*(2*(z.f:ℤ)))+(2*2)+((2*(z.d:ℤ))*(3+2*(z.c:ℤ)))) * N p.u p.u (l+6) +
      ((1+2*(z.c:ℤ))*(1+2*(z.c:ℤ))) * N p.v p.v (l+0) +
      (((1+2*(z.c:ℤ))*2)+(2*(1+2*(z.c:ℤ)))) * N p.u p.v (l+2) +
      (((1+2*(z.c:ℤ))*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*(1+2*(z.c:ℤ)))) * N p.u p.v (l+3) +
      (((1+2*(z.c:ℤ))*2)+(2*(1+2*(z.c:ℤ)))) * N p.u p.v (l+4) +
      (((1+2*(z.c:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(1+2*(z.c:ℤ)))) * N p.u p.v (l+6) +
      ((2*(2*(z.f:ℤ)))+((2*(z.f:ℤ))*2)) * N p.u p.u (l+5) +
      ((2*(2*(z.d:ℤ)))+(2*2)+((2*(z.d:ℤ))*2)) * N p.u p.u (l+8) +
      (((2*(z.f:ℤ))*2)+(2*(2*(z.f:ℤ)))) * N p.u p.u (l+7) +
      (((2*(z.f:ℤ))*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*(2*(z.f:ℤ)))) * N p.u p.u (l+9) +
      ((2*(2*(z.d:ℤ)))+((2*(z.d:ℤ))*2)) * N p.u p.u (l+10) +
      ((2*(z.d:ℤ))*(2*(z.d:ℤ))) * N p.u p.u (l+12) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightuv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).u (p.right z).v l =
      (((3+2*(z.c:ℤ))*3)+((3+2*(z.c:ℤ))*(2*(z.e:ℤ)))+((1+2*(z.c:ℤ))*(2*(z.e:ℤ)))+(2*2)) * N p.u p.v (l+2) +
      (((3+2*(z.c:ℤ))*3)+(2*(2*(z.e:ℤ)))+((2*(z.f:ℤ))*2)) * N p.u p.v (l+3) +
      (((3+2*(z.c:ℤ))*3)+(2*3)+(2*(2*(z.e:ℤ)))+((2*(z.f:ℤ))*(2*(z.e:ℤ)))+(2*2)) * N p.u p.v (l+4) +
      ((3+2*(z.c:ℤ))*2) * N p.u p.u (l+0) +
      ((3+2*(z.c:ℤ))*(2*(z.e:ℤ))) * N p.u p.u (l+1) +
      (((3+2*(z.c:ℤ))*(2*(z.e:ℤ)))+(2*2)) * N p.u p.u (l+2) +
      (((3+2*(z.c:ℤ))*2)+((1+2*(z.c:ℤ))*2)) * N p.u p.v (l+0) +
      (((3+2*(z.c:ℤ))*(2*(z.e:ℤ)))+((1+2*(z.c:ℤ))*(2*(z.e:ℤ)))) * N p.u p.v (l+1) +
      (((1+2*(z.c:ℤ))*3)+((1+2*(z.c:ℤ))*(2*(z.e:ℤ)))) * N p.v p.v (l+2) +
      ((1+2*(z.c:ℤ))*3) * N p.v p.v (l+3) +
      ((1+2*(z.c:ℤ))*3) * N p.v p.v (l+4) +
      ((1+2*(z.c:ℤ))*2) * N p.v p.v (l+0) +
      ((1+2*(z.c:ℤ))*(2*(z.e:ℤ))) * N p.v p.v (l+1) +
      ((2*3)+((2*(z.f:ℤ))*3)+((2*(z.f:ℤ))*(2*(z.e:ℤ)))+(2*(2*(z.e:ℤ)))) * N p.u p.v (l+5) +
      ((2*3)+((2*(z.f:ℤ))*3)+(2*3)+(2*(2*(z.e:ℤ)))+((2*(z.d:ℤ))*2)) * N p.u p.v (l+6) +
      ((2*(2*(z.e:ℤ)))+((2*(z.f:ℤ))*2)) * N p.u p.u (l+3) +
      ((2*(2*(z.e:ℤ)))+((2*(z.f:ℤ))*(2*(z.e:ℤ)))+(2*2)) * N p.u p.u (l+4) +
      (((2*(z.f:ℤ))*3)+(2*3)+((2*(z.d:ℤ))*(2*(z.e:ℤ)))) * N p.u p.v (l+7) +
      (((2*(z.f:ℤ))*(2*(z.e:ℤ)))+(2*(2*(z.e:ℤ)))) * N p.u p.u (l+5) +
      ((2*3)+((2*(z.d:ℤ))*3)+((2*(z.d:ℤ))*(2*(z.e:ℤ)))) * N p.u p.v (l+8) +
      ((2*(2*(z.e:ℤ)))+((2*(z.d:ℤ))*2)) * N p.u p.u (l+6) +
      ((2*(z.d:ℤ))*3) * N p.u p.v (l+9) +
      ((2*(z.d:ℤ))*3) * N p.u p.v (l+10) +
      ((2*(z.d:ℤ))*(2*(z.e:ℤ))) * N p.u p.u (l+7) +
      ((2*(z.d:ℤ))*(2*(z.e:ℤ))) * N p.u p.u (l+8) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

lemma rightvv (z : Bits) (p : Triple) (l : ℕ) :
    M (p.right z).v (p.right z).v l =
      ((3*3)+(3*(2*(z.e:ℤ)))+(3*(2*(z.e:ℤ)))+(3*2)+(2*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*(2*(z.e:ℤ)))) * N p.v p.v (l+4) +
      ((3*3)+(3*3)+(3*(2*(z.e:ℤ)))+(3*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*3)) * N p.v p.v (l+5) +
      ((3*3)+(3*3)+(3*3)+(3*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*3)) * N p.v p.v (l+6) +
      ((3*2)+(2*3)+(2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)+(2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.u p.v (l+2) +
      ((3*(2*(z.e:ℤ)))+(3*2)+(2*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))) * N p.u p.v (l+3) +
      ((3*(2*(z.e:ℤ)))+(3*(2*(z.e:ℤ)))+(3*2)+(2*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))) * N p.u p.v (l+4) +
      ((3*2)+(2*3)+(2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.v p.v (l+2) +
      ((3*(2*(z.e:ℤ)))+(3*2)+(2*3)+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))) * N p.v p.v (l+3) +
      ((3*3)+(3*3)) * N p.v p.v (l+7) +
      ((3*(2*(z.e:ℤ)))+(3*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*3)+((2*(z.e:ℤ))*3)) * N p.u p.v (l+5) +
      (3*3) * N p.v p.v (l+8) +
      ((3*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*3)) * N p.u p.v (l+6) +
      (2*2) * N p.u p.u (l+0) +
      ((2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.u p.u (l+1) +
      ((2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.u p.u (l+2) +
      ((2*2)+(2*2)) * N p.u p.v (l+0) +
      ((2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)+(2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.u p.v (l+1) +
      (((2*(z.e:ℤ))*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*(2*(z.e:ℤ)))) * N p.u p.u (l+3) +
      ((2*(z.e:ℤ))*(2*(z.e:ℤ))) * N p.u p.u (l+4) +
      (2*2) * N p.v p.v (l+0) +
      ((2*(2*(z.e:ℤ)))+((2*(z.e:ℤ))*2)) * N p.v p.v (l+1) := by
  simp only [Triple.right,evenP,oddP,toO,subAppend,mAppL,mAppR,mMultL,mMultR,mxE,myE,mXY,Nat.reduceAdd,
    flip p.v p.u,flip p.u p.w,flip p.v p.w]
  try push_cast
  ring

end DiatomicSlot.Move

namespace DiatomicSlot.Move
open DiatomicPair DiatomicLift DiatomicOrigin
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
def low (p : List ℕ) (i : ℕ) := S p (fun j => if j=i then 1 else 0)
lemma low_add (u v : List ℕ) (i : ℕ) : low (u++v) i = low u i + low v i := S_app _ _ _
lemma low_mult (j : ℕ) (u : List ℕ) (i : ℕ) :
    low (copies j u) i = j*low u i := S_copies _ _ _
lemma low_sub (j : ℕ) (u : List ℕ) (i : ℕ) (h : i<2) :
    low (subs j u) i = if j=i then low u 0 else 0 := by
  unfold low
  rw [S_subs]
  split
  · next e => congr 1; funext x; split_ifs <;> omega
  · next e =>
    rw [show (fun x => if 2*x+j=i then (1:ℤ) else 0)=(fun _ : ℕ => (0:ℤ)) by
      funext x; rw [if_neg (by omega)]]
    simp [S]
lemma low_E (u : List ℕ) (i : ℕ) (h : i<2) : low (E u) i = 0 := by
  have g (j : ℕ) (hj : 2≤j) (x : ℕ) : (if 2*x+j=i then (1:ℤ) else 0) = 0 := if_neg (by omega)
  simp only [low,S_E,g 2 (by decide),g 3 (by decide),g 4 (by decide)]
  simp [S]

lemma leftw0 (z : Bits) (p : Triple) : low (p.left z).w 0 = 1 * low p.w 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma leftu0 (z : Bits) (p : Triple) : low (p.left z).u 0 = 2 * low p.w 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma leftv0 (z : Bits) (p : Triple) : low (p.left z).v 0 = (3+2*(z.c:ℤ)) * low p.u 0 + (1+2*(z.c:ℤ)) * low p.v 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma leftw1 (z : Bits) (p : Triple) : low (p.left z).w 1 = 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
lemma leftu1 (z : Bits) (p : Triple) : low (p.left z).u 1 = (2*(z.d:ℤ)) * low p.w 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
lemma leftv1 (z : Bits) (p : Triple) : low (p.left z).v 1 = 0 := by
  norm_num [Triple.left,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
lemma rightw0 (z : Bits) (p : Triple) : low (p.right z).w 0 = 1 * low p.u 0 + 1 * low p.v 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma rightu0 (z : Bits) (p : Triple) : low (p.right z).u 0 = (3+2*(z.c:ℤ)) * low p.u 0 + (1+2*(z.c:ℤ)) * low p.v 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma rightv0 (z : Bits) (p : Triple) : low (p.right z).v 0 = 2 * low p.u 0 + 2 * low p.v 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 0 (by decide),low_sub _ _ 0 (by decide)]
  <;> ring
lemma rightw1 (z : Bits) (p : Triple) : low (p.right z).w 1 = 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
lemma rightu1 (z : Bits) (p : Triple) : low (p.right z).u 1 = 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
lemma rightv1 (z : Bits) (p : Triple) : low (p.right z).v 1 = (2*(z.e:ℤ)) * low p.u 0 + (2*(z.e:ℤ)) * low p.v 0 := by
  norm_num [Triple.right,evenP,oddP,toO,low_add,low_mult,low_E _ 1 (by decide),low_sub _ _ 1 (by decide)]
  <;> ring
end DiatomicSlot.Move

namespace DiatomicSlot.Pack
open DiatomicOrigin DiatomicSlot.Move
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500
set_option linter.unusedSimpArgs false
abbrev Box := ℕ → ℕ
abbrev Test := Fin 85 → R
def up (X : Box) (l i : ℕ) : ℕ :=
  if i%2=0 then X (l+i/2) else add (X (l+i/2)) (X (l+(i/2+1)))
def merge (w : R) (a b : ℤ) : R := a + w*b
structure Fits (t : Test) (X : Box) (w : R) (p q : Triple) : Prop where
  ww : ∀ l, l≤12 → dot t (X (0+l)) = merge w (M p.w p.w l) (M q.w q.w l)
  wu : ∀ l, l≤12 → dot t (X (13+l)) = merge w (M p.w p.u l) (M q.w q.u l)
  wv : ∀ l, l≤12 → dot t (X (26+l)) = merge w (M p.w p.v l) (M q.w q.v l)
  uu : ∀ l, l≤12 → dot t (X (39+l)) = merge w (M p.u p.u l) (M q.u q.u l)
  uv : ∀ l, l≤12 → dot t (X (52+l)) = merge w (M p.u p.v l) (M q.u q.v l)
  vv : ∀ l, l≤12 → dot t (X (65+l)) = merge w (M p.v p.v l) (M q.v q.v l)
  w0 : dot t (X 78) = merge w (low p.w 0) (low q.w 0)
  w1 : dot t (X 79) = merge w (low p.w 1) (low q.w 1)
  u0 : dot t (X 80) = merge w (low p.u 0) (low q.u 0)
  u1 : dot t (X 81) = merge w (low p.u 1) (low q.u 1)
  v0 : dot t (X 82) = merge w (low p.v 0) (low q.v 0)
  v1 : dot t (X 83) = merge w (low p.v 1) (low q.v 1)
  last : dot t (X 84) = 1

variable {t : Test} {X : Box} {w : R} {p q : Triple}
lemma dot_up {u v a b : List ℕ} {l i : ℕ}
    (h : ∀ j, j ≤ 12 → dot t (X (l+j)) = merge w (M u v j) (M a b j)) (hi : i≤24) :
    dot t (up X l i) = merge w (N u v i) (N a b i) := by
  unfold up
  split
  · rw [h _ (by omega),show i=2*(i/2) by omega,neven,neven]
    rw [Nat.mul_div_cancel_left _ (by decide)]
  · rw [dot_add,h _ (by omega),h _ (by omega)]
    rw [show i=2*(i/2)+1 by omega,nodd,nodd,show (2*(i/2)+1)/2=i/2 by omega]
    simp only [merge,Int.cast_add]
    ring

def leftww (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (up X 0 (l+0)) (scale 2 (up X 13 (l+2)))) (add (scale 2 (up X 13 (l+3))) (scale 2 (up X 13 (l+4))))) (add (add (up X 39 (l+4)) (scale 2 (up X 39 (l+5)))) (add (scale 3 (up X 39 (l+6))) (add (scale 2 (up X 39 (l+7))) (up X 39 (l+8))))))
def leftwu (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (scale 5 (up X 13 (l+2))) (add (scale (5+(2*z.d)) (up X 13 (l+3))) (scale (5+(2*z.d)+(2*z.d)) (up X 13 (l+4))))) (add (scale 2 (up X 0 (l+0))) (add (scale (2*z.d) (up X 0 (l+1))) (scale (2*z.d) (up X 0 (l+2)))))) (add (add (scale 3 (up X 39 (l+4))) (add (scale 6 (up X 39 (l+5))) (scale 9 (up X 39 (l+6))))) (add (add (scale 6 (up X 39 (l+7))) (scale ((2*z.d)+(2*z.d)) (up X 13 (l+5)))) (add (scale 3 (up X 39 (l+8))) (scale (2*z.d) (up X 13 (l+6)))))))
def leftwv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale (3+2*z.c) (up X 13 (l+0))) (scale (1+2*z.c) (up X 26 (l+0)))) (add (scale 2 (up X 13 (l+2))) (scale (2*z.f) (up X 13 (l+3))))) (add (add (scale 2 (up X 13 (l+4))) (scale (2*z.d) (up X 13 (l+6)))) (add (scale (3+2*z.c) (up X 39 (l+2))) (add (scale (1+2*z.c) (up X 52 (l+2))) (scale (2+(3+2*z.c)) (up X 39 (l+4))))))) (add (add (add (scale (2+(2*z.f)) (up X 39 (l+5))) (scale (4+(2*z.f)) (up X 39 (l+6)))) (add (scale (2+(2*z.d)) (up X 39 (l+8))) (scale (3+2*z.c) (up X 39 (l+3))))) (add (add (scale (1+2*z.c) (up X 52 (l+3))) (scale (2+(2*z.f)) (up X 39 (l+7)))) (add (scale (2*z.d) (up X 39 (l+9))) (add (scale (1+2*z.c) (up X 52 (l+4))) (scale (2*z.d) (up X 39 (l+10))))))))
def leftuu (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (scale (3*3) (up X 39 (l+4))) (add (scale ((3*3)+(3*3)) (up X 39 (l+5))) (scale ((3*3)+(3*3)+(3*3)) (up X 39 (l+6))))) (add (add (scale ((3*2)+(2*3)) (up X 13 (l+2))) (scale ((3*(2*z.d))+(3*2)+(2*3)+((2*z.d)*3)) (up X 13 (l+3)))) (add (scale ((3*(2*z.d))+(3*(2*z.d))+(3*2)+(2*3)+((2*z.d)*3)+((2*z.d)*3)) (up X 13 (l+4))) (scale ((3*3)+(3*3)) (up X 39 (l+7)))))) (add (add (add (scale ((3*(2*z.d))+(3*(2*z.d))+((2*z.d)*3)+((2*z.d)*3)) (up X 13 (l+5))) (scale (3*3) (up X 39 (l+8)))) (add (scale ((3*(2*z.d))+((2*z.d)*3)) (up X 13 (l+6))) (scale (2*2) (up X 0 (l+0))))) (add (add (scale ((2*(2*z.d))+((2*z.d)*2)) (up X 0 (l+1))) (scale ((2*(2*z.d))+((2*z.d)*(2*z.d))+((2*z.d)*2)) (up X 0 (l+2)))) (add (scale (((2*z.d)*(2*z.d))+((2*z.d)*(2*z.d))) (up X 0 (l+3))) (scale ((2*z.d)*(2*z.d)) (up X 0 (l+4)))))))
def leftuv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale (3*(3+2*z.c)) (up X 39 (l+2))) (add (scale (3*(1+2*z.c)) (up X 52 (l+2))) (scale ((3*2)+(3*(3+2*z.c))) (up X 39 (l+4))))) (add (scale ((3*(2*z.f))+(3*2)) (up X 39 (l+5))) (add (scale ((3*2)+(3*(2*z.f))+(3*2)) (up X 39 (l+6))) (scale ((3*(2*z.d))+(3*2)) (up X 39 (l+8)))))) (add (add (scale (3*(3+2*z.c)) (up X 39 (l+3))) (add (scale (3*(1+2*z.c)) (up X 52 (l+3))) (scale ((3*2)+(3*(2*z.f))) (up X 39 (l+7))))) (add (scale (3*(2*z.d)) (up X 39 (l+9))) (add (scale (3*(1+2*z.c)) (up X 52 (l+4))) (scale (3*(2*z.d)) (up X 39 (l+10))))))) (add (add (add (scale (2*(3+2*z.c)) (up X 13 (l+0))) (add (scale (2*(1+2*z.c)) (up X 26 (l+0))) (scale ((2*2)+((2*z.d)*(3+2*z.c))) (up X 13 (l+2))))) (add (scale ((2*(2*z.f))+((2*z.d)*2)) (up X 13 (l+3))) (add (scale ((2*2)+((2*z.d)*(2*z.f))+((2*z.d)*2)) (up X 13 (l+4))) (scale ((2*(2*z.d))+((2*z.d)*2)) (up X 13 (l+6)))))) (add (add (scale ((2*z.d)*(3+2*z.c)) (up X 13 (l+1))) (add (scale ((2*z.d)*(1+2*z.c)) (up X 26 (l+1))) (scale (((2*z.d)*2)+((2*z.d)*(2*z.f))) (up X 13 (l+5))))) (add (scale ((2*z.d)*(2*z.d)) (up X 13 (l+7))) (add (scale ((2*z.d)*(1+2*z.c)) (up X 26 (l+2))) (scale ((2*z.d)*(2*z.d)) (up X 13 (l+8))))))))
def leftvv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale ((3+2*z.c)*(3+2*z.c)) (up X 39 (l+0))) (scale (((3+2*z.c)*(1+2*z.c))+((1+2*z.c)*(3+2*z.c))) (up X 52 (l+0)))) (add (scale (((3+2*z.c)*2)+(2*(3+2*z.c))) (up X 39 (l+2))) (scale (((3+2*z.c)*(2*z.f))+((2*z.f)*(3+2*z.c))) (up X 39 (l+3))))) (add (add (scale (((3+2*z.c)*2)+(2*2)+(2*(3+2*z.c))) (up X 39 (l+4))) (scale (((3+2*z.c)*(2*z.d))+(2*2)+((2*z.f)*(2*z.f))+(2*2)+((2*z.d)*(3+2*z.c))) (up X 39 (l+6)))) (add (scale ((1+2*z.c)*(1+2*z.c)) (up X 65 (l+0))) (scale (((1+2*z.c)*2)+(2*(1+2*z.c))) (up X 52 (l+2)))))) (add (add (add (scale (((1+2*z.c)*(2*z.f))+((2*z.f)*(1+2*z.c))) (up X 52 (l+3))) (scale (((1+2*z.c)*2)+(2*(1+2*z.c))) (up X 52 (l+4)))) (add (scale (((1+2*z.c)*(2*z.d))+((2*z.d)*(1+2*z.c))) (up X 52 (l+6))) (scale ((2*(2*z.f))+((2*z.f)*2)) (up X 39 (l+5))))) (add (add (scale ((2*(2*z.d))+(2*2)+((2*z.d)*2)) (up X 39 (l+8))) (scale (((2*z.f)*2)+(2*(2*z.f))) (up X 39 (l+7)))) (add (scale (((2*z.f)*(2*z.d))+((2*z.d)*(2*z.f))) (up X 39 (l+9))) (add (scale ((2*(2*z.d))+((2*z.d)*2)) (up X 39 (l+10))) (scale ((2*z.d)*(2*z.d)) (up X 39 (l+12))))))))
def left (z : Bits) (X : Box) (i : ℕ) :=
  if i<13 then leftww z X (i-0) else
  if i<26 then leftwu z X (i-13) else
  if i<39 then leftwv z X (i-26) else
  if i<52 then leftuu z X (i-39) else
  if i<65 then leftuv z X (i-52) else
  if i<78 then leftvv z X (i-65) else
  if i=78 then (X 78) else
  if i=79 then 0 else
  if i=80 then (scale 2 (X 78)) else
  if i=81 then (scale (2*z.d) (X 78)) else
  if i=82 then (add (scale (3+2*z.c) (X 80)) (scale (1+2*z.c) (X 82))) else
  if i=83 then 0 else
  X 84
lemma Fits.leftww (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (0+l)) =
    merge w (M (p.left z).w (p.left z).w l) (M (q.left z).w (q.left z).w l) := by
  rw [Pack.left,Move.leftww,Move.leftww]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftww,dot_add,dot_scale,
    dot_up H.ww (i:=l+0) (by omega),
    dot_up H.wu (i:=l+2) (by omega),
    dot_up H.wu (i:=l+3) (by omega),
    dot_up H.wu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.leftwu (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (13+l)) =
    merge w (M (p.left z).w (p.left z).u l) (M (q.left z).w (q.left z).u l) := by
  rw [Pack.left,Move.leftwu,Move.leftwu]
  rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftwu,dot_add,dot_scale,
    dot_up H.wu (i:=l+2) (by omega),
    dot_up H.wu (i:=l+3) (by omega),
    dot_up H.wu (i:=l+4) (by omega),
    dot_up H.ww (i:=l+0) (by omega),
    dot_up H.ww (i:=l+1) (by omega),
    dot_up H.ww (i:=l+2) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.wu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.wu (i:=l+6) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.leftwv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (26+l)) =
    merge w (M (p.left z).w (p.left z).v l) (M (q.left z).w (q.left z).v l) := by
  rw [Pack.left,Move.leftwv,Move.leftwv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftwv,dot_add,dot_scale,
    dot_up H.wu (i:=l+0) (by omega),
    dot_up H.wv (i:=l+0) (by omega),
    dot_up H.wu (i:=l+2) (by omega),
    dot_up H.wu (i:=l+3) (by omega),
    dot_up H.wu (i:=l+4) (by omega),
    dot_up H.wu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+9) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uu (i:=l+10) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.leftuu (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (39+l)) =
    merge w (M (p.left z).u (p.left z).u l) (M (q.left z).u (q.left z).u l) := by
  rw [Pack.left,Move.leftuu,Move.leftuu]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftuu,dot_add,dot_scale,
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.wu (i:=l+2) (by omega),
    dot_up H.wu (i:=l+3) (by omega),
    dot_up H.wu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.wu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.wu (i:=l+6) (by omega),
    dot_up H.ww (i:=l+0) (by omega),
    dot_up H.ww (i:=l+1) (by omega),
    dot_up H.ww (i:=l+2) (by omega),
    dot_up H.ww (i:=l+3) (by omega),
    dot_up H.ww (i:=l+4) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.leftuv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (52+l)) =
    merge w (M (p.left z).u (p.left z).v l) (M (q.left z).u (q.left z).v l) := by
  rw [Pack.left,Move.leftuv,Move.leftuv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftuv,dot_add,dot_scale,
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+9) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uu (i:=l+10) (by omega),
    dot_up H.wu (i:=l+0) (by omega),
    dot_up H.wv (i:=l+0) (by omega),
    dot_up H.wu (i:=l+2) (by omega),
    dot_up H.wu (i:=l+3) (by omega),
    dot_up H.wu (i:=l+4) (by omega),
    dot_up H.wu (i:=l+6) (by omega),
    dot_up H.wu (i:=l+1) (by omega),
    dot_up H.wv (i:=l+1) (by omega),
    dot_up H.wu (i:=l+5) (by omega),
    dot_up H.wu (i:=l+7) (by omega),
    dot_up H.wv (i:=l+2) (by omega),
    dot_up H.wu (i:=l+8) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.leftvv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (left z X (65+l)) =
    merge w (M (p.left z).v (p.left z).v l) (M (q.left z).v (q.left z).v l) := by
  rw [Pack.left,Move.leftvv,Move.leftvv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.leftvv,dot_add,dot_scale,
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+9) (by omega),
    dot_up H.uu (i:=l+10) (by omega),
    dot_up H.uu (i:=l+12) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.left (H : Fits t X w p q) (z : Bits) :
    Fits t (Pack.left z X) w (p.left z) (q.left z) := by
  refine ⟨H.leftww z,H.leftwu z,H.leftwv z,H.leftuu z,H.leftuv z,H.leftvv z,?_,?_,?_,?_,?_,?_,H.last⟩
  · simp (disch:=decide) only [Pack.left,Move.leftw0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.left,Move.leftw1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.left,Move.leftu0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.left,Move.leftu1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.left,Move.leftv0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.left,Move.leftv1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
def rightww (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (up X 39 (l+0)) (add (scale 2 (up X 52 (l+0))) (scale 2 (up X 39 (l+2))))) (add (scale 2 (up X 39 (l+3))) (add (scale 3 (up X 39 (l+4))) (up X 65 (l+0))))) (add (add (scale 2 (up X 52 (l+2))) (add (scale 2 (up X 52 (l+3))) (scale 2 (up X 52 (l+4))))) (add (add (scale 2 (up X 39 (l+5))) (scale 3 (up X 39 (l+6)))) (add (scale 2 (up X 39 (l+7))) (up X 39 (l+8))))))
def rightwu (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale (3+2*z.c) (up X 39 (l+0))) (scale ((1+2*z.c)+(3+2*z.c)) (up X 52 (l+0)))) (add (scale (2+(3+2*z.c)) (up X 39 (l+2))) (scale ((2*z.f)+(3+2*z.c)) (up X 39 (l+3))))) (add (add (scale (4+(3+2*z.c)) (up X 39 (l+4))) (scale (4+(2*z.d)+(2*z.f)) (up X 39 (l+6)))) (add (scale (1+2*z.c) (up X 65 (l+0))) (scale (2+(1+2*z.c)) (up X 52 (l+2)))))) (add (add (add (scale ((2*z.f)+(1+2*z.c)) (up X 52 (l+3))) (scale (2+(1+2*z.c)) (up X 52 (l+4)))) (add (scale (2*z.d) (up X 52 (l+6))) (scale (2+(2*z.f)) (up X 39 (l+5))))) (add (add (scale (2+(2*z.d)) (up X 39 (l+8))) (scale (2+(2*z.f)) (up X 39 (l+7)))) (add (scale (2*z.d) (up X 39 (l+9))) (scale (2*z.d) (up X 39 (l+10)))))))
def rightwv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale (5+(2*z.e)+(2*z.e)) (up X 52 (l+2))) (scale (5+(2*z.e)) (up X 52 (l+3)))) (add (scale (8+(2*z.e)+(2*z.e)) (up X 52 (l+4))) (add (scale 2 (up X 39 (l+0))) (scale (2*z.e) (up X 39 (l+1)))))) (add (add (scale (2+(2*z.e)) (up X 39 (l+2))) (scale 4 (up X 52 (l+0)))) (add (scale ((2*z.e)+(2*z.e)) (up X 52 (l+1))) (add (scale (3+(2*z.e)) (up X 65 (l+2))) (scale 3 (up X 65 (l+3))))))) (add (add (add (scale 3 (up X 65 (l+4))) (scale 2 (up X 65 (l+0)))) (add (scale (2*z.e) (up X 65 (l+1))) (add (scale (6+(2*z.e)+(2*z.e)) (up X 52 (l+5))) (scale (9+(2*z.e)) (up X 52 (l+6)))))) (add (add (scale (2+(2*z.e)) (up X 39 (l+3))) (add (scale (2+(2*z.e)+(2*z.e)) (up X 39 (l+4))) (scale 6 (up X 52 (l+7))))) (add (scale ((2*z.e)+(2*z.e)) (up X 39 (l+5))) (add (scale 3 (up X 52 (l+8))) (scale (2*z.e) (up X 39 (l+6))))))))
def rightuu (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale ((3+2*z.c)*(3+2*z.c)) (up X 39 (l+0))) (scale (((3+2*z.c)*(1+2*z.c))+((1+2*z.c)*(3+2*z.c))) (up X 52 (l+0)))) (add (scale (((3+2*z.c)*2)+(2*(3+2*z.c))) (up X 39 (l+2))) (scale (((3+2*z.c)*(2*z.f))+((2*z.f)*(3+2*z.c))) (up X 39 (l+3))))) (add (add (scale (((3+2*z.c)*2)+(2*2)+(2*(3+2*z.c))) (up X 39 (l+4))) (scale (((3+2*z.c)*(2*z.d))+(2*2)+((2*z.f)*(2*z.f))+(2*2)+((2*z.d)*(3+2*z.c))) (up X 39 (l+6)))) (add (scale ((1+2*z.c)*(1+2*z.c)) (up X 65 (l+0))) (scale (((1+2*z.c)*2)+(2*(1+2*z.c))) (up X 52 (l+2)))))) (add (add (add (scale (((1+2*z.c)*(2*z.f))+((2*z.f)*(1+2*z.c))) (up X 52 (l+3))) (scale (((1+2*z.c)*2)+(2*(1+2*z.c))) (up X 52 (l+4)))) (add (scale (((1+2*z.c)*(2*z.d))+((2*z.d)*(1+2*z.c))) (up X 52 (l+6))) (scale ((2*(2*z.f))+((2*z.f)*2)) (up X 39 (l+5))))) (add (add (scale ((2*(2*z.d))+(2*2)+((2*z.d)*2)) (up X 39 (l+8))) (scale (((2*z.f)*2)+(2*(2*z.f))) (up X 39 (l+7)))) (add (scale (((2*z.f)*(2*z.d))+((2*z.d)*(2*z.f))) (up X 39 (l+9))) (add (scale ((2*(2*z.d))+((2*z.d)*2)) (up X 39 (l+10))) (scale ((2*z.d)*(2*z.d)) (up X 39 (l+12))))))))
def rightuv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale (((3+2*z.c)*3)+((3+2*z.c)*(2*z.e))+((1+2*z.c)*(2*z.e))+(2*2)) (up X 52 (l+2))) (add (scale (((3+2*z.c)*3)+(2*(2*z.e))+((2*z.f)*2)) (up X 52 (l+3))) (scale (((3+2*z.c)*3)+(2*3)+(2*(2*z.e))+((2*z.f)*(2*z.e))+(2*2)) (up X 52 (l+4))))) (add (scale ((3+2*z.c)*2) (up X 39 (l+0))) (add (scale ((3+2*z.c)*(2*z.e)) (up X 39 (l+1))) (scale (((3+2*z.c)*(2*z.e))+(2*2)) (up X 39 (l+2)))))) (add (add (scale (((3+2*z.c)*2)+((1+2*z.c)*2)) (up X 52 (l+0))) (add (scale (((3+2*z.c)*(2*z.e))+((1+2*z.c)*(2*z.e))) (up X 52 (l+1))) (scale (((1+2*z.c)*3)+((1+2*z.c)*(2*z.e))) (up X 65 (l+2))))) (add (scale ((1+2*z.c)*3) (up X 65 (l+3))) (add (scale ((1+2*z.c)*3) (up X 65 (l+4))) (scale ((1+2*z.c)*2) (up X 65 (l+0))))))) (add (add (add (scale ((1+2*z.c)*(2*z.e)) (up X 65 (l+1))) (add (scale ((2*3)+((2*z.f)*3)+((2*z.f)*(2*z.e))+(2*(2*z.e))) (up X 52 (l+5))) (scale ((2*3)+((2*z.f)*3)+(2*3)+(2*(2*z.e))+((2*z.d)*2)) (up X 52 (l+6))))) (add (scale ((2*(2*z.e))+((2*z.f)*2)) (up X 39 (l+3))) (add (scale ((2*(2*z.e))+((2*z.f)*(2*z.e))+(2*2)) (up X 39 (l+4))) (scale (((2*z.f)*3)+(2*3)+((2*z.d)*(2*z.e))) (up X 52 (l+7)))))) (add (add (scale (((2*z.f)*(2*z.e))+(2*(2*z.e))) (up X 39 (l+5))) (add (scale ((2*3)+((2*z.d)*3)+((2*z.d)*(2*z.e))) (up X 52 (l+8))) (scale ((2*(2*z.e))+((2*z.d)*2)) (up X 39 (l+6))))) (add (add (scale ((2*z.d)*3) (up X 52 (l+9))) (scale ((2*z.d)*3) (up X 52 (l+10)))) (add (scale ((2*z.d)*(2*z.e)) (up X 39 (l+7))) (scale ((2*z.d)*(2*z.e)) (up X 39 (l+8))))))))
def rightvv (z : Bits) (X : Box) (l : ℕ) :=
  (add (add (add (add (scale ((3*3)+(3*(2*z.e))+(3*(2*z.e))+(3*2)+(2*3)+((2*z.e)*3)+((2*z.e)*3)+((2*z.e)*(2*z.e))) (up X 65 (l+4))) (scale ((3*3)+(3*3)+(3*(2*z.e))+(3*(2*z.e))+((2*z.e)*3)+((2*z.e)*3)) (up X 65 (l+5)))) (add (scale ((3*3)+(3*3)+(3*3)+(3*(2*z.e))+((2*z.e)*3)) (up X 65 (l+6))) (add (scale ((3*2)+(2*3)+(2*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*2)+(2*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*2)) (up X 52 (l+2))) (scale ((3*(2*z.e))+(3*2)+(2*3)+((2*z.e)*3)+((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))) (up X 52 (l+3)))))) (add (add (scale ((3*(2*z.e))+(3*(2*z.e))+(3*2)+(2*3)+((2*z.e)*3)+((2*z.e)*3)+((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))) (up X 52 (l+4))) (scale ((3*2)+(2*3)+(2*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*2)) (up X 65 (l+2)))) (add (scale ((3*(2*z.e))+(3*2)+(2*3)+((2*z.e)*3)+((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))) (up X 65 (l+3))) (add (scale ((3*3)+(3*3)) (up X 65 (l+7))) (scale ((3*(2*z.e))+(3*(2*z.e))+((2*z.e)*3)+((2*z.e)*3)) (up X 52 (l+5))))))) (add (add (add (scale (3*3) (up X 65 (l+8))) (scale ((3*(2*z.e))+((2*z.e)*3)) (up X 52 (l+6)))) (add (scale (2*2) (up X 39 (l+0))) (add (scale ((2*(2*z.e))+((2*z.e)*2)) (up X 39 (l+1))) (scale ((2*(2*z.e))+((2*z.e)*(2*z.e))+((2*z.e)*2)) (up X 39 (l+2)))))) (add (add (scale ((2*2)+(2*2)) (up X 52 (l+0))) (add (scale ((2*(2*z.e))+((2*z.e)*2)+(2*(2*z.e))+((2*z.e)*2)) (up X 52 (l+1))) (scale (((2*z.e)*(2*z.e))+((2*z.e)*(2*z.e))) (up X 39 (l+3))))) (add (scale ((2*z.e)*(2*z.e)) (up X 39 (l+4))) (add (scale (2*2) (up X 65 (l+0))) (scale ((2*(2*z.e))+((2*z.e)*2)) (up X 65 (l+1))))))))
def right (z : Bits) (X : Box) (i : ℕ) :=
  if i<13 then rightww z X (i-0) else
  if i<26 then rightwu z X (i-13) else
  if i<39 then rightwv z X (i-26) else
  if i<52 then rightuu z X (i-39) else
  if i<65 then rightuv z X (i-52) else
  if i<78 then rightvv z X (i-65) else
  if i=78 then (add (X 80) (X 82)) else
  if i=79 then 0 else
  if i=80 then (add (scale (3+2*z.c) (X 80)) (scale (1+2*z.c) (X 82))) else
  if i=81 then 0 else
  if i=82 then (add (scale 2 (X 80)) (scale 2 (X 82))) else
  if i=83 then (add (scale (2*z.e) (X 80)) (scale (2*z.e) (X 82))) else
  X 84
lemma Fits.rightww (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (0+l)) =
    merge w (M (p.right z).w (p.right z).w l) (M (q.right z).w (q.right z).w l) := by
  rw [Pack.right,Move.rightww,Move.rightww]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightww,dot_add,dot_scale,
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.rightwu (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (13+l)) =
    merge w (M (p.right z).w (p.right z).u l) (M (q.right z).w (q.right z).u l) := by
  rw [Pack.right,Move.rightwu,Move.rightwu]
  rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightwu,dot_add,dot_scale,
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+9) (by omega),
    dot_up H.uu (i:=l+10) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.rightwv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (26+l)) =
    merge w (M (p.right z).w (p.right z).v l) (M (q.right z).w (q.right z).v l) := by
  rw [Pack.right,Move.rightwv,Move.rightwv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightwv,dot_add,dot_scale,
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uu (i:=l+1) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+1) (by omega),
    dot_up H.vv (i:=l+2) (by omega),
    dot_up H.vv (i:=l+3) (by omega),
    dot_up H.vv (i:=l+4) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.vv (i:=l+1) (by omega),
    dot_up H.uv (i:=l+5) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uv (i:=l+7) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uv (i:=l+8) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.rightuu (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (39+l)) =
    merge w (M (p.right z).u (p.right z).u l) (M (q.right z).u (q.right z).u l) := by
  rw [Pack.right,Move.rightuu,Move.rightuu]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightuu,dot_add,dot_scale,
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+9) (by omega),
    dot_up H.uu (i:=l+10) (by omega),
    dot_up H.uu (i:=l+12) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.rightuv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (52+l)) =
    merge w (M (p.right z).u (p.right z).v l) (M (q.right z).u (q.right z).v l) := by
  rw [Pack.right,Move.rightuv,Move.rightuv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightuv,dot_add,dot_scale,
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uu (i:=l+1) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+1) (by omega),
    dot_up H.vv (i:=l+2) (by omega),
    dot_up H.vv (i:=l+3) (by omega),
    dot_up H.vv (i:=l+4) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.vv (i:=l+1) (by omega),
    dot_up H.uv (i:=l+5) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.uv (i:=l+7) (by omega),
    dot_up H.uu (i:=l+5) (by omega),
    dot_up H.uv (i:=l+8) (by omega),
    dot_up H.uu (i:=l+6) (by omega),
    dot_up H.uv (i:=l+9) (by omega),
    dot_up H.uv (i:=l+10) (by omega),
    dot_up H.uu (i:=l+7) (by omega),
    dot_up H.uu (i:=l+8) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.rightvv (H : Fits t X w p q) (z : Bits) (l : ℕ) (hl : l≤12) :
    dot t (right z X (65+l)) =
    merge w (M (p.right z).v (p.right z).v l) (M (q.right z).v (q.right z).v l) := by
  rw [Pack.right,Move.rightvv,Move.rightvv]
  rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  simp only [Pack.rightvv,dot_add,dot_scale,
    dot_up H.vv (i:=l+4) (by omega),
    dot_up H.vv (i:=l+5) (by omega),
    dot_up H.vv (i:=l+6) (by omega),
    dot_up H.uv (i:=l+2) (by omega),
    dot_up H.uv (i:=l+3) (by omega),
    dot_up H.uv (i:=l+4) (by omega),
    dot_up H.vv (i:=l+2) (by omega),
    dot_up H.vv (i:=l+3) (by omega),
    dot_up H.vv (i:=l+7) (by omega),
    dot_up H.uv (i:=l+5) (by omega),
    dot_up H.vv (i:=l+8) (by omega),
    dot_up H.uv (i:=l+6) (by omega),
    dot_up H.uu (i:=l+0) (by omega),
    dot_up H.uu (i:=l+1) (by omega),
    dot_up H.uu (i:=l+2) (by omega),
    dot_up H.uv (i:=l+0) (by omega),
    dot_up H.uv (i:=l+1) (by omega),
    dot_up H.uu (i:=l+3) (by omega),
    dot_up H.uu (i:=l+4) (by omega),
    dot_up H.vv (i:=l+0) (by omega),
    dot_up H.vv (i:=l+1) (by omega),
    merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring
lemma Fits.right (H : Fits t X w p q) (z : Bits) :
    Fits t (Pack.right z X) w (p.right z) (q.right z) := by
  refine ⟨H.rightww z,H.rightwu z,H.rightwv z,H.rightuu z,H.rightuv z,H.rightvv z,?_,?_,?_,?_,?_,?_,H.last⟩
  · simp (disch:=decide) only [Pack.right,Move.rightw0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.right,Move.rightw1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.right,Move.rightu0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.right,Move.rightu1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.right,Move.rightv0,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
  · simp (disch:=decide) only [Pack.right,Move.rightv1,if_pos,if_neg,dot_zero,dot_add,
      dot_scale,H.w0,H.u0,H.v0,merge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_zero]
    <;> ring
end DiatomicSlot.Pack

namespace DiatomicSlot.Pack
open DiatomicLong (radix slot)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

noncomputable def pull (X : Box) (r : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j y =>
    let c := Nat.mod (Nat.shiftRight r (Nat.mul 24 j)) 64
    if Nat.beq c 0 then y else add (scale c (X j)) y

lemma pull_step (X : Box) (r j : ℕ) : pull X r (j+1) =
    if r / (2^(24*j)) % 64 = 0 then pull X r j
    else add (scale (r / (2^(24*j)) % 64) (X j)) (pull X r j) := by
  change (if Nat.beq ((r >>> (24*j)) % 64) 0 then pull X r j else
    add (scale ((r >>> (24*j)) % 64) (X j)) (pull X r j)) = _
  simp only [Nat.shiftRight_eq_div_pow,Nat.beq_eq]

def image (X : Box) (t : Test) : Test := fun i => dot t (X i.val)
def Null (H : List ℕ) (t : Test) := ∀ r ∈ H, dot t r = 0

lemma pull_eval (X : Box) (r : ℕ) (t : Test) (j : ℕ) :
    dot t (pull X r j) = ∑ i ∈ Finset.range j, (slot r i : R)*dot t (X i) := by
  induction j with
  | zero => rw [show pull X r 0 = 0 from rfl,dot_zero]; simp
  | succ j ih =>
    have w : ((r / (2^(24*j)) % 64 : ℕ) : R) = (slot r j : R) := by
      unfold slot radix
      rw [←pow_mul,←Nat.mod_mod_of_dvd (r / 2^(24*j)) (by decide : (64:ℕ) ∣ 2^24), ZMod.natCast_mod]
    rw [Finset.sum_range_succ,pull_step,←w]
    split
    · rename_i h
      rw [ih,h,Nat.cast_zero,zero_mul,add_zero]
    · rw [dot_add,dot_scale,ih,add_comm]

lemma pull_dot (X : Box) (r : ℕ) (t : Test) :
    dot t (pull X r 85) = dot (image X t) r := by
  rw [pull_eval,←Fin.sum_univ_eq_sum_range]
  rfl

noncomputable def check (X : Box) (H : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | r::rs,w::ws => (pull X r 85 == blend w H) && check X H rs ws

lemma check_ok {X : Box} {H J : List ℕ} {ws : List ℕ} (hc : check X H J ws = true)
    {t : Test} (h : Null H t) : Null J (image X t) := by
  induction J generalizing ws with
  | nil => simp [Null]
  | cons r rs ih =>
    cases ws with
    | nil => simp [check] at hc
    | cons w ws =>
      simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
      intro j hj
      rcases List.mem_cons.mp hj with rfl|g
      · rw [←pull_dot,hc.1]
        exact blend_zero _ _ _ h
      · exact ih hc.2 _ g

def diff (X Y : Box) (i : ℕ) := if i=84 then X i else add (X i) (scale 63 (Y i))
def jump (z : Bits) (X : Box) (d : Bool) := if d then right z X else left z X
def advance (z : Bits) (d : Bool) := if d then z.right else z.left
def evolve (p : Triple) (z : Bits) (d : Bool) := if d then p.right z else p.left z

def tab (X : Box) (j : ℕ) := Nat.casesOn (motive:=fun _ => ℕ) j (X 0) (fun i => X (i+1))
lemma tab_eq (X : Box) : tab X = X := by funext j; cases j <;> rfl

def walk : List Bool → Bits → Box → Box
  | [],_,X => X
  | d::ds,z,X => walk ds (advance z d) (tab (jump z X d))
def reach : List Bool → Bits → Bits
  | [],z => z
  | d::ds,z => reach ds (advance z d)
def firstWord := [false,true,false,false,false,false,false,true,true,false,false]
def otherWord := [false,true,false,false,true,false,false,true,true,false,false]
def change (z : Bits) := diff (walk otherWord z unit) (walk firstWord z unit)
end DiatomicSlot.Pack

namespace DiatomicSlot.Pack
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
set_option linter.unusedSimpArgs false
variable {k : ℕ} {t : Test} {X Y : Box} {w : R} {p q : Triple} {z : Bits}

lemma Fits.rebase (h : Fits t X w p q) : Fits (image X t) unit w p q := by
  constructor
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.ww j hj
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.wu j hj
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.wv j hj
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.uu j hj
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.uv j hj
  · intro j hj
    rw [dot_unit _ _ (by omega)]
    exact h.vv j hj
  · rw [dot_unit _ _ (by omega)]
    exact h.w0
  · rw [dot_unit _ _ (by omega)]
    exact h.w1
  · rw [dot_unit _ _ (by omega)]
    exact h.u0
  · rw [dot_unit _ _ (by omega)]
    exact h.u1
  · rw [dot_unit _ _ (by omega)]
    exact h.v0
  · rw [dot_unit _ _ (by omega)]
    exact h.v1
  · rw [dot_unit _ _ (by omega)]
    exact h.last

lemma dot_diff {j : ℕ} (hj : j < 84) : dot t (diff X Y j) = dot t (X j)-dot t (Y j) := by
  rw [diff,if_neg (ne_of_lt hj),dot_add,dot_scale,show ((63:ℕ):R) = -1 by decide]
  ring

lemma Fits.delta (h : Fits t X 0 p p) (g : Fits t Y 0 q q) :
    Fits t (diff X Y) (-1) p q := by
  constructor
  · intro j hj
    rw [dot_diff (by omega),h.ww j hj,g.ww j hj]
    unfold merge
    ring
  · intro j hj
    rw [dot_diff (by omega),h.wu j hj,g.wu j hj]
    unfold merge
    ring
  · intro j hj
    rw [dot_diff (by omega),h.wv j hj,g.wv j hj]
    unfold merge
    ring
  · intro j hj
    rw [dot_diff (by omega),h.uu j hj,g.uu j hj]
    unfold merge
    ring
  · intro j hj
    rw [dot_diff (by omega),h.uv j hj,g.uv j hj]
    unfold merge
    ring
  · intro j hj
    rw [dot_diff (by omega),h.vv j hj,g.vv j hj]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.w0,g.w0]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.w1,g.w1]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.u0,g.u0]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.u1,g.u1]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.v0,g.v0]
    unfold merge
    ring
  · rw [dot_diff (by omega),h.v1,g.v1]
    unfold merge
    ring
  · rw [diff,if_pos rfl,h.last]

def follow : List Bool → Bits → Triple → Triple
  | [],_,p => p
  | d::ds,z,p => follow ds (advance z d) (evolve p z d)
def number : List Bool → ℕ → ℕ
  | [],k => k
  | d::ds,k => number ds (2*k+d.toNat)

lemma Fits.followed (h : Fits t X w p q) (ds : List Bool) (z : Bits) :
    Fits t (walk ds z X) w (follow ds z p) (follow ds z q) := by
  induction ds generalizing X z p q with
  | nil => exact h
  | cons d ds ih =>
    rw [walk,tab_eq]
    cases d
    · exact ih (h.left z) z.left
    · exact ih (h.right z) z.right

lemma reached (h : Frame k z p) (ds : List Bool) :
    Frame (number ds k) (reach ds z) (follow ds z p) := by
  induction ds generalizing k z p with
  | nil => exact h
  | cons d ds ih =>
    cases d
    · exact ih h.left
    · exact ih h.right

lemma numFirst (k : ℕ) : number firstWord k = 2048*k+524 := by
  simp only [firstWord,number,Bool.toNat_true,Bool.toNat_false]
  ring
lemma numOther (k : ℕ) : number otherWord k = 2048*k+588 := by
  simp only [otherWord,number,Bool.toNat_true,Bool.toNat_false]
  ring
end DiatomicSlot.Pack

theorem stern_diatomic_internal_moment_transfer {t : DiatomicSlot.Pack.Test} {X : DiatomicSlot.Pack.Box} {w : DiatomicSlot.Pack.R} {p q : DiatomicSlot.Triple}
    (h : DiatomicSlot.Pack.Fits t X w p q) (ds : List Bool) (z : DiatomicSlot.Bits) :
    DiatomicSlot.Pack.Fits (DiatomicSlot.Pack.image (DiatomicSlot.Pack.walk ds z X) t) DiatomicSlot.Pack.unit w (DiatomicSlot.Pack.follow ds z p) (DiatomicSlot.Pack.follow ds z q) := by exact (h.followed ds z).rebase
