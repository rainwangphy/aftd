import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionTriple

/-!
# coloring_profile_projection_expansion

Topic: information   Node: 742c44799c57

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Project onto the seven nonempty supports in the three last rows. Evaluate the singleton classes by clique deletion, first on one class, then two and three. Each opposite pair class can leave only its corresponding singleton class. Convert the joint sums into covariances and one mixed third cumulant.

For two real-valued set functions W,V satisfying the signed recurrence on a row family F and on F with R,S,T inserted respectively, at the same real activity z, suppose W is positive on every subset. Let G consist of the letters outside R,S,T. Let X,Y,Z be the singleton classes for those three rows, A,B,C the pair classes opposite them and H the common class. For masses computed from W at G, V on the universe divided by W on G equals the product of the three singleton deficits one minus mass, less each opposite penalty, the common mass and the scaled triple cumulant. The penalty for X is its deficit times the sum of the mass on A and the Y,Z covariance, plus the A,X covariance. The others are cyclic.
-/

namespace ColoringDiff
open ColoringProjection ColoringScan Finset
noncomputable section

variable {n : ℕ} {F K : Finset (Finset (Fin n))} {W V : SetFn n} {z : ℝ}
  {G X Y Z : Finset (Fin n)}

def mass (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ) (G X : Finset (Fin n)) :=
  z * ∑ x ∈ X, ratio F W G x

def both (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ) (G X Y : Finset (Fin n)) :=
  z * ∑ x ∈ X, z * ∑ y ∈ Y, two F W G x y

def joint (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ) (G X Y Z : Finset (Fin n)) :=
  z * ∑ x ∈ X, z * ∑ y ∈ Y, z * ∑ w ∈ Z, three F W G x y w

lemma cost_mass : mass F W z G X = (X.card:ℝ)*z + charge F W z G X := by
  unfold mass ColoringProjection.charge
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma cost_both : both F W z G X Y =
    mass F W z G X * mass F W z G Y - cross F W z G X Y := by
  have a (x y) : covar F W G y x = ratio F W G x * ratio F W G y - two F W G x y := by
    rw [covTwo,two_symm _ _ _ y x,mul_comm]
  rw [cross_reverse]
  simp only [mass,cross,a,sum_sub_distrib,← mul_sum,← sum_mul,both]
  ring

lemma cost_third :
    triple F W z G X Y Z = joint F W z G X Y Z -
    mass F W z G X * both F W z G Y Z - mass F W z G Y * both F W z G X Z -
    mass F W z G Z * both F W z G X Y +
    2 * mass F W z G X * mass F W z G Y * mass F W z G Z := by
  simp only [triple,third,sum_sub_distrib,sum_add_distrib,mul_sub,mul_add,
    ← mul_sum,← sum_mul,mass,both,joint]
  ring


lemma clique_add (v : Rec K z V) {B : Finset (Fin n)} (d : Disjoint B X)
    (cl : ∀ x ∈ X, X ⊆ N K x) :
    V (B ∪ X) = V B - z * ∑ x ∈ X, V (B \ N K x) := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    obtain ⟨xb,dx⟩ := disjoint_insert_right.mp d
    have next : ∀ y ∈ X, X ⊆ N K y :=
      fun y hy => (subset_insert x X).trans (cl y (mem_insert_of_mem hy))
    have eq : (B ∪ X) \ N K x = B \ N K x := by
      ext y
      have h : y ∈ X → y ∈ N K x := fun hy =>
        cl x (mem_insert_self _ _) (mem_insert_of_mem hy)
      simp only [mem_sdiff,mem_union]
      tauto
    have fresh : x ∉ B ∪ X := by simp [xb,hx]
    rw [union_insert,v.2 _ _ fresh,eq,ih dx next,sum_insert hx]
    ring

def sep (K F : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) :=
  ∀ x ∈ X, ∀ y ∈ Y, y ∈ N K x ↔ y ∈ N F x

lemma sep.sub {A B : Finset (Fin n)} (h : sep K F X Y) (a : A ⊆ X) (b : B ⊆ Y) :
    sep K F A B := fun x hx y hy => h x (a hx) y (b hy)

lemma sep.flip (h : sep K F X Y) : sep K F Y X := by
  intro y hy x hx
  exact ⟨fun a => covNeighbor ((h x hx y hy).mp (covNeighbor a)),
    fun a => covNeighbor ((h x hx y hy).mpr (covNeighbor a))⟩

lemma sep.erase (h : sep K F X Y) {x : Fin n} (hx : x ∈ X) : Y \ N K x = Y \ N F x := by
  ext y
  by_cases hy : y ∈ Y
  · simp only [mem_sdiff,h x hx y hy]
  simp [hy]

lemma unchanged (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G) : V G = W G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,v.1,r.1]
    have h := erase_ssubset hx
    have a := v.2 (G.erase x) x (notMem_erase x G)
    have b := r.2 (G.erase x) x (notMem_erase x G)
    rw [insert_erase hx,(gg.sub Subset.rfl h.1).erase hx] at a
    rw [insert_erase hx] at b
    have j := Finset.ssubset_of_subset_of_ssubset (sdiff_subset (s := G.erase x) (t := N F x)) h
    rw [a,b,ih _ h (gg.sub h.1 h.1),ih _ j (gg.sub j.1 j.1)]

def clique (K : Finset (Finset (Fin n))) (X : Finset (Fin n)) :=
  ∀ x ∈ X, X ⊆ N K x

lemma clique.sub (h : clique K X) (s : Y ⊆ X) : clique K Y :=
  fun y hy => s.trans (h y (s hy))

lemma eval_one (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G)
    (gx : Disjoint G X) (xx : clique K X) (xg : sep K F X G) (D : ℝ) :
    V (G ∪ X) / D =
      W G / D - z * ∑ x ∈ X, W (G \ N F x) / D := by
  rw [clique_add v gx xx,unchanged v r gg,sub_div,mul_div_assoc,sum_div]
  refine congrArg (fun a : ℝ => W G / D - z*a) (sum_congr rfl fun x hx => ?_)
  rw [xg.erase hx,unchanged v r (gg.sub sdiff_subset sdiff_subset)]


lemma sub_sum {U T : Finset (Fin n)} (f : Fin n → ℝ) :
    ∑ x ∈ U \ T, f x = ∑ x ∈ U, if x ∈ T then 0 else f x := by
  rw [show U \ T = U.filter (fun x => x ∉ T) by ext; simp]
  simp only [sum_filter,ite_not]

lemma eval_two (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G)
    (gx : Disjoint G X) (gy : Disjoint G Y) (yx : Disjoint Y X)
    (xx : clique K X) (yy : clique K Y)
    (xg : sep K F X G) (yg : sep K F Y G) (xy : sep K F X Y) (D : ℝ) :
    V (G ∪ Y ∪ X) / D =
      W G / D - z * ∑ y ∈ Y, W (G \ N F y) / D - z * ∑ x ∈ X, W (G \ N F x) / D +
        z * ∑ x ∈ X, z * ∑ y ∈ Y, if y ∈ N F x then (0:ℝ)
           else W ((G \ N F x) \ N F y) / D := by
  have term (x : Fin n) (hx : x ∈ X) :
      V ((G ∪ Y) \ N K x) / D = W (G \ N F x) / D -
      z * ∑ y ∈ Y, if y ∈ N F x then (0:ℝ) else W ((G \ N F x) \ N F y) / D := by
    rw [union_sdiff_distrib,xg.erase hx,xy.erase hx,
      eval_one v r (gg.sub sdiff_subset sdiff_subset)
        (gy.mono sdiff_subset sdiff_subset) (yy.sub sdiff_subset)
        (yg.sub sdiff_subset sdiff_subset),sub_sum]
  rw [clique_add v (disjoint_union_left.mpr ⟨gx,yx⟩) xx,sub_div,mul_div_assoc,sum_div,
    eval_one v r gg gy yy yg,sum_congr rfl term,sum_sub_distrib]
  ring

lemma eval_two_base (v : Rec K z V) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (gg : sep K F G G) (gx : Disjoint G X) (gy : Disjoint G Y) (yx : Disjoint Y X)
    (xx : clique K X) (yy : clique K Y)
    (xg : sep K F X G) (yg : sep K F Y G) (xy : sep K F X Y) :
    V (G ∪ Y ∪ X) / W G =
      1 - mass F W z G Y - mass F W z G X + both F W z G X Y := by
  rw [eval_two v r gg gx gy yx xx yy xg yg xy,div_self (pos _).ne']
  rfl

lemma eval_reduced (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G)
    (gy : Disjoint G Y) (gz : Disjoint G Z) (zy : Disjoint Z Y)
    (yy : clique K Y) (zz : clique K Z)
    (yg : sep K F Y G) (zg : sep K F Z G) (yz : sep K F Y Z) (x : Fin n) :
    V ((G \ N F x) ∪ (Z \ N F x) ∪ (Y \ N F x)) / W G =
      ratio F W G x - z * ∑ u ∈ Z, two F W G x u - z * ∑ y ∈ Y, two F W G x y +
      z * ∑ y ∈ Y, z * ∑ w ∈ Z, three F W G x y w := by
  rw [eval_two v r (gg.sub sdiff_subset sdiff_subset)
    (gy.mono sdiff_subset sdiff_subset) (gz.mono sdiff_subset sdiff_subset)
    (zy.mono sdiff_subset sdiff_subset)
    (yy.sub sdiff_subset) (zz.sub sdiff_subset)
    (yg.sub sdiff_subset sdiff_subset) (zg.sub sdiff_subset sdiff_subset)
    (yz.sub sdiff_subset sdiff_subset)]
  rw [sub_sum,sub_sum,sub_sum]
  unfold ratio two
  refine congrArg (fun a : ℝ => _ + z*a) (sum_congr rfl fun y hy => ?_)
  by_cases h : y ∈ N F x
  · simp [three,h]
  rw [if_neg h,sub_sum]
  refine congrArg (fun a : ℝ => z*a) (sum_congr rfl fun w hw => ?_)
  by_cases e : w ∈ N F x <;> by_cases f : w ∈ N F y <;> simp [three,h,e,f]


lemma eval_three (v : Rec K z V) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (gg : sep K F G G) (gx : Disjoint G X) (gy : Disjoint G Y) (gz : Disjoint G Z)
    (yx : Disjoint Y X) (zx : Disjoint Z X) (zy : Disjoint Z Y)
    (xx : clique K X) (yy : clique K Y) (zz : clique K Z)
    (xg : sep K F X G) (yg : sep K F Y G) (zg : sep K F Z G)
    (xy : sep K F X Y) (xz : sep K F X Z) (yz : sep K F Y Z) :
    V (G ∪ Z ∪ Y ∪ X) / W G =
      (1-mass F W z G X)*(1-mass F W z G Y)*(1-mass F W z G Z) -
      (1-mass F W z G X)*cross F W z G Y Z -
      (1-mass F W z G Y)*cross F W z G X Z -
      (1-mass F W z G Z)*cross F W z G X Y - triple F W z G X Y Z := by
  have term (x : Fin n) (hx : x ∈ X) :
      V ((G ∪ Z ∪ Y) \ N K x) / W G =
      ratio F W G x - z * ∑ w ∈ Z, two F W G x w - z * ∑ y ∈ Y, two F W G x y +
      z * ∑ y ∈ Y, z * ∑ w ∈ Z, three F W G x y w := by
    rw [union_sdiff_distrib,union_sdiff_distrib,xg.erase hx,xz.erase hx,xy.erase hx]
    exact eval_reduced v r gg gy gz zy yy zz yg zg yz x
  have d : Disjoint (G ∪ Z ∪ Y) X :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨gx,zx⟩,yx⟩
  rw [clique_add v d xx,sub_div,mul_div_assoc,sum_div,
    eval_two_base v r pos gg gy gz zy yy zz yg zg yz,
    sum_congr rfl term,sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  have u := @cost_both n F W z G Y Z
  have t := @cost_both n F W z G X Y
  have w := @cost_both n F W z G X Z
  rw [cost_third]
  unfold both mass joint at *
  linarith only [u,t,w,congrArg (fun a => a*(z*∑ x ∈ X, ratio F W G x)) u,
    congrArg (fun a => a*(z*∑ y ∈ Y, ratio F W G y)) w,
    congrArg (fun a => a*(z*∑ v ∈ Z, ratio F W G v)) t]


lemma eval_extra (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G)
    {U H : Finset (Fin n)} (gx : Disjoint G X) (xx : clique K X)
    (xg : sep K F X G) (uh : Disjoint U H) (hh : clique K H)
    (del : ∀ x ∈ H, U \ N K x = (G \ N F x) ∪ (X \ N F x)) :
    V (U ∪ H) / W G = V U / W G -
      (1-mass F W z G X)*mass F W z G H - cross F W z G H X := by
  have term (x : Fin n) (hx : x ∈ H) :
      V (U \ N K x) / W G = ratio F W G x - z * ∑ u ∈ X, two F W G x u := by
    rw [del x hx,eval_one v r (gg.sub sdiff_subset sdiff_subset)
      (gx.mono sdiff_subset sdiff_subset) (xx.sub sdiff_subset)
      (xg.sub sdiff_subset sdiff_subset),sub_sum]
    rfl
  rw [clique_add v uh hh,sub_div,mul_div_assoc,sum_div,sum_congr rfl term,sum_sub_distrib,
    mul_sub]
  change _ - (mass F W z G H - both F W z G H X) = _
  rw [cost_both]
  ring

lemma eval_last (v : Rec K z V) (r : Rec F z W) (gg : sep K F G G)
    {U H : Finset (Fin n)} (uh : Disjoint U H) (hh : clique K H)
    (del : ∀ x ∈ H, U \ N K x = G \ N F x) :
    V (U ∪ H) / W G = V U / W G - mass F W z G H := by
  have term (x : Fin n) (hx : x ∈ H) :
      V (U \ N K x) / W G = ratio F W G x := by
    rw [del x hx,unchanged v r (gg.sub sdiff_subset sdiff_subset)]
    rfl
  rw [clique_add v uh hh,sub_div,mul_div_assoc,sum_div,sum_congr rfl term]
  rfl


def solo (X Y Z : Finset (Fin n)) := X \ (Y ∪ Z)
def pair (X Y Z : Finset (Fin n)) := (Y ∩ Z) \ X
def core (X Y Z : Finset (Fin n)) := X ∩ Y ∩ Z
def base (X Y Z : Finset (Fin n)) := univ \ (X ∪ Y ∪ Z)

lemma nearby (F : Finset (Finset (Fin n))) (R S T : Finset (Fin n)) (x y : Fin n) :
    y ∈ N (insert T (insert S (insert R F))) x ↔
      (x ∈ R ∧ y ∈ R) ∨ (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) ∨ y ∈ N F x := by
  simp only [N,mem_biUnion,mem_filter,mem_insert,id_eq]
  constructor
  · rintro ⟨J,⟨h,hx⟩,hy⟩
    rcases h with rfl|rfl|rfl|h
    · tauto
    · tauto
    · tauto
    exact Or.inr (Or.inr (Or.inr ⟨J,⟨h,hx⟩,hy⟩))
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨J,⟨h,hx⟩,hy⟩)
    · exact ⟨R,⟨by tauto,a⟩,b⟩
    · exact ⟨S,⟨by tauto,a⟩,b⟩
    · exact ⟨T,⟨by tauto,a⟩,b⟩
    · exact ⟨J,⟨by tauto,hx⟩,hy⟩

def pen (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ)
    (G X A Y Z : Finset (Fin n)) :=
  (1-mass F W z G X)*(mass F W z G A + cross F W z G Y Z) + cross F W z G A X

end
end ColoringDiff

open Finset ColoringProjection ColoringDiff in
set_option maxHeartbeats 3000000 in
theorem coloring_profile_projection_expansion {n : ℕ} {F : Finset (Finset (Fin n))}
    {z : ℝ} {W V : Finset (Fin n) → ℝ} (R S T : Finset (Fin n))
    (r : Rec F z W) (v : Rec (insert T (insert S (insert R F))) z V) (pos : ∀ U, 0 < W U) :
    let G := base R S T
    let X := solo R S T
    let Y := solo S R T
    let Z := solo T R S
    let A := pair R S T
    let B := pair S R T
    let C := pair T R S
    let H := core R S T
    V univ / W G =
      (1-mass F W z G X)*(1-mass F W z G Y)*(1-mass F W z G Z) -
      pen F W z G X A Y Z - pen F W z G Y B X Z - pen F W z G Z C X Y -
      mass F W z G H - triple F W z G X Y Z := by
  intro G X Y Z A B C H
  let K := insert T (insert S (insert R F))
  have dGX : Disjoint G X := by
    rw [disjoint_left]; intro i
    simp only [G,X,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have dGY : Disjoint G Y := by
    rw [disjoint_left]; intro i
    simp only [G,Y,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have dGZ : Disjoint G Z := by
    rw [disjoint_left]; intro i
    simp only [G,Z,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have dYX : Disjoint Y X := by
    rw [disjoint_left]; intro i
    simp only [X,Y,solo,mem_sdiff,mem_union]; tauto
  have dZX : Disjoint Z X := by
    rw [disjoint_left]; intro i
    simp only [X,Z,solo,mem_sdiff,mem_union]; tauto
  have dZY : Disjoint Z Y := by
    rw [disjoint_left]; intro i
    simp only [Y,Z,solo,mem_sdiff,mem_union]; tauto
  have sGG : sep K F G G := by
    intro x hx y hy
    simp only [K,G,nearby,base,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sXG : sep K F X G := by
    intro x hx y hy
    simp only [K,G,X,nearby,base,solo,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sYG : sep K F Y G := by
    intro x hx y hy
    simp only [K,G,Y,nearby,base,solo,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sZG : sep K F Z G := by
    intro x hx y hy
    simp only [K,G,Z,nearby,base,solo,mem_sdiff,mem_union,mem_univ] at hx hy ⊢; tauto
  have sXY : sep K F X Y := by
    intro x hx y hy
    simp only [K,X,Y,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have sXZ : sep K F X Z := by
    intro x hx y hy
    simp only [K,X,Z,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have sYZ : sep K F Y Z := by
    intro x hx y hy
    simp only [K,Y,Z,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cX : clique K X := by
    intro x hx y hy
    simp only [K,X,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cY : clique K Y := by
    intro x hx y hy
    simp only [K,Y,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cZ : clique K Z := by
    intro x hx y hy
    simp only [K,Z,nearby,solo,mem_sdiff,mem_union] at hx hy ⊢; tauto
  have cA : clique K A := by
    intro x hx y hy
    simp only [K,A,nearby,pair,mem_sdiff,mem_inter] at hx hy ⊢; tauto
  have cB : clique K B := by
    intro x hx y hy
    simp only [K,B,nearby,pair,mem_sdiff,mem_inter] at hx hy ⊢; tauto
  have cC : clique K C := by
    intro x hx y hy
    simp only [K,C,nearby,pair,mem_sdiff,mem_inter] at hx hy ⊢; tauto
  have cH : clique K H := by
    intro x hx y hy
    simp only [K,H,nearby,core,mem_inter] at hx hy ⊢; tauto
  have dA : Disjoint (G ∪ Z ∪ Y ∪ X) A := by
    rw [disjoint_left]; intro i
    simp only [G,X,Y,Z,A,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have lA (x : Fin n) (hx : x ∈ A) : (G ∪ Z ∪ Y ∪ X) \ ColoringScan.N K x = (G \ ColoringScan.N F x) ∪ (X \ ColoringScan.N F x) := by
    ext y
    simp only [K,G,X,Y,Z,A,nearby,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢; tauto
  have dB : Disjoint (G ∪ Z ∪ Y ∪ X ∪ A) B := by
    rw [disjoint_left]; intro i
    simp only [G,X,Y,Z,A,B,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have lB (x : Fin n) (hx : x ∈ B) : (G ∪ Z ∪ Y ∪ X ∪ A) \ ColoringScan.N K x = (G \ ColoringScan.N F x) ∪ (Y \ ColoringScan.N F x) := by
    ext y
    simp only [K,G,X,Y,Z,A,B,nearby,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢; tauto
  have dC : Disjoint (G ∪ Z ∪ Y ∪ X ∪ A ∪ B) C := by
    rw [disjoint_left]; intro i
    simp only [G,X,Y,Z,A,B,C,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have lC (x : Fin n) (hx : x ∈ C) : (G ∪ Z ∪ Y ∪ X ∪ A ∪ B) \ ColoringScan.N K x = (G \ ColoringScan.N F x) ∪ (Z \ ColoringScan.N F x) := by
    ext y
    simp only [K,G,X,Y,Z,A,B,C,nearby,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢; tauto
  have dH : Disjoint (G ∪ Z ∪ Y ∪ X ∪ A ∪ B ∪ C) H := by
    rw [disjoint_left]; intro i
    simp only [G,X,Y,Z,A,B,C,H,base,solo,pair,core,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have lH (x : Fin n) (hx : x ∈ H) : (G ∪ Z ∪ Y ∪ X ∪ A ∪ B ∪ C) \ ColoringScan.N K x = G \ ColoringScan.N F x := by
    ext y
    simp only [K,G,X,Y,Z,A,B,C,H,nearby,base,solo,pair,core,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢; tauto
  have whole : G ∪ Z ∪ Y ∪ X ∪ A ∪ B ∪ C ∪ H = univ := by
    ext x
    simp only [G,X,Y,Z,A,B,C,H,base,solo,pair,core,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  rw [← whole,eval_last v r sGG dH cH lH,
    eval_extra v r sGG dGZ cZ sZG dC cC lC,
    eval_extra v r sGG dGY cY sYG dB cB lB,
    eval_extra v r sGG dGX cX sXG dA cA lA,
    eval_three v r pos sGG dGX dGY dGZ dYX dZX dZY cX cY cZ sXG sYG sZG sXY sXZ sYZ]
  unfold pen
  ring
