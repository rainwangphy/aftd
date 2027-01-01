import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformPairing
import AFTD.Kb.Tcs.UlamGridSelection
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.Tcs.UlamExteriorExpansion
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamOrdinaryOrdersLoss
import AFTD.Kb.Tcs.UlamStoppedTransport

/-!
# ulam_uniform_selection

Topic: combinatorics   Node: 5d7920558c03

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

On a prime grid with arbitrary dimension, suppose X,Y are nonempty sets of strings of log inverse density at most J+4. On labels in A each color of width M occurs in fraction at most p on each side. Under the displayed size and price conditions there are strings x in X and y in Y with disjoint colors at every label in A. Outside at most 2K exceptions, the cyclic coordinate sums use at most D values.
-/

set_option maxHeartbeats 1200000
namespace UWideSelect
open Finset UPath UBound ULong
open scoped Classical

-- OP-4544, IN-3879. Adapt the incidence and shared-color estimates from
-- UPolyPick.flag_incidence and UPolyPick.flag_joint in UlamGridSelection.
-- Marks may depend on both components of one draw. Only its first component
-- determines the colors and has the uniform marginal.

private lemma incidence {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : α → ℝ} {m : ℕ} (pn : ∀ x, 0 ≤ P x) (pt : ∑ x, P x = 1)
    (C : α → Finset ι) (cap : ∀ x, (C x).card ≤ m) :
    (∑ i : ι, ∑ x with i ∈ C x, P x) ≤ (m : ℝ) := by
  calc
    _ = ∑ x, ∑ i : ι, if i ∈ C x then P x else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ x, (m : ℝ) * P x := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_ite_mem (C x) (fun _ => P x), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap x) (pn x)
    _ = _ := by rw [← mul_sum, pt, mul_one]

private lemma flag_joint {α β ι : Type} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι]
    {ρ p : ℝ} {m : ℕ} {P : α → ℝ} {Q : β → ℝ} {W : α → β → ℝ}
    (rn : 0 ≤ ρ) (pp : 0 < p) (small : 16*(m:ℝ)*(p+2*ρ) ≤ 1)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (wn : ∀ x y, 0 ≤ W x y)
    (pt : ∑ x, P x = 1) (qt : ∑ y, Q y = 1) (mix : UGrid.Mix P Q W ρ)
    (C : α → Finset ι) (D : β → Finset ι)
    (cap : ∀ x, (C x).card ≤ m) (dap : ∀ y, (D y).card ≤ m)
    (left : ∀ i : ι, (∑ x with i ∈ C x, P x) ≤ p)
    (right : ∀ i : ι, (∑ y with i ∈ D y, Q y) ≤ p)
    (E : α → β → Prop) (bad : ∀ x y, E x y → ∃ i, i ∈ C x ∧ i ∈ D y) :
    UGrid.joint W E ≤ 1/16 := by
  let a (i : ι) := ∑ x with i ∈ C x, P x
  let b (i : ι) := ∑ y with i ∈ D y, Q y
  have totalA : (∑ i, a i) ≤ (m:ℝ) := incidence pn pt C cap
  have totalB : (∑ i, b i) ≤ (m:ℝ) := incidence qn qt D dap
  have point (i : ι) : UGrid.joint W (fun x y => i ∈ C x ∧ i ∈ D y) ≤
      (a i + b i) * (p+2*ρ) / 2 := by
    have an : 0 ≤ a i := sum_nonneg fun x _ => pn x
    have bn : 0 ≤ b i := sum_nonneg fun y _ => qn y
    have e := mix (fun x => i ∈ C x) (fun y => i ∈ D y)
    have ea : UGrid.pr P (fun x => i ∈ C x) = a i := by
      unfold UGrid.pr a
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : i ∈ C x <;> simp [h]
    have eb : UGrid.pr Q (fun y => i ∈ D y) = b i := by
      unfold UGrid.pr b
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : i ∈ D y <;> simp [h]
    rw [ea,eb] at e
    refine e.trans ?_
    have al : a i ≤ p := left i
    have bl : b i ≤ p := right i
    linarith only [mul_le_mul_of_nonneg_left al bn, mul_le_mul_of_nonneg_left bl an]
  calc
    _ ≤ ∑ i, UGrid.joint W (fun x y => i ∈ C x ∧ i ∈ D y) := by
      unfold UGrid.joint
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      by_cases hit : E x y
      · obtain ⟨i,hi⟩ := bad x y hit
        rw [if_pos hit]
        refine le_trans ?_ (single_le_sum ?_ (mem_univ i))
        · rw [if_pos hi]
        · intro j _
          split <;> first | exact wn x y | exact le_rfl
      · rw [if_neg hit]
        refine sum_nonneg fun i _ => ?_
        split <;> first | exact wn x y | exact le_rfl
    _ ≤ ∑ i, (a i + b i) * (p+2*ρ) / 2 := sum_le_sum fun i _ => point i
    _ = ((∑ i, a i) + (∑ i, b i)) * (p+2*ρ) / 2 := by
      rw [← sum_div, ← sum_mul, sum_add_distrib]
    _ ≤ _ := by
      have pair := mul_le_mul_of_nonneg_right (add_le_add totalA totalB)
        (show 0 ≤ p+2*ρ by positivity)
      linarith only [pair,small]

variable {n N D K : ℕ} [NeZero N]

private noncomputable def keys (K : ℕ) (C : ZMod N → Finset (Fin N)) (A : Pool n)
    (S : Draw n N → Pool n) (x : Draw n N) : Finset (Fin n × Fin N) :=
  if (S x).card ≤ K then
    (S x ∩ A).biUnion fun i => (C (x.1 i)).image fun c => (i,c)
  else ∅

private lemma keys_mem (K : ℕ) (C : ZMod N → Finset (Fin N)) (A : Pool n)
    (S : Draw n N → Pool n) (x : Draw n N) (i : Fin n) (c : Fin N) :
    (i,c) ∈ keys K C A S x ↔ (S x).card ≤ K ∧ i ∈ S x ∧ i ∈ A ∧ c ∈ C (x.1 i) := by
  by_cases h : (S x).card ≤ K
  · rw [keys, if_pos h, mem_biUnion]
    constructor
    · rintro ⟨j,hj,e⟩
      obtain ⟨d,hd,t⟩ := mem_image.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      exact ⟨h,(mem_inter.mp hj).1,(mem_inter.mp hj).2,hd⟩
    rintro ⟨_,l,r,t⟩
    exact ⟨i,mem_inter.mpr ⟨l,r⟩,mem_image.mpr ⟨c,t,rfl⟩⟩
  simp [keys,h]

private lemma keys_card (K : ℕ) (C : ZMod N → Finset (Fin N)) (two : ∀ j, (C j).card ≤ 2)
    (A : Pool n) (S : Draw n N → Pool n) (x : Draw n N) :
    (keys K C A S x).card ≤ 2*K := by
  by_cases h : (S x).card ≤ K
  · rw [keys, if_pos h]
    calc
      _ ≤ ∑ i ∈ S x ∩ A, ((C (x.1 i)).image fun c => (i,c)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ S x ∩ A, 2 := sum_le_sum fun i _ => card_image_le.trans (two _)
      _ ≤ 2*K := by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left 2 ((card_le_card inter_subset_left).trans h)
  simp [keys,h]

private lemma key_prob {p : ℝ} (pp : 0 < p) (K : ℕ) (C : ZMod N → Finset (Fin N))
    (A : Pool n) (S : Draw n N → Pool n) (X : Finset (Row n N)) (xn : X.Nonempty)
    (P : Draw n N → ℝ) (pn : ∀ x, 0 ≤ P x) (row : ∀ x, ∑ u, P (x,u) = uniformOn X x)
    (bound : ∀ i ∈ A, ∀ c : Fin N, ((X.filter fun x => c ∈ C (x i)).card:ℝ) ≤ p*X.card) :
    ∀ j : Fin n × Fin N, (∑ x with j ∈ keys K C A S x, P x) ≤ p := by
  rintro ⟨i,c⟩
  by_cases hi : i ∈ A
  · calc
      _ ≤ ∑ x : Draw n N with c ∈ C (x.1 i), P x := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => pn x)
        intro x hx
        have h := (keys_mem K C A S x i c).mp (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,h.2.2.2⟩
      _ = ∑ x : Row n N with c ∈ C (x i), uniformOn X x := by
        rw [sum_filter, Fintype.sum_prod_type, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : c ∈ C (x i) <;> simp [h,row]
      _ ≤ p := by
        have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
        have eq := usum X (fun x => if c ∈ C (x i) then 1 else 0)
        simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at eq
        rw [eq,div_le_iff₀ xp]
        simpa using bound i hi c
  simp [keys_mem,hi,pp.le]

lemma pick {ρ p : ℝ} (rn : 0 ≤ ρ) (pp : 0 < p)
    (small : 16*((2*K:ℕ):ℝ)*(p+2*ρ) ≤ 1)
    (C : ZMod N → Finset (Fin N)) (two : ∀ i, (C i).card ≤ 2)
    (X Y : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty) (A : Pool n)
    (left : ∀ i ∈ A, ∀ c : Fin N, ((X.filter fun x => c ∈ C (x i)).card:ℝ) ≤ p*X.card)
    (right : ∀ i ∈ A, ∀ c : Fin N, ((Y.filter fun y => c ∈ C (y i)).card:ℝ) ≤ p*Y.card)
    (P Q : Draw n N → ℝ) (W : Draw n N → Draw n N → ℝ) (S T : Draw n N → Pool n)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (wn : ∀ x y, 0 ≤ W x y)
    (row : ∀ x, ∑ z, P (x,z) = uniformOn X x) (col : ∀ y, ∑ z, Q (y,z) = uniformOn Y y)
    (mix : UGrid.Mix P Q W ρ)
    (good : 1/4 < UGrid.joint W (fun x y =>
      x.1 ∈ X ∧ y.1 ∈ Y ∧ (S x).card ≤ K ∧ (T y).card ≤ K ∧
      (∃ r : Fin D → ZMod N, ∀ i ∉ S x ∪ T y, ∃ j, r j = x.1 i + y.1 i) ∧
      ∀ i ∉ S x ∩ T y, Disjoint (C (x.1 i)) (C (y.1 i)))) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ (r : Fin D → ZMod N) (Z : Finset (Fin n)),
      Z.card ≤ 2*K ∧ (∀ i ∉ Z, ∃ h, r h = x i + y i) ∧
      ∀ i ∈ A, Disjoint (C (x i)) (C (y i)) := by
  have pt : ∑ x, P x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [row, unit X xn]
  have qt : ∑ y, Q y = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [col, unit Y yn]
  by_contra no
  apply not_le.mpr good
  refine le_trans (flag_joint rn pp small pn qn wn pt qt mix
    (keys K C A S) (keys K C A T) (keys_card K C two A S) (keys_card K C two A T)
    (key_prob pp K C A S X xn P pn row left) (key_prob pp K C A T Y yn Q qn col right)
    _ ?_) (by norm_num : (1:ℝ)/16 ≤ 1/4)
  rintro x y ⟨hx,hy,ls,rt,⟨r,sums⟩,outside⟩
  by_contra none
  apply no
  refine ⟨x.1,hx,y.1,hy,r,S x ∪ T y,(card_union_le _ _).trans (by omega),sums,?_⟩
  intro i ia
  by_cases both : i ∈ S x ∩ T y
  · obtain ⟨l,t⟩ := mem_inter.mp both
    by_contra clash
    obtain ⟨c,cl,cr⟩ := not_disjoint_iff.mp clash
    exact none ⟨(i,c),(keys_mem K C A S x i c).mpr ⟨ls,l,ia,cl⟩,
      (keys_mem K C A T y i c).mpr ⟨rt,t,ia,cr⟩⟩
  exact outside i both

end UWideSelect

namespace UWideMix
open Finset UPath UBound
open scoped BigOperators Classical
variable {n N k M K B D : ℕ} [Fact N.Prime] [NeZero D]

lemma coordinate (S : Finset (ZMod N)) (j : Fin D) :
    (𝔼 s : Seeds D N, if s j ∈ S then (1:ℝ) else 0) = S.card / (N:ℝ) := by
  let f := fun s : Seeds D N => if s j ∈ S then (1:ℝ) else 0
  let h := fun z : ZMod N => fun _ : Fin D => z
  have rot (z : ZMod N) : (𝔼 s, f (s + h z)) = 𝔼 s, f s :=
    Fintype.expect_equiv (Equiv.addRight (h z)) _ _ (fun _ => rfl)
  have atS (s : Seeds D N) : (𝔼 z, f (s + h z)) = S.card / (N:ℝ) := by
    refine Eq.trans (Fintype.expect_equiv (Equiv.addLeft (s j)) _ (fun x =>
      if x ∈ S then (1:ℝ) else 0) (fun _ => rfl)) ?_
    rw [Fintype.expect_eq_sum_div_card,sum_boole,ZMod.card]
    simp
  calc
    _ = 𝔼 z, 𝔼 s, f (s + h z) := by simp only [rot,Fintype.expect_const]; rfl
    _ = _ := by rw [expect_comm]; simp only [atS,Fintype.expect_const]

lemma seed_cost {C : ℕ} (S : Finset (ZMod N)) (sc : S.card ≤ C) (budget : 8*D*C ≤ N)
    (W : Seeds D N → Colors n D → Unit → Prop)
    (hit : ∀ s c e, W s c e → ∃ j, s j ∈ S) :
    (𝔼 s, 𝔼 c, 𝔼 e, if W s c e then (1:ℝ) else 0) ≤ 1/8 := by
  let cost (s : Seeds D N) (j : Fin D) : ℝ := if s j ∈ S then 1 else 0
  have nn (s j) : 0 ≤ cost s j := by unfold cost; split <;> norm_num
  calc
    _ ≤ 𝔼 s, ∑ j, cost s j := by
      refine expect_le_expect fun s _ => expect_le univ_nonempty fun c _ =>
        expect_le univ_nonempty fun e _ => ?_
      split
      · next h =>
        obtain ⟨j,hj⟩ := hit s c e h
        exact (show 1 = cost s j by simp [cost,hj]).trans_le
          (single_le_sum (fun i _ => nn s i) (mem_univ j))
      exact sum_nonneg fun j _ => nn s j
    _ ≤ _ := by
      unfold cost
      rw [expect_sum_comm]
      simp_rw [coordinate]
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_div_assoc]
      have np : 0 < (N:ℝ) := by exact_mod_cast (Fact.out (p:=N.Prime)).pos
      rw [div_le_iff₀ np]
      have le : 8 * (D:ℝ)*S.card ≤ N := by
        exact_mod_cast (Nat.mul_le_mul_left (8*D) sc).trans budget
      linarith only [le]

def pre (g : Equiv.Perm (ZMod N)) (_ : Unit) : Equiv.Perm (Row n N) where
  toFun x := fun i => -g (x i)
  invFun y := fun i => g.symm (-y i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

def hazard (g : Equiv.Perm (ZMod N)) (E : Row n N → Row n N → Finset (ZMod N))
    (x : Sample n N) (v : Row n N) := ∃ i, v i - g (x.2 i) ∈ E x.1 x.2
def danger (g : Equiv.Perm (ZMod N)) (E : Row n N → Row n N → Finset (ZMod N))
    (y : Sample n N) (u : Row n N) := ∃ i, y.2 i - g (u i) ∈ E y.1 y.2

lemma rotation (g : Equiv.Perm (ZMod N)) (s : Seeds D N) (c : Colors n D)
    (e : Unit) (x : Row n N) (i : Fin n) :
    family D (pre g) s c e x i = g (x i) + s (c i) := by
  change s (c i) - -g (x i) = _
  abel

lemma safe {C : ℕ} (a b : UStop.Pair N) (g : Equiv.Perm (ZMod N))
    (E H : Row n N → Row n N → Finset (ZMod N))
    (small : ∀ x u, (E x u).card ≤ C) (tiny : ∀ y v, (H y v).card ≤ C)
    (budget : 8*D*C ≤ N) :
    Cheap (family D (pre g)) a K (hazard g E) ∧
    Cheap (back (family D (pre g))) b K (danger g H) := by
  constructor
  · intro x _
    refine seed_cost _ (small x.1 x.2) budget _ ?_
    rintro s c e ⟨i,h⟩
    exact ⟨c i, by rwa [rotation,add_sub_cancel_left] at h⟩
  intro y _
  refine seed_cost _ (tiny y.1 y.2) budget _ ?_
  rintro s c e ⟨i,h⟩
  let u := back (family D (pre g)) s c e y.2
  have eq : family D (pre g) s c e u = y.2 := Equiv.apply_symm_apply _ _
  have hi : y.2 i - g (u i) = s (c i) := by
    have hx := rotation g s c e u i
    rw [eq] at hx
    rw [hx,add_sub_cancel_left]
  exact ⟨c i,hi ▸ h⟩

end UWideMix

open UWideMix UPath UBound Finset

theorem ulam_uniform_selection {n N J D K B R M : ℕ} [Fact N.Prime] [NeZero R] {ρ p : ℝ}
    (rp : 0 < ρ) (pp : 0 < p) (small : 16*((2*K:ℕ):ℝ)*(p+2*ρ) ≤ 1)
    (budget : 1 ≤ (R:ℝ)*ρ^2) (kp : K=2^17*(J+6)) (bp : 0 < B)
    (lines : 32*B*R ≤ D) (bn : B ≤ N) (cost : 8*R*(4*(4+K)*(8*(N/B)+1)) ≤ N)
    (mp : 0 < M) (mb : M ≤ N/B)
    (X Y : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) ≤ ((J+3:ℕ):ℝ)+1)
    (full : Real.log ((N:ℝ)^n/Y.card) ≤ ((J+3:ℕ):ℝ)+1)
    (A : Pool n)
    (left : ∀ i ∈ A, ∀ c : Fin N, ((X.filter fun x => c ∈ URank.colors M (x i)).card:ℝ) ≤ p*X.card)
    (right : ∀ i ∈ A, ∀ c : Fin N, ((Y.filter fun y => c ∈ URank.colors M (y i)).card:ℝ) ≤ p*Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ (r : Fin D → ZMod N) (Z : Finset (Fin n)),
      Z.card ≤ 2*K ∧ (∀ i ∉ Z, ∃ j, r j = x i + y i) ∧
      ∀ i ∈ A, Disjoint (URank.colors M (x i)) (URank.colors M (y i)) := by
  classical
  have rate : 2^14*(J+6) ≤ K := by omega
  obtain ⟨P,a,hp⟩ := stage X xn (by push_cast; push_cast at mass; linarith only [mass]) rate
  obtain ⟨Q,b,hq⟩ := stage Y yn (by push_cast; push_cast at full; linarith only [full]) rate
  obtain ⟨g,C,cc,cg⟩ := reverse_blocks bp bn
  obtain ⟨E,H,le,lh,away⟩ := rotation_masks (n:=n) K g (fun i => (cg i).2) a b
  obtain ⟨lr,rl⟩ := safe (K:=K) a b g E H le lh cost
  let F := family R (pre (n:=n) g)
  refine UWideSelect.pick rp.le pp small _ URank.two X Y xn yn A left right
    P Q (spread P Q F) (marks a) (marks b) hp.pos hq.pos (spread_nn P Q hp.toLaw hq.toLaw F)
    hp.row hq.row (mixing P Q hp.toLaw hq.toLaw _ ρ rp budget)
    (success P Q F X Y a b (by omega) hp hq _ _ lr rl _ ?_)
  intro x y hx hy cx cy bx by' s c e he
  have rot (i) : y.2 i = g (x.2 i) + s (c i) := by rw [←he]; exact rotation g s c e x.2 i
  refine ⟨hx,hy,cx,cy,rotated_sums a b _ _ _ _ g C cc (fun z => (cg z).1) s
    (fun i => ⟨c i,rot i⟩) lines,?_⟩
  intro i hi
  have diff : y.2 i - g (x.2 i) = s (c i) := by rw [rot,add_sub_cancel_left]
  have l : s (c i) ∉ E x.1 x.2 := fun h => bx ⟨i,by rwa [diff]⟩
  have r : s (c i) ∉ H y.1 y.2 := fun h => by' ⟨i,by rwa [diff]⟩
  have avoid := away x.1 x.2 y.1 y.2 cx cy (s (c i)) l r i hi (rot i)
  by_contra bad
  have one := URank.shared _ _ mp bad
  have two := URank.shared (y.1 i) (x.1 i) mp (fun opp => bad opp.symm)
  omega
