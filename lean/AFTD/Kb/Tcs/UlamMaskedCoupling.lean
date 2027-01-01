import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamCouplingExpansion

/-!
# ulam_masked_coupling

Topic: combinatorics   Node: 2ac594bba80d

Provenance: helper lemma. IN-3847, OP-4544. Sections 4–6 of state/campaigns/ulam_anticode_conjecture/coupling.md, for Conjecture 1 in arXiv:2403.02276 and Problem 2 in Section 6 of arXiv:2612.40620.

A thin forbidden matrix may be imposed at every unmarked coordinate of the cyclic shift coupling of two dense string families. The coupling preserves both uniform laws, the power inequality and the conditional estimate at one-sided marks.
-/

set_option maxHeartbeats 1200000

-- The last two tests depend only on the fixed mask. Thus the same shift
-- list works for any pair of rows passing their respective tests.

namespace UMask
open UPath (Row)
open Finset USeq USparse
open scoped Classical
variable {n N D : ℕ} [NeZero N] {b : ℝ}

private def nice (m : ZMod N → ZMod N → ℝ) (b : ℝ) (r : Fin D → ZMod N) (u : ZMod N → ℝ) :=
  Tests b r (testFn u u m)

private lemma combine (m : ZMod N → ZMod N → ℝ) (r : Fin D → ZMod N) (u v : ZMod N → ℝ)
    (hu : nice m b r u) (hv : nice m b r v) :
    Tests b r (testFn u v m) := by
  rintro ⟨i,a⟩
  fin_cases i
  · exact hu (0,a)
  · exact hu (1,a)
  · exact hv (2,a)
  · exact hu (3,a)
  · exact hu (4,a)
  · exact hu (5,a)

private lemma both (m : ZMod N → ZMod N → ℝ) (r : Fin D → ZMod N) (u v : ZMod N → ℝ)
    (h : Tests b r (testFn u v m)) : nice m b r u ∧ nice m b r v := by
  constructor
  · rintro ⟨i,a⟩
    fin_cases i
    · exact h (0,a)
    · exact h (1,a)
    · exact h (3,a)
    · exact h (3,a)
    · exact h (4,a)
    · exact h (5,a)
  · rintro ⟨i,a⟩
    fin_cases i
    · exact h (0,a)
    · exact h (1,a)
    · exact h (2,a)
    · exact h (2,a)
    · exact h (4,a)
    · exact h (5,a)

private lemma single (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (D : ℕ) (bp : 0 < b) (bs : b ≤ 1/20000) (u v : ZMod N → ℝ)
    (up : Law u) (ub : ∀ j, N*u j ≤ 5) (vp : Law v) (vb : ∀ j, N*v j ≤ 5)
    (Z : Finset (Fin D → ZMod N))
    (bad : ∀ r ∈ Z, ¬(nice m b r u ∧ nice m b r v)) :
    (Z.card:ℝ)*Real.exp ((D:ℝ)*b^2/1024) ≤ 12*N*(N:ℝ)^D := by
  have bd := test_bound u v m up.1 vp.1 ub vb mb
  have h := tail D bp (by linarith only [bs]) _ bd Z (fun r hr g => bad r hr (both m r u v g))
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card] at h
  push_cast at h
  exact h.trans_eq (by ring)

private lemma twin {α : Type} (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (X : Finset α) (v w : Fin n → α → ZMod N → ℝ)
    (vp : ∀ i x, Law (v i x)) (vb : ∀ i x j, N*v i x j ≤ 5)
    (wp : ∀ i x, Law (w i x)) (wb : ∀ i x j, N*w i x j ≤ 5)
    (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024)) :
    ∃ r : Fin D → ZMod N, ∃ Z ⊆ X, 8*Z.card ≤ X.card ∧
      ∀ x ∈ X, x ∉ Z → ∀ i, (nice m b r (v i x) ∧ nice m b r (w i x)) := by
  classical
  let H := Real.exp ((D:ℝ)*b^2/1024)
  let fail (r : Fin D → ZMod N) (x : α) := ∃ i, ¬(nice m b r (v i x) ∧ nice m b r (w i x))
  let F (x : α) := univ.filter fun r => fail r x
  let G (r : Fin D → ZMod N) := X.filter (fail r)
  let P := (N:ℝ)^D
  have one (x : α) : 8*((F x).card:ℝ) ≤ P := by
    let W := fun i => univ.filter fun r : Fin D → ZMod N => ¬(nice m b r (v i x) ∧ nice m b r (w i x))
    have sub : F x ⊆ univ.biUnion W := by
      intro r hr
      obtain ⟨i,hi⟩ := (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have h : (F x).card ≤ ∑ i, (W i).card := (card_le_card sub).trans card_biUnion_le
    have bound : ((F x).card:ℝ)*H ≤ n*(12*N*P) := by
      calc
        _ ≤ (∑ i, ((W i).card:ℝ))*H :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.exp_pos _).le
        _ ≤ ∑ _ : Fin n, 12*N*P := by
          rw [sum_mul]
          exact sum_le_sum fun i _ => single m mb D bp bs (v i x) (w i x) (vp i x) (vb i x) (wp i x) (wb i x) (W i)
            (fun _ hr => (mem_filter.mp hr).2)
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_mul_le_mul_right _ (show 0 < H from Real.exp_pos _)
    have pay : 96*n*(N:ℝ) ≤ H := cost.le
    have pp : 0 ≤ P := by unfold P; positivity
    linarith only [bound,mul_le_mul_of_nonneg_right pay pp]
  have eq : (∑ r, (G r).card) = ∑ x ∈ X, (F x).card := by
    simp only [F,G,card_filter]
    rw [sum_comm]
  obtain ⟨r,_,least⟩ := exists_min_image (univ : Finset (Fin D → ZMod N))
    (fun r => (G r).card) univ_nonempty
  have col : (∑ _ : Fin D → ZMod N, (G r).card) ≤ ∑ x ∈ X, (F x).card := by
    rw [← eq]
    exact sum_le_sum least
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,smul_eq_mul] at col
  refine ⟨r,G r,filter_subset _ _,?_,?_⟩
  · have pp : 0 < P := by
      have : 0 < N := NeZero.pos _
      unfold P; positivity
    have l : P*((G r).card:ℝ) ≤ ∑ x ∈ X, ((F x).card:ℝ) := by
      unfold P
      exact_mod_cast col
    have a := sum_le_sum (s := X) (fun x _ => one x)
    rw [← mul_sum,sum_const,nsmul_eq_mul] at a
    have b : (8:ℝ)*(G r).card ≤ X.card :=
      le_of_mul_le_mul_right (by linarith only [l,a]) pp
    exact_mod_cast b
  intro x hx ng i
  exact of_not_not fun h => ng (mem_filter.mpr ⟨hx,i,h⟩)


private lemma choosePair (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (X Y : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (v w : Fin n → Row n N → ZMod N → ℝ)
    (vp : ∀ i x, Law (v i x)) (vb : ∀ i x j, N*v i x j ≤ 5)
    (wp : ∀ i x, Law (w i x)) (wb : ∀ i x j, N*w i x j ≤ 5)
    (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024)) :
    ∃ (r : Fin D → ZMod N) (E F : Finset (Row n N)),
      8*E.card ≤ X.card ∧ 8*F.card ≤ Y.card ∧
      ∀ x ∈ X, x ∉ E → ∀ y ∈ Y, y ∉ F →
        ∀ i, Tests b r (testFn (v i x) (w i y) m) := by
  obtain ⟨r,Z,_,sz,good⟩ := twin m mb (X ×ˢ Y)
    (fun i z => v i z.1) (fun i z => w i z.2)
    (fun i z => vp i _) (fun i z => vb i _) (fun i z => wp i _) (fun i z => wb i _) bp bs cost
  let E := X.filter fun x => ¬∀ i, nice m b r (v i x)
  let F := Y.filter fun y => ¬∀ i, nice m b r (w i y)
  have e : E ×ˢ Y ⊆ Z := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨ax,hx⟩ := mem_filter.mp hx
    by_contra hz
    exact hx fun i => (good (x,y) (mem_product.mpr ⟨ax,hy⟩) hz i).1
  have f : X ×ˢ F ⊆ Z := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨ay,hy⟩ := mem_filter.mp hy
    by_contra hz
    exact hy fun i => (good (x,y) (mem_product.mpr ⟨hx,ay⟩) hz i).2
  have a := (Nat.mul_le_mul_left _ (card_le_card e)).trans sz
  have c := (Nat.mul_le_mul_left _ (card_le_card f)).trans sz
  rw [card_product,card_product,← Nat.mul_assoc] at a
  rw [card_product,card_product,Nat.mul_left_comm] at c
  refine ⟨r,E,F,Nat.le_of_mul_le_mul_right a (card_pos.mpr yn),
    Nat.le_of_mul_le_mul_left c (card_pos.mpr xn),?_⟩
  intro x hx ex y hy fy i
  exact combine m r _ _
    (of_not_not (fun h => ex (mem_filter.mpr ⟨hx,fun g => h (g i)⟩)))
    (of_not_not (fun h => fy (mem_filter.mpr ⟨hy,fun g => h (g i)⟩)))
end UMask

section
namespace UMask
open UCell (Prepared)
open Finset USeq USparse UHyper
variable {N D : ℕ} [NeZero N] {s b a c : ℝ} {p q u v : ZMod N → ℝ}

private noncomputable def level (p f : ZMod N → ℝ) (s : ℝ) :=
  (∑ i, p i * (f i)^s)^(1/s)

private lemma avg_le (hp : Law p) (lo : 1 < s) {f : ZMod N → ℝ} (fn : ∀ i, 0 ≤ f i) :
    ∑ i, p i * f i ≤ level p f s :=
  Real.arith_mean_le_rpow_mean univ p f (fun i _ => hp.1 i) hp.2 (fun i _ => fn i) lo.le

private lemma factor (p q f g : ZMod N → ℝ) :
    (∑ i, ∑ j, p i * q j * f i * g j) = (∑ i, p i * f i) * (∑ j, q j * g j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma independent (lo : 1 < s) (pp : Law p) (qq : Law q) :
    HC p q (fun i j => p i * q j) s := by
  intro f g fn gn
  rw [factor]
  have h := avg_le pp lo fn
  have t : 0 ≤ ∑ i, p i * f i := sum_nonneg fun i _ => mul_nonneg (pp.1 i) (fn i)
  exact mul_le_mul h (avg_le qq lo gn)
    (sum_nonneg fun j _ => mul_nonneg (qq.1 j) (gn j)) (t.trans h)

-- Collapse the good part to one point carrying its conditional power mean.
private lemma lift_mean (lo : 1 < s) (pp : Law p) (hu : Law u)
    (an : 0 ≤ a) (au : ∀ i, a*u i ≤ p i)
    (f : ZMod N → ℝ) (fn : ∀ i, 0 ≤ f i) :
    0 ≤ (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) ∧
      (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) ≤ level p f s := by
  let w (o : Option (ZMod N)) := o.elim a (fun i => p i - a*u i)
  let z (o : Option (ZMod N)) := o.elim (level u f s) f
  have nn : 0 ≤ ∑ i, u i * (f i)^s :=
    sum_nonneg fun i _ => mul_nonneg (hu.1 i) (Real.rpow_nonneg (fn i) _)
  have wn (o) : 0 ≤ w o := by
    cases o with
    | none => exact an
    | some i => exact sub_nonneg.mpr (au i)
  have zn (o) : 0 ≤ z o := by
    cases o with
    | none => exact Real.rpow_nonneg nn _
    | some i => exact fn i
  have wt : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]
    change a + (∑ i, (p i - a*u i)) = 1
    rw [sum_sub_distrib, ← mul_sum, pp.2, hu.2]
    ring
  have moment : level u f s ^ s = ∑ i, u i * (f i)^s := by
    unfold level
    rw [one_div, Real.rpow_inv_rpow nn (zero_lt_one.trans lo).ne']
  have m1 : (∑ o, w o * z o) =
      (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) := by
    rw [Fintype.sum_option]
    change a * level u f s + (∑ i, (p i - a*u i) * f i) = _
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  have ms : (∑ o, w o * (z o)^s) = ∑ i, p i * (f i)^s := by
    rw [Fintype.sum_option]
    change a * level u f s ^ s + (∑ i, (p i - a*u i) * (f i)^s) = _
    rw [moment]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  have bound := Real.arith_mean_le_rpow_mean univ w z
    (fun i _ => wn i) wt (fun i _ => zn i) lo.le
  rw [ms] at bound
  rw [← m1]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (wn i) (zn i), bound⟩

private lemma scaled_le (au : ∀ i, a*u i ≤ p i) {f : ZMod N → ℝ} (fn : ∀ i, 0 ≤ f i) :
    a * (∑ i, u i * f i) ≤ ∑ i, p i * f i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (au i) (fn i)

private lemma scalar {P Q A B U V Z : ℝ} (an : 0 ≤ a) (cn : 0 ≤ c)
    (pa : a*A ≤ P) (qb : c*B ≤ Q) (left : A ≤ U) (right : B ≤ V) (hh : Z ≤ U*V) :
    P*Q + a*c*(Z - A*B) ≤ (P + a*(U-A)) * (Q + c*(V-B)) := by
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg an cn),
    mul_nonneg (sub_nonneg.mpr pa) (mul_nonneg cn (sub_nonneg.mpr right)),
    mul_nonneg (sub_nonneg.mpr qb) (mul_nonneg an (sub_nonneg.mpr left))]

private lemma splice (lo : 1 < s) (pp : Law p) (qq : Law q) (hu : Law u) (hv : Law v)
    (an : 0 ≤ a) (cn : 0 ≤ c) (au : ∀ i, a*u i ≤ p i) (cv : ∀ j, c*v j ≤ q j)
    (M : ZMod N → ZMod N → ℝ) (hc : HC u v M s) :
    HC p q (fun i j => p i*q j + a*c*(M i j - u i*v j)) s := by
  intro f g fn gn
  have lf := lift_mean lo pp hu an au f fn
  have rg := lift_mean lo qq hv cn cv g gn
  have bound := scalar an cn (scaled_le au fn) (scaled_le cv gn)
    (avg_le hu lo fn) (avg_le hv lo gn) (hc f g fn gn)
  refine le_trans ?_ (mul_le_mul lf.2 rg.2 rg.1 (lf.1.trans lf.2))
  refine le_trans (le_of_eq ?_) bound
  have dist (i j) :
      (p i*q j + a*c*(M i j - u i*v j)) * f i * g j =
      p i*q j * f i * g j + a*c*(M i j * f i * g j - u i*v j * f i * g j) := by ring
  simp only [dist, sum_add_distrib, ← mul_sum, sum_sub_distrib, factor]

private lemma marked_zero (an : 0 ≤ a) (x : ZMod N → ℝ) (xn : ∀ i, 0 ≤ x i)
    (z : a * (∑ i, x i) = 0) (i : ZMod N) : a * x i = 0 := by
  have h : x i ≤ ∑ j, x j := single_le_sum (fun j _ => xn j) (mem_univ i)
  exact le_antisymm ((mul_le_mul_of_nonneg_left h an).trans_eq z) (mul_nonneg an (xn i))

private lemma couple {S T : Finset (ZMod N)}
    (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mrow : ∀ i, ∑ j, m i j ≤ N*b) (mcol : ∀ j, ∑ i, m i j ≤ N*b)
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (lo : 1 < s) (hi : s < 2)
    (lim : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2))) (r : Fin D → ZMod N)
    (pp : Law p) (qq : Law q) (hu : Prepared p S u) (hv : Prepared q T v) :
    ∃ L : ZMod N → ZMod N → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧ HC p q L s ∧
      (∀ i j, i ∈ S ∨ j ∈ T → L i j = p i*q j) ∧
      (Tests b r (testFn u v m) →
        ∀ i ∉ S, ∀ j ∉ T, L i j ≠ 0 → m i j < 1 ∧ ∃ h, r h = i+j) := by
  classical
  by_cases good : Tests b r (testFn u v m)
  swap
  · refine ⟨fun i j => p i*q j, fun i j => mul_nonneg (pp.1 i) (qq.1 j), ?_, ?_,
      independent lo pp qq, fun _ _ _ => rfl, fun h => (good h).elim⟩
    · intro i
      rw [← mul_sum,qq.2,mul_one]
    · intro j
      rw [← sum_mul,pp.2,one_mul]
  obtain ⟨M,mn,mz,mr,mc,mix⟩ := USeq.exactWeights dp bp bs r u v m
    hu.law.1 hv.law.1 hu.law.2 hv.law.2 hu.cap hv.cap mb mrow mcol good
  have nh : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hc := UHyper.of_mixing lo hi nh u v M hu.law.1 hv.law.1 mn hu.law.2 hv.law.2
    mr mc hu.atom hv.atom (show 0 ≤ 800*b by positivity) lim mix
  obtain ⟨a,an,_,da⟩ := hu.mass
  obtain ⟨c,cn,_,dc⟩ := hv.mass
  have au (i) : a*u i ≤ p i := by
    rw [← da]
    split
    · exact pp.1 i
    · exact le_rfl
  have cv (j) : c*v j ≤ q j := by
    rw [← dc]
    split
    · exact qq.1 j
    · exact le_rfl
  let L i j := p i*q j + a*c*(M i j - u i*v j)
  refine ⟨L, ?_, ?_, ?_, splice lo pp qq hu.law hv.law an cn au cv M hc, ?_, ?_⟩
  · intro i j
    have h := mul_le_mul (au i) (cv j) (mul_nonneg cn (hv.law.1 j)) (pp.1 i)
    unfold L
    linarith only [h,mul_nonneg (mul_nonneg an cn) (mn i j)]
  · intro i
    simp only [L, sum_add_distrib, ← mul_sum, sum_sub_distrib, mr, qq.2,
      hv.law.2, mul_one, sub_self, mul_zero, add_zero]
  · intro j
    simp only [L, sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, mc, pp.2,
      hu.law.2, one_mul, sub_self, mul_zero, add_zero]
  · intro i j mark
    unfold L
    rcases mark with h | h
    · have z : a*u i = 0 := by rw [← da,if_pos h]
      have t := marked_zero an (M i) (mn i) (by rw [mr,z]) j
      linear_combination c*t - c*v j*z
    · have z : c*v j = 0 := by rw [← dc,if_pos h]
      have t := marked_zero cn (fun k => M k j) (fun k => mn k j) (by rw [mc,z]) i
      linear_combination a*t - a*u i*z
  · intro _ i hiS j hjT nz
    apply mz i j
    intro z
    have ap : p i = a*u i := by simpa only [if_neg hiS] using da i
    have cq : q j = c*v j := by simpa only [if_neg hjT] using dc j
    apply nz
    unfold L
    rw [ap,cq,z]
    ring

end UMask
end

namespace UMask
open Finset USeq USparse UHyper
open scoped Classical
variable {n N J D : ℕ} [NeZero N] {s b : ℝ}

private structure Kernel (m : ZMod N → ZMod N → ℝ)
    (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (b s : ℝ) (r : Fin D → ZMod N) (p q : ZMod N → ℝ)
    (L : ZMod N → ZMod N → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ L i j
  row : ∀ i, ∑ j, L i j = p i
  col : ∀ j, ∑ i, L i j = q j
  hc : HC p q L s
  indep : ∀ i j, i ∈ B p ∨ j ∈ B q → L i j = p i*q j
  shifts : Tests b r (testFn (u p) (u q) m) →
        ∀ i ∉ B p, ∀ j ∉ B q, L i j ≠ 0 → m i j < 1 ∧ ∃ h, r h = i+j

private lemma kernels (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b)
    (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (ok : ∀ p, Law p → UCell.Prepared p (B p) (u p))
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (lo : 1 < s) (hi : s < 2)
    (lim : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2))) (r : Fin D → ZMod N) :
    ∃ L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ,
      ∀ p q, Law p → Law q → Kernel m B u b s r p q (L p q) := by
  have each (p q : ZMod N → ℝ) : ∃ M, Law p → Law q → Kernel m B u b s r p q M := by
    by_cases h : Law p ∧ Law q
    · obtain ⟨M,a,c,d,e,f,g⟩ := couple m mb mr mc dp bp bs lo hi lim r h.1 h.2 (ok p h.1) (ok q h.2)
      exact ⟨M,fun _ _ => ⟨a,c,d,e,f,g⟩⟩
    exact ⟨0,fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose L legal using each
  exact ⟨L,legal⟩
end UMask

open Finset

theorem ulam_masked_coupling {n N J D : ℕ} [NeZero N] {b s : ℝ}
    (le : n ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b)
    (X Y : Finset (Fin n → ZMod N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) ≤ J+1) (full : Real.log ((N:ℝ)^n/Y.card) ≤ J+1) :
    let P := fun x => if x ∈ X then (1:ℝ)/X.card else 0
    let Q := fun y => if y ∈ Y then (1:ℝ)/Y.card else 0
    let cap := fun (S T : (Fin n → ZMod N) → Finset (Fin n))
        (W : (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ) (U : (Fin n → ZMod N) → ℝ) =>
      ∀ x I, I ⊆ S x → ∀ Z : Finset (Fin n → ZMod N),
        (∀ y ∈ Z, ∀ i ∈ I, i ∉ T y) →
        (∀ y ∈ Z, ∀ z ∈ Z, ∀ i ∈ I, y i = z i) →
        (∑ y ∈ Z, W x y) ≤ U x * (5 / (N:ℝ))^I.card
    ∃ (r : Fin D → ZMod N) (E F : Finset (Fin n → ZMod N))
        (S T : (Fin n → ZMod N) → Finset (Fin n))
        (W : (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ),
      8*E.card ≤ X.card ∧ 8*F.card ≤ Y.card ∧
      (∑ x, P x * ((S x).card:ℝ)) ≤ 18*(J+1:ℝ) ∧
      (∑ y, Q y * ((T y).card:ℝ)) ≤ 18*(J+1:ℝ) ∧
      (∀ x y, 0 ≤ W x y) ∧ (∀ x, ∑ y, W x y = P x) ∧ (∀ y, ∑ x, W x y = Q y) ∧
      UHyper.HC P Q W s ∧ cap S T W P ∧ cap T S (fun y x => W x y) Q ∧
      ∀ x ∈ X, x ∉ E → ∀ y ∈ Y, y ∉ F → W x y ≠ 0 →
        ∀ i ∉ S x ∪ T y, m (x i) (y i) < 1 ∧ ∃ h, r h = x i + y i := by
  classical
  obtain ⟨B,u,ok⟩ := UCell.prepare (N := N)
  obtain ⟨p,hp,pl,pe,ps⟩ := UPath.flagged X xn mass le B u ok
  obtain ⟨q,hq,ql,qe,qs⟩ := UPath.flagged Y yn full le B u ok
  have vp (i x) := ok _ (pl i x)
  have vq (i y) := ok _ (ql i y)
  obtain ⟨r,E,F,ex,fy,good⟩ := UMask.choosePair m mb X Y xn yn
    (fun i x => u (p i x)) (fun i y => u (q i y))
    (fun i x => (vp i x).law) (fun i x => (vp i x).cap)
    (fun i y => (vq i y).law) (fun i y => (vq i y).cap) bp bs cost
  obtain ⟨L,legal⟩ := UMask.kernels m mb mr mc B u ok dp bp bs lo hi gain r
  have h (i x y) := legal _ _ (pl i x) (ql i y)
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have flat (p : ZMod N → ℝ) (hp : USeq.Law p) (a) (ha : a ∉ B p) : p a ≤ 5/N :=
    (le_div_iff₀ np).mpr (by rw [mul_comm]; exact (ok p hp).bound a ha)
  obtain ⟨rows,lr⟩ := UPath.charge p q L B hq (fun i x => (pl i x).1)
    (fun i x y => (h i x y).nn) (fun i x y => (h i x y).row)
    (fun i x y a c ha hc => by
      rw [(h i x y).indep a c (.inl ha)]
      exact mul_le_mul_of_nonneg_left (flat _ (ql i y) c hc) ((pl i x).1 a))
  obtain ⟨cols,rl⟩ := UPath.charge q p (fun v w c a => L w v a c) B hp
    (fun i y => (ql i y).1) (fun i y x c a => (h i x y).nn a c)
    (fun i y x => (h i x y).col)
    (fun i y x c a hc ha => by
      rw [(h i x y).indep a c (.inr hc), mul_comm]
      exact mul_le_mul_of_nonneg_left (flat _ (pl i x) a ha) ((ql i y).1 c))
  have hc := UPath.sequential p q L (zero_lt_one.trans lo) hp hq
    (fun i x => (pl i x).1) (fun i y => (ql i y).1)
    (fun i x y => (h i x y).nn) (fun i x y => (h i x y).hc)
  rw [pe] at rows lr hc
  rw [qe] at cols rl hc
  refine ⟨r,E,F,UPath.flags B p,UPath.flags B q,UPath.joint p q L,ex,fy,ps,qs,
    fun x y => prod_nonneg fun i _ => (h i x y).nn _ _,rows,cols,hc,lr,rl,?_⟩
  intro x hx xe y hy yf nz i hi
  have ne : L (p i x) (q i y) (x i) (y i) ≠ 0 :=
    fun eq => nz (prod_eq_zero (mem_univ i) eq)
  exact (h i x y).shifts (good x hx xe y hy yf i) _
    (fun hm => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm⟩))) _
    (fun hm => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hm⟩))) ne
