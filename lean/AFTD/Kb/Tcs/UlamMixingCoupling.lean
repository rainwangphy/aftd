import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamCouplingExpansion
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamAmbientFibre

/-!
# ulam_mixing_coupling

Topic: combinatorics   Node: 6710d9a57af3

Provenance: helper lemma. IN-3847, OP-4544. Rank grid variant of Sections 3–6 of state/campaigns/ulam_anticode_conjecture/coupling.md. Partial resolution of arXiv:2403.02276 Conjecture 1 in the direction of arXiv:2612.40620 Section 6 Problem 2.

After removing exceptional strings and marking high entropy coordinates as in the masked coupling, the full joint law can be chosen to satisfy the event mixing bound UGrid.Mix with coefficient 800b, including when the alphabet is too large for a useful power estimate.
-/

set_option maxHeartbeats 1200000
namespace UCor
open Finset
open scoped Classical

noncomputable def mean {α : Type} [Fintype α] (p f : α → ℝ) := ∑ i, p i * f i
noncomputable def var {α : Type} [Fintype α] (p f : α → ℝ) :=
  (∑ i, p i * (f i)^2) - (mean p f)^2
noncomputable def cross {α β : Type} [Fintype α] [Fintype β] (L : α → β → ℝ)
    (f : α → ℝ) (g : β → ℝ) := ∑ i, ∑ j, L i j * f i * g j

def Bound {α β : Type} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ)
    (L : α → β → ℝ) (r : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ),
    cross L f g ≤ mean p f * mean q g + r*(var p f + var q g)
end UCor
namespace UCor
open Finset
open scoped Classical

section
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private lemma seq_mean (p : α → ℝ) (p' : α → γ → ℝ) (f : α × γ → ℝ) :
    mean (fun z : α × γ => p z.1 * p' z.1 z.2) f =
      mean p (fun i => mean (p' i) (fun x => f (i,x))) := by
  simp only [mean,Fintype.sum_prod_type,mul_sum,mul_assoc]

-- The between-group variance and the mean of the conditional variances
-- together account for the variance of the whole function.
private lemma seq_var (p : α → ℝ) (p' : α → γ → ℝ) (f : α × γ → ℝ) :
    var (fun z : α × γ => p z.1 * p' z.1 z.2) f =
      var p (fun i => mean (p' i) (fun x => f (i,x))) +
      mean p (fun i => var (p' i) (fun x => f (i,x))) := by
  simp only [var,mean,Fintype.sum_prod_type,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
  ring

private lemma seq_cross (L : α → β → ℝ) (L' : α → β → γ → δ → ℝ)
    (f : α × γ → ℝ) (g : β × δ → ℝ) :
    cross (fun (z : α × γ) (w : β × δ) => L z.1 w.1 * L' z.1 w.1 z.2 w.2) f g =
      ∑ i, ∑ j, L i j * cross (L' i j) (fun x => f (i,x)) (fun y => g (j,y)) := by
  simp only [cross,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

private lemma seq_average {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ}
    (lr : ∀ i, ∑ j, L i j = p i) (lc : ∀ j, ∑ i, L i j = q j)
    (F A : α → ℝ) (G B : β → ℝ) (ρ : ℝ) :
    (∑ i, ∑ j, L i j * (F i * G j + ρ*(A i + B j))) =
      cross L F G + ρ*(mean p A + mean q B) := by
  have left : (∑ i, ∑ j, L i j * A i) = mean p A := by
    simp only [mean,← sum_mul,lr]
  have right : (∑ i, ∑ j, L i j * B j) = mean q B := by
    rw [sum_comm]
    simp only [mean,← sum_mul,lc]
  have expand (i j) : L i j * (F i * G j + ρ*(A i + B j)) =
      L i j * F i * G j + ρ*(L i j * A i + L i j * B j) := by ring
  simp only [expand,sum_add_distrib,← mul_sum,left,right,cross]

private lemma seq_tensor {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ}
    {p' : α → γ → ℝ} {q' : β → δ → ℝ} {L' : α → β → γ → δ → ℝ} {ρ : ℝ}
    (ln : ∀ i j, 0 ≤ L i j)
    (lr : ∀ i, ∑ j, L i j = p i) (lc : ∀ j, ∑ i, L i j = q j)
    (outer : Bound p q L ρ)
    (inner : ∀ i j, Bound (p' i) (q' j) (L' i j) ρ) :
    Bound (fun z : α × γ => p z.1 * p' z.1 z.2)
      (fun w : β × δ => q w.1 * q' w.1 w.2)
      (fun z w => L z.1 w.1 * L' z.1 w.1 z.2 w.2) ρ := by
  intro f g
  let F (i : α) := mean (p' i) (fun x => f (i,x))
  let G (j : β) := mean (q' j) (fun y => g (j,y))
  let A (i : α) := var (p' i) (fun x => f (i,x))
  let B (j : β) := var (q' j) (fun y => g (j,y))
  rw [seq_cross L L' f g,seq_mean p p' f,seq_mean q q' g,seq_var p p' f,seq_var q q' g]
  calc
    _ ≤ ∑ i, ∑ j, L i j * (F i * G j + ρ*(A i + B j)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left
        (inner i j (fun x => f (i,x)) (fun y => g (j,y))) (ln i j)
    _ = cross L F G + ρ*(mean p A + mean q B) := seq_average lr lc F A G B ρ
    _ ≤ (mean p F * mean q G + ρ*(var p F + var q G)) + ρ*(mean p A + mean q B) :=
      add_le_add (outer F G) le_rfl
    _ = _ := by
      change _ = mean p F * mean q G + ρ*((var p F + mean p A) + (var q G + mean q B))
      ring

private lemma seq_moments {p : α → ℝ} {a : γ → ℝ} (e : α ≃ γ)
    (pe : ∀ i, a (e i) = p i) (f : γ → ℝ) :
    mean a f = mean p (fun i => f (e i)) ∧ var a f = var p (fun i => f (e i)) := by
  have eq : mean a f = mean p (fun i => f (e i)) := by
    unfold mean
    rw [← Equiv.sum_comp e]
    simp only [pe]
  refine ⟨eq,?_⟩
  unfold var
  rw [eq,← Equiv.sum_comp e]
  simp only [pe]

private lemma seq_transport {p : α → ℝ} {q : β → ℝ} {L : α → β → ℝ} {ρ : ℝ}
    {a : γ → ℝ} {b : δ → ℝ} {K : γ → δ → ℝ}
    (h : Bound p q L ρ) (e : α ≃ γ) (r : β ≃ δ)
    (pe : ∀ i, a (e i) = p i) (qe : ∀ j, b (r j) = q j)
    (le : ∀ i j, K (e i) (r j) = L i j) : Bound a b K ρ := by
  intro f g
  have eq : cross K f g = cross L (fun i => f (e i)) (fun j => g (r j)) := by
    unfold cross
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp r]
    simp only [le]
  have left := seq_moments e pe f
  have right := seq_moments r qe g
  rw [eq,left.1,left.2,right.1,right.2]
  exact h (fun i => f (e i)) (fun j => g (r j))

end

open UPath (Row Past)
variable {n N : ℕ} [NeZero N]

lemma sequential (p q : Fin n → Row n N → ZMod N → ℝ)
    (L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ) {ρ : ℝ}
    (hp : Past p) (hq : Past q)
    (pn : ∀ i x a, 0 ≤ p i x a) (qn : ∀ i y b, 0 ≤ q i y b)
    (pu : ∀ i x, ∑ a, p i x a = 1) (qu : ∀ i y, ∑ b, q i y b = 1)
    (ln : ∀ i x y a b, 0 ≤ L (p i x) (q i y) a b)
    (lr : ∀ i x y a, ∑ b, L (p i x) (q i y) a b = p i x a)
    (lc : ∀ i x y b, ∑ a, L (p i x) (q i y) a b = q i y b)
    (hc : ∀ i x y, Bound (p i x) (q i y) (L (p i x) (q i y)) ρ) :
    Bound (UPath.wt p) (UPath.wt q) (UPath.joint p q L) ρ := by
  induction n with
  | zero =>
    intro f g
    simp only [cross,var,mean,Fintype.sum_unique,UPath.wt,UPath.joint,Fin.prod_univ_zero,
      one_mul,sub_self,add_zero,mul_zero,le_refl]
  | succ n ih =>
    have step := seq_tensor (p' := fun a => UPath.wt (UPath.drop p a))
      (q' := fun b => UPath.wt (UPath.drop q b))
      (L' := fun a b => UPath.joint (UPath.drop p a) (UPath.drop q b) L)
      (ln 0 0 0) (lr 0 0 0) (lc 0 0 0) (hc 0 0 0)
      (fun a b => ih _ _ (hp.drop a) (hq.drop b)
        (fun _ _ _ => pn _ _ _) (fun _ _ _ => qn _ _ _)
        (fun _ _ => pu _ _) (fun _ _ => qu _ _)
        (fun _ _ _ _ _ => ln _ _ _ _ _) (fun _ _ _ _ => lr _ _ _ _)
        (fun _ _ _ _ => lc _ _ _ _) (fun _ _ _ => hc _ _ _))
    refine seq_transport step (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N))
      (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)) ?_ ?_ ?_
    · intro i
      exact UPath.split hp _ _
    · intro j
      exact UPath.split hq _ _
    · intro i j
      rw [UPath.joint,Fin.prod_univ_succ,hp.zero,hq.zero]
      simp [UPath.joint,UPath.drop,Fin.consEquiv]

end UCor

namespace UCor
open Finset USeq
open scoped Classical
variable {N : ℕ} [NeZero N] {ρ a c : ℝ} {p q u v : ZMod N → ℝ}

private lemma splice_factor (p q f g : ZMod N → ℝ) :
    (∑ i, ∑ j, p i*q j*f i*g j) = mean p f * mean q g := by
  unfold mean
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma splice_zero (pp : Law p) (f : ZMod N → ℝ) :
    (∑ i, p i * (f i - mean p f)) = 0 := by
  unfold mean
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, pp.2, one_mul, sub_self]

private lemma splice_square (pp : Law p) (f : ZMod N → ℝ) (d : ℝ) :
    (∑ i, p i * (f i - d)^2) = var p f + (mean p f - d)^2 := by
  calc
    _ = ∑ i, (p i * (f i)^2 - p i * f i * (2*d) + p i * d^2) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, pp.2]
      unfold var mean
      ring

private lemma splice_var (pp : Law p) (f : ZMod N → ℝ) :
    (∑ i, p i * (f i - mean p f)^2) = var p f := by
  rw [splice_square pp,sub_self]
  ring

private lemma splice_nonneg (pp : Law p) (f : ZMod N → ℝ) : 0 ≤ var p f := by
  rw [← splice_var pp f]
  exact sum_nonneg fun i _ => mul_nonneg (pp.1 i) (sq_nonneg _)

lemma independent (rn : 0 ≤ ρ) (pp : Law p) (qq : Law q) :
    Bound p q (fun i j => p i*q j) ρ := by
  intro f g
  unfold cross
  rw [splice_factor]
  exact le_add_of_nonneg_right (mul_nonneg rn (add_nonneg (splice_nonneg pp f)
    (splice_nonneg qq g)))

private lemma splice_row (M : ZMod N → ZMod N → ℝ) (p f : ZMod N → ℝ) (d : ℝ)
    (mr : ∀ i, ∑ j, M i j = p i) :
    (∑ i, ∑ j, M i j * f i * d) = (∑ i, p i * f i) * d := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ← sum_mul, mr]

private lemma splice_center (M : ZMod N → ZMod N → ℝ) (hv : Law v)
    (mr : ∀ i, ∑ j, M i j = u i) (mc : ∀ j, ∑ i, M i j = v j)
    (f g : ZMod N → ℝ) :
    (∑ i, ∑ j, M i j * (f i - mean u f) * (g j - mean v g)) =
      cross M f g - mean u f * mean v g := by
  have hz : (∑ i, ∑ j, M i j * (g j - mean v g) * mean u f) = 0 := by
    rw [sum_comm]
    refine (splice_row (fun j i => M i j) v (fun j => g j - mean v g) (mean u f) mc).trans ?_
    rw [splice_zero hv g, zero_mul]
  calc
    _ = ∑ i, ∑ j, (M i j * f i * g j - M i j * f i * mean v g -
          M i j * (g j - mean v g) * mean u f) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp only [sum_sub_distrib]
      rw [hz,sub_zero,splice_row M u f (mean v g) mr] <;> rfl

lemma of_mixing (u v : ZMod N → ℝ) (M : ZMod N → ZMod N → ℝ)
    (hu : Law u) (hv : Law v) (mr : ∀ i, ∑ j, M i j = u i)
    (mc : ∀ j, ∑ i, M i j = v j) (rn : 0 ≤ ρ)
    (mix : ∀ (F G : ZMod N → ℝ), (∑ i, u i*F i) = 0 → (∑ j, v j*G j) = 0 →
      (∑ i, ∑ j, M i j * F i * G j)^2 ≤
        ρ^2 * (∑ i, u i * (F i)^2) * (∑ j, v j * (G j)^2)) :
    Bound u v M ρ := by
  intro f g
  have h := mix (fun i => f i - mean u f) (fun j => g j - mean v g)
    (splice_zero hu f) (splice_zero hv g)
  rw [splice_center M hv mr mc f g, splice_var hu f, splice_var hv g] at h
  have x := splice_nonneg hu f
  have y := splice_nonneg hv g
  rw [add_comm, ← sub_le_iff_le_add]
  refine le_of_sq_le_sq (h.trans ?_) (mul_nonneg rn (add_nonneg x y))
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg (var u f), sq_nonneg (var v g), mul_nonneg x y])
    (sq_nonneg ρ)

private lemma splice_mass (pp : Law p) (hu : Law u) (au : ∀ i, a*u i ≤ p i) :
    a ≤ 1 := by
  have h : (∑ i, a*u i) ≤ ∑ i, p i := sum_le_sum fun i _ => au i
  rwa [← mul_sum,hu.2,pp.2,mul_one] at h

-- The variance under u is minimized by its own mean. Centering at the
-- mean under p allows direct comparison with the larger weights p.
private lemma splice_scale (pp : Law p) (hu : Law u)
    (an : 0 ≤ a) (au : ∀ i, a*u i ≤ p i) (f : ZMod N → ℝ) :
    a * var u f ≤ var p f := by
  calc
    _ ≤ a * ∑ i, u i * (f i - mean p f)^2 := by
      rw [splice_square hu]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) an
    _ ≤ ∑ i, p i * (f i - mean p f)^2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (au i) (sq_nonneg _)
    _ = _ := splice_var pp f

lemma splice (rn : 0 ≤ ρ) (pp : Law p) (qq : Law q) (hu : Law u) (hv : Law v)
    (an : 0 ≤ a) (cn : 0 ≤ c) (au : ∀ i, a*u i ≤ p i) (cv : ∀ j, c*v j ≤ q j)
    (M : ZMod N → ZMod N → ℝ) (hc : Bound u v M ρ) :
    Bound p q (fun i j => p i*q j + a*c*(M i j - u i*v j)) ρ := by
  intro f g
  have ac : a*c ≤ a := mul_le_of_le_one_right an (splice_mass qq hv cv)
  have ca : a*c ≤ c := by
    rw [mul_comm]
    exact mul_le_of_le_one_right cn (splice_mass pp hu au)
  have pair : a*c*(var u f + var v g) ≤ var p f + var q g := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right ac (splice_nonneg hu f)).trans
      (splice_scale pp hu an au f)) ((mul_le_mul_of_nonneg_right ca (splice_nonneg hv g)).trans
      (splice_scale qq hv cn cv g))
  calc
    _ = mean p f * mean q g + a*c*(cross M f g - mean u f * mean v g) := by
      have dist (i j) :
          (p i*q j + a*c*(M i j - u i*v j)) * f i * g j =
          p i*q j * f i * g j + a*c*(M i j * f i * g j - u i*v j * f i * g j) := by ring
      unfold cross
      simp only [dist, sum_add_distrib, ← mul_sum, sum_sub_distrib, splice_factor]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (hc f g) (mul_nonneg an cn),
        mul_le_mul_of_nonneg_left pair rn]

end UCor

namespace UCor
open Finset UGrid
open scoped Classical

private lemma event_mean {α : Type} [Fintype α] (p : α → ℝ) (E : α → Prop) :
    mean p (fun i => if E i then 1 else 0) = pr p E := by
  unfold mean pr
  refine sum_congr rfl fun i _ => ?_
  by_cases e : E i <;> simp [e]

private lemma event_var {α : Type} [Fintype α] (p : α → ℝ) (E : α → Prop) :
    var p (fun i => if E i then 1 else 0) ≤ pr p E := by
  unfold var
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  unfold pr
  refine sum_le_sum fun i _ => ?_
  by_cases e : E i <;> simp [e]

lemma events {α β : Type} [Fintype α] [Fintype β] {P : α → ℝ} {Q : β → ℝ}
    {W : α → β → ℝ} {r : ℝ} (rn : 0 ≤ r) (h : Bound P Q W r) :
    Mix P Q W r := by
  intro E D
  refine le_trans ?_ ((h (fun i => if E i then 1 else 0) (fun j => if D j then 1 else 0)).trans ?_)
  · unfold joint cross
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases e : E i <;> by_cases d : D j <;> simp [e,d]
  · rw [event_mean,event_mean]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (event_var P E) (event_var Q D)) rn)
end UCor
set_option maxHeartbeats 1200000

-- The last two tests depend only on the fixed mask. Thus the same shift
-- list works for any pair of rows passing their respective tests.

namespace UGridKernel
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
end UGridKernel

section
namespace UGridKernel
open UCell (Prepared)
open Finset USeq USparse UHyper
variable {N D : ℕ} [NeZero N] {b a c : ℝ} {p q u v : ZMod N → ℝ}

private lemma marked_zero (an : 0 ≤ a) (x : ZMod N → ℝ) (xn : ∀ i, 0 ≤ x i)
    (z : a * (∑ i, x i) = 0) (i : ZMod N) : a * x i = 0 := by
  have h : x i ≤ ∑ j, x j := single_le_sum (fun j _ => xn j) (mem_univ i)
  exact le_antisymm ((mul_le_mul_of_nonneg_left h an).trans_eq z) (mul_nonneg an (xn i))

private lemma couple {S T : Finset (ZMod N)}
    (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mrow : ∀ i, ∑ j, m i j ≤ N*b) (mcol : ∀ j, ∑ i, m i j ≤ N*b)
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (r : Fin D → ZMod N)
    (pp : Law p) (qq : Law q) (hu : Prepared p S u) (hv : Prepared q T v) :
    ∃ L : ZMod N → ZMod N → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧ UCor.Bound p q L (800*b) ∧
      (∀ i j, i ∈ S ∨ j ∈ T → L i j = p i*q j) ∧
      (Tests b r (testFn u v m) →
        ∀ i ∉ S, ∀ j ∉ T, L i j ≠ 0 → m i j < 1 ∧ ∃ h, r h = i+j) := by
  classical
  by_cases good : Tests b r (testFn u v m)
  swap
  · refine ⟨fun i j => p i*q j, fun i j => mul_nonneg (pp.1 i) (qq.1 j), ?_, ?_,
      UCor.independent (by positivity) pp qq, fun _ _ _ => rfl, fun h => (good h).elim⟩
    · intro i
      rw [← mul_sum,qq.2,mul_one]
    · intro j
      rw [← sum_mul,pp.2,one_mul]
  obtain ⟨M,mn,mz,mr,mc,mix⟩ := USeq.exactWeights dp bp bs r u v m
    hu.law.1 hv.law.1 hu.law.2 hv.law.2 hu.cap hv.cap mb mrow mcol good
  have hc := UCor.of_mixing u v M hu.law hv.law mr mc (show 0 ≤ 800*b by positivity) mix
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
  refine ⟨L, ?_, ?_, ?_, UCor.splice (by positivity) pp qq hu.law hv.law an cn au cv M hc, ?_, ?_⟩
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

end UGridKernel
end

namespace UGridKernel
open Finset USeq USparse UHyper
open scoped Classical
variable {n N J D : ℕ} [NeZero N] {b : ℝ}

private structure Kernel (m : ZMod N → ZMod N → ℝ)
    (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (b : ℝ) (r : Fin D → ZMod N) (p q : ZMod N → ℝ)
    (L : ZMod N → ZMod N → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ L i j
  row : ∀ i, ∑ j, L i j = p i
  col : ∀ j, ∑ i, L i j = q j
  hc : UCor.Bound p q L (800*b)
  indep : ∀ i j, i ∈ B p ∨ j ∈ B q → L i j = p i*q j
  shifts : Tests b r (testFn (u p) (u q) m) →
        ∀ i ∉ B p, ∀ j ∉ B q, L i j ≠ 0 → m i j < 1 ∧ ∃ h, r h = i+j

private lemma kernels (m : ZMod N → ZMod N → ℝ) (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b)
    (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (ok : ∀ p, Law p → UCell.Prepared p (B p) (u p))
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (r : Fin D → ZMod N) :
    ∃ L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ,
      ∀ p q, Law p → Law q → Kernel m B u b r p q (L p q) := by
  have each (p q : ZMod N → ℝ) : ∃ M, Law p → Law q → Kernel m B u b r p q M := by
    by_cases h : Law p ∧ Law q
    · obtain ⟨M,a,c,d,e,f,g⟩ := couple m mb mr mc dp bp bs r h.1 h.2 (ok p h.1) (ok q h.2)
      exact ⟨M,fun _ _ => ⟨a,c,d,e,f,g⟩⟩
    exact ⟨0,fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose L legal using each
  exact ⟨L,legal⟩
end UGridKernel

open Finset

theorem ulam_mixing_coupling {n N J D : ℕ} [NeZero N] {b : ℝ}
    (le : n ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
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
      UGrid.Mix P Q W (800*b) ∧ cap S T W P ∧ cap T S (fun y x => W x y) Q ∧
      ∀ x ∈ X, x ∉ E → ∀ y ∈ Y, y ∉ F → W x y ≠ 0 →
        ∀ i ∉ S x ∪ T y, m (x i) (y i) < 1 ∧ ∃ h, r h = x i + y i := by
  classical
  obtain ⟨B,u,ok⟩ := UCell.prepare (N := N)
  obtain ⟨p,hp,pl,pe,ps⟩ := UPath.flagged X xn mass le B u ok
  obtain ⟨q,hq,ql,qe,qs⟩ := UPath.flagged Y yn full le B u ok
  have vp (i x) := ok _ (pl i x)
  have vq (i y) := ok _ (ql i y)
  obtain ⟨r,E,F,ex,fy,good⟩ := UGridKernel.choosePair m mb X Y xn yn
    (fun i x => u (p i x)) (fun i y => u (q i y))
    (fun i x => (vp i x).law) (fun i x => (vp i x).cap)
    (fun i y => (vq i y).law) (fun i y => (vq i y).cap) bp bs cost
  obtain ⟨L,legal⟩ := UGridKernel.kernels m mb mr mc B u ok dp bp bs r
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
  have hc := UCor.sequential p q L hp hq
    (fun i x => (pl i x).1) (fun i y => (ql i y).1)
    (fun i x => (pl i x).2) (fun i y => (ql i y).2)
    (fun i x y => (h i x y).nn) (fun i x y => (h i x y).row)
    (fun i x y => (h i x y).col) (fun i x y => (h i x y).hc)
  rw [pe] at rows lr hc
  rw [qe] at cols rl hc
  refine ⟨r,E,F,UPath.flags B p,UPath.flags B q,UPath.joint p q L,ex,fy,ps,qs,
    fun x y => prod_nonneg fun i _ => (h i x y).nn _ _,rows,cols,UCor.events (by positivity) hc,lr,rl,?_⟩
  intro x hx xe y hy yf nz i hi
  have ne : L (p i x) (q i y) (x i) (y i) ≠ 0 :=
    fun eq => nz (prod_eq_zero (mem_univ i) eq)
  exact (h i x y).shifts (good x hx xe y hy yf i) _
    (fun hm => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm⟩))) _
    (fun hm => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hm⟩))) ne
