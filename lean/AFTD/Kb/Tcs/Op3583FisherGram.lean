import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op3583AllDegreeSphere
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.Op3583AngularActionExists
import AFTD.Kb.Tcs.Op3583LinearDerivative
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op3583_fisher_gram

Topic: combinatorics   Node: 3876c3d89fac

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

In the angular eigenbasis determined by expansion of the shifted powers, there is a nonnegative zonal polynomial with constant term one and the Fisher number at one whose nonconstant components separately have finite Gram representations on any finite family of unit vectors. Use the square of the reproducing polynomial at order p/2 rounded down, retaining only modes of that parity for odd p and inserting 1+z then. Project the Gram representation in each variable separately by op3583_all_degree_sphere.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4500
open Finset
namespace ZonalGram
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def has (d : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ A : Fin n → E d → ℝ, ∀ u v : E d, ‖u‖ = 1 → ‖v‖ = 1 →
    F (inner ℝ u v) = ∑ i, A i u * A i v

variable {d : ℕ} {F G : ℝ → ℝ}

lemma gram {ι : Type} [Fintype ι] (A : ι → E d → ℝ)
    (h : ∀ u v : E d, ‖u‖ = 1 → ‖v‖ = 1 → F (inner ℝ u v) = ∑ i, A i u * A i v) :
    has d F := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,fun i => A (e i),fun u v hu hv => ?_⟩
  rw [h _ _ hu hv]
  exact (Equiv.sum_comp e (fun i => A i u * A i v)).symm

lemma has.add (a : has d F) (b : has d G) : has d (fun z => F z+G z) := by
  obtain ⟨n,A,h⟩ := a
  obtain ⟨m,B,g⟩ := b
  apply gram (ι := Fin n ⊕ Fin m) (Sum.elim A B)
  intro u v hu hv
  simp [Fintype.sum_sum_type,h u v hu hv,g u v hu hv]

lemma has.mul (a : has d F) (b : has d G) : has d (fun z => F z*G z) := by
  obtain ⟨n,A,h⟩ := a
  obtain ⟨m,B,g⟩ := b
  apply gram (ι := Fin n × Fin m) (fun i u => A i.1 u*B i.2 u)
  intro u v hu hv
  rw [h _ _ hu hv,g _ _ hu hv,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma has.scale (a : has d F) {c : ℝ} (p : 0 ≤ c) : has d (fun z => c*F z) := by
  obtain ⟨n,A,h⟩ := a
  apply gram (ι := Fin n) (fun i u => Real.sqrt c*A i u)
  intro u v hu hv
  rw [h _ _ hu hv,mul_sum]
  apply sum_congr rfl
  intro i hi
  linear_combination -(A i u*A i v)*Real.sq_sqrt p

lemma one (d : ℕ) : has d (fun _ => 1) := by
  exact ⟨1,fun _ _=>1,by simp⟩

lemma dot (d : ℕ) : has d (fun z=>z) := by
  refine ⟨d,fun i u => u i,?_⟩
  intro u v _ _
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [Real.inner_apply,mul_comm]

lemma has.pow (a : has d F) (n : ℕ) : has d (fun z=>F z^n) := by
  induction n with
  | zero => simpa using one d
  | succ k ih => simpa only [pow_succ] using ih.mul a

lemma sum (s : Finset ℕ) (B : ℕ → ℝ → ℝ) (h : ∀ i ∈ s, has d (B i)) :
    has d (fun z => ∑ i ∈ s, B i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,fun _ _=>0,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def X (v : E d) (M : ℝ → ℝ) := fun a : E d => M (inner ℝ a v)
def Local (u : E d) (A : (E d → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ f g : E d → ℝ, (∀ x : E d, ‖x‖ = 1 → f x = g x) → A f = A g

lemma projection (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ) (n : ℕ) (k : ℕ) (hk : k ≤ n)
    (he : ∀ j ≤ n, ∀ z A, op3583_angular_action d z A → A (M j) = w j * M j z)
    (hn : ∀ j ≤ n, j ≠ k → w j ≠ w k) :
    ∃ P : E d → ((E d → ℝ) →ₗ[ℝ] ℝ), ∀ u, ‖u‖ = 1 → Local u (P u) ∧
      ∀ v, ‖v‖ = 1 → ∀ j ≤ n, P u (X v (M j)) =
        if k=j then M j (inner ℝ u v) else 0 := by
  classical
  have get (x : E d) : ∃ A : (E d → ℝ) →ₗ[ℝ] ℝ, ‖x‖ = 1 → Local x A ∧
      ∀ v, ‖v‖ = 1 → ∀ j ≤ n, A (X v (M j)) = w j * M j (inner ℝ x v) := by
    by_cases hx : ‖x‖=1
    · obtain ⟨A,hA,hB⟩ := op3583_all_degree_sphere x hx
      refine ⟨A,fun _ => ⟨?_,?_⟩⟩
      · intro f g fg
        have h := hA (f-g) 0 (fun a ha => by simp [fg a ha])
        rwa [map_sub,sub_eq_zero] at h
      intro v hv j hj
      obtain ⟨B,hB,h⟩ := hB v hv
      exact (h (M j)).trans (he j hj _ _ hB)
    exact ⟨0,fun h => (hx h).elim⟩
  choose A hA using get
  let T : (E d → ℝ) →ₗ[ℝ] (E d → ℝ) := LinearMap.pi A
  have aux (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ n ∧ j ≠ k) (u : E d) (hu : ‖u‖ = 1) :
      ∃ L : (E d → ℝ) →ₗ[ℝ] ℝ, Local u L ∧ ∀ v, ‖v‖ = 1 →
        L (X v (M k)) = M k (inner ℝ u v) ∧ ∀ j ∈ s, L (X v (M j)) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      let L : (E d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj u
      refine ⟨L,(fun f g e => e u hu),fun v hv => ⟨rfl,?_⟩⟩
      simp
    | @insert i s hi ih =>
      obtain ⟨L,hL,h⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      obtain ⟨ni,ki⟩ := hs i (mem_insert_self _ _)
      let S := T - w i • LinearMap.id
      let R := (w k-w i)⁻¹ • (L.comp S)
      have eq (v : E d) (hv : ‖v‖=1) (j : ℕ) (hj : j ≤ n) :
          R (X v (M j)) = (w k-w i)⁻¹*((w j-w i)*L (X v (M j))) := by
        have a : L (S (X v (M j))) = L ((w j-w i) • X v (M j)) := by
          apply hL
          intro x hx
          change A x (X v (M j))-w i*M j (inner ℝ x v) = (w j-w i)*M j (inner ℝ x v)
          rw [(hA x hx).2 v hv j hj,sub_mul]
        change (w k-w i)⁻¹ * L (S (X v (M j))) = _
        rw [a,map_smul,smul_eq_mul]
      refine ⟨R,?_,?_⟩
      · intro f g fg
        change (w k-w i)⁻¹ * L (S f) = (w k-w i)⁻¹ * L (S g)
        congr 1
        apply hL
        intro x hx
        change A x f - w i * f x = A x g - w i * g x
        rw [(hA x hx).1 f g fg,fg x hx]
      intro v hv
      refine ⟨?_,?_⟩
      · rw [eq v hv k hk,inv_mul_cancel_left₀ (sub_ne_zero.mpr (hn i ni ki).symm),(h v hv).1]
      intro j hj
      rw [eq v hv j (hs j hj).1]
      rcases mem_insert.mp hj with rfl|js
      · simp
      rw [(h v hv).2 j js,mul_zero,mul_zero]
  have pick (u : E d) : ∃ L : (E d → ℝ) →ₗ[ℝ] ℝ, ‖u‖ = 1 → Local u L ∧
      ∀ v, ‖v‖=1 → ∀ j ≤ n, L (X v (M j)) =
        if k=j then M j (inner ℝ u v) else 0 := by
    by_cases hu : ‖u‖ = 1
    · obtain ⟨L,hL,h⟩ := aux ((range (n+1)).erase k)
        (fun j hj => ⟨by simpa using mem_of_mem_erase hj,(mem_erase.mp hj).1⟩) u hu
      refine ⟨L,fun _ => ⟨hL,?_⟩⟩
      intro v hv j hj
      split_ifs with e
      · subst j; exact (h v hv).1
      exact (h v hv).2 j (mem_erase.mpr ⟨Ne.symm e,by simpa using hj⟩)
    exact ⟨0,fun h => (hu h).elim⟩
  choose P hP using pick
  exact ⟨P,hP⟩

end
end ZonalGram
open Polynomial Finset in
theorem DistanceAux.GramProjection (d n k : ℕ) (hk : k ≤ n)
    (M : ℕ → ℝ → ℝ) (w : ℕ → ℝ)
    (he : ∀ j ≤ n, ∀ z A, op3583_angular_action d z A → A (M j) = w j * M j z)
    (hn : ∀ j ≤ n, j ≠ k → w j ≠ w k)
    (h : ZonalGram.has d (fun z => ∑ j ∈ range (n+1), M j z)) :
    ZonalGram.has d (M k) := by
  classical
  obtain ⟨P,hP⟩ := ZonalGram.projection M w n k hk he hn
  obtain ⟨l,F,hF⟩ := h
  let G := fun i u => P u (F i)
  have a (u v : ZonalGram.E d) (hu : ‖u‖=1) (hv : ‖v‖=1) :
      M k (inner ℝ u v) = ∑ i, G i u*F i v := by
    have E : P u (∑ j ∈ range (n+1), ZonalGram.X v (M j)) =
        P u (∑ i, F i v • F i) := by
      apply (hP u hu).1
      intro x hx
      simp only [Finset.sum_apply,ZonalGram.X,Pi.smul_apply,smul_eq_mul,hF _ _ hx hv]
      apply sum_congr rfl
      intro i _
      ring
    rw [map_sum,map_sum,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk))]
      at E
    · rw [(hP u hu).2 v hv k hk,if_pos rfl] at E
      rw [E]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    intro j hj hjk
    rw [(hP u hu).2 _ hv j (by simpa using hj),if_neg (Ne.symm hjk)]
  refine ⟨l,G,?_⟩
  intro u v hu hv
  have E : P v (ZonalGram.X u (M k)) = P v (∑ i, G i u • F i) := by
    apply (hP v hv).1
    intro x hx
    simp only [ZonalGram.X,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [real_inner_comm u x]
    exact a u x hu hx
  rw [(hP v hv).2 u hu k hk,if_pos rfl,real_inner_comm u v,map_sum] at E
  rw [E]
  simp only [map_smul,smul_eq_mul,G]

open Finset Polynomial
namespace ZonalGram
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4100

lemma assemble {d : ℝ} {p : ℕ} {H : ℕ → ℝ → ℝ}
    (he : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (c : ℕ → ℝ) :
    ∃ b : ℕ → ℝ, b p = c p ∧ ∀ z : ℝ, (∑ j ∈ range (p+1), c j * (1-z)^j) =
      ∑ j ∈ range (p+1), b j * H j z := by
  let a := fun m l : ℕ => if l ≤ m then c m * op3583_expansion_coefficient d m (m-l) 1 else 0
  let b := fun l => ∑ m ∈ range (p+1), a m l
  refine ⟨b,?_,?_⟩
  · unfold b
    rw [sum_eq_single_of_mem p (by simp)]
    · simp [a,op3583_expansion_coefficient,op3583_radial_rec]
    intro m hm hmp
    have h' : m ≤ p := by simpa using hm
    simp [a,not_le.mpr (lt_of_le_of_ne h' hmp)]
  intro z
  simp only [b,sum_mul]
  rw [sum_comm (f := fun l m => a m l * H l z)]
  apply sum_congr rfl
  intro m hm
  have hm' : m ≤ p := by simpa using hm
  rw [he _ hm' z,mul_sum]
  trans ∑ j ∈ range (m+1), a m j * H j z
  · rw [← sum_range_reflect (fun l => a m l * H l z) (m+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by simpa using hj
    simp only [Nat.add_sub_cancel,a,if_pos (Nat.sub_le m j),Nat.sub_sub_self hj',mul_assoc]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have h : ¬j ≤ m := by simpa using hj
  simp [a,h]

lemma project {d n : ℕ} (hd : 2 ≤ d) {H : ℕ → ℝ → ℝ}
    (ha : ∀ m ≤ n, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (b : ℕ → ℝ) {F : ℝ → ℝ} (hf : has d F)
    (h : ∀ z : ℝ, F z = ∑ j ∈ range (n+1), b j*H j z)
    (k : ℕ) (hk : k ≤ n) :
    has d (fun z => b k * H k z) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  apply DistanceAux.GramProjection d n k hk (fun j z => b j*H j z)
    (fun j => (j:ℝ)*(j+(d:ℝ)-2))
  · intro j hj z A hA
    change A (b j • H j) = _
    rw [map_smul,smul_eq_mul,ha _ hj _ _ hA]
    ring
  · intro j hj hjk
    have hn : (j:ℝ) ≠ k := by exact_mod_cast hjk
    intro e
    have ne : (j:ℝ)+k+d-2 ≠ 0 := by
      rcases lt_or_gt_of_ne hn with l|l <;> linarith
    apply mul_ne_zero (sub_ne_zero.mpr hn) ne
    linarith only [e]
  rw [←_root_.funext h]
  exact hf

end
end ZonalGram
open Polynomial Finset in
theorem DistanceAux.GramTop (d n : ℕ) (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ)
    (ha : ∀ m ≤ n, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (he : ∀ m ≤ n, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u) :
    ZonalGram.has d (fun z => (-1)^n * H n z) := by
  let c := fun i => (-1:ℝ)^i * n.choose i
  obtain ⟨b,hb,e⟩ := ZonalGram.assemble he c
  have eq (z : ℝ) : z^n = ∑ j ∈ range (n+1), b j * H j z := by
    rw [←e]
    conv_lhs => rw [show z = -1*(1-z)+1 by ring,add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow,mul_one,mul_pow]
    unfold c
    ring
  have a := ZonalGram.project hd ha b ((ZonalGram.dot d).pow n) eq n le_rfl
  simpa only [hb,c,Nat.choose_self,Nat.cast_one,mul_one] using a

open Finset Polynomial
namespace ZonalGram
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4100

lemma edges {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ} (g : has d F) : |F (-1)| ≤ F 1 := by
  obtain ⟨n,A,h⟩ := g
  let u := EuclideanSpace.single (⟨0,by omega⟩ : Fin d) (1:ℝ)
  have hu : ‖u‖=1 := by simp [u]
  have hv : ‖-u‖=1 := by simpa using hu
  have a := h u u hu hu
  have b := h (-u) (-u) hv hv
  have c := h u (-u) hu hv
  rw [real_inner_self_eq_norm_sq,hu,one_pow] at a
  rw [real_inner_self_eq_norm_sq,hv,one_pow] at b
  rw [inner_neg_right,real_inner_self_eq_norm_sq,hu,one_pow] at c
  have l : (∑ i, (A i u * A i u + A i (-u)*A i (-u))) ≥
      ∑ i, 2 * (A i u*A i (-u)) :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (A i u-A i (-u))]
  have r : (∑ i, (A i u * A i u + A i (-u)*A i (-u))) ≥
      ∑ i, (-2) * (A i u*A i (-u)) :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (A i u+A i (-u))]
  rw [sum_add_distrib,←a,←b,←mul_sum,←c] at l r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sign {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ} (e : has d F ∨ has d (fun z => -F z))
    (h : |F (-1)| ≤ -F 1 → ∀ z, F z=0) : has d F := by
  rcases e with e|e
  · exact e
  have q := edges hd e
  rw [abs_neg] at q
  refine ⟨0,fun _ _ => 0,fun u v _ _ => ?_⟩
  simp [h q]

lemma both {d n : ℕ} (hd : 2 ≤ d) {H : ℕ → ℝ → ℝ}
    (ha : ∀ m ≤ n, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (he : ∀ m ≤ n, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (b : ℝ) : has d (fun z => b*H n z) ∨ has d (fun z => -(b*H n z)) := by
  have t := DistanceAux.GramTop d n hd H ha he
  have rw' : ∀ z, b*((-1:ℝ)^n)*((-1:ℝ)^n*H n z)=b*H n z := by
    intro z
    rw [←mul_assoc, mul_assoc b,←mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  rcases le_total 0 (b*(-1:ℝ)^n) with h|h
  · left; simpa only [rw'] using t.scale h
  right
  simpa only [neg_mul,rw'] using t.scale (neg_nonneg.mpr h)

lemma mean_part {a : ℝ} (ha : 0<a) {W : JF.Func} (h : JF.good W a a)
    (m : ℕ) (P : ℕ → ℝ[X]) (eig : ∀ j ≤ m, JF.L a a (P j)= -C ((j:ℝ)*(j+a+a-1))*P j)
    (b : ℕ → ℝ) (J : ℝ[X]) (eq : J = ∑ j ∈ range (m+1), C (b j)*P j)
    (i : ℕ) (hi : i ≤ m) :
    W (J * P i) = b i * W ((P i)^2) := by
  rw [eq,sum_mul,map_sum,sum_eq_single_of_mem i (by simpa using hi)]
  · rw [mul_assoc,JF.cmul,sq]
  intro j hj hji
  have g := h.adj (P j) (P i)
  rw [eig _ (by simpa using hj),eig _ hi,mul_assoc,
    mul_left_comm (P j),neg_mul,neg_mul,map_neg,map_neg,JF.cmul,JF.cmul] at g
  have ne : (j:ℝ) ≠ i := by exact_mod_cast hji
  have pos : 0 < (j:ℝ)+i+a+a-1 := by
    have : (1:ℝ) ≤ (j:ℝ)+i := by exact_mod_cast (show 1 ≤ j+i by omega)
    linarith
  have nz := mul_ne_zero (sub_ne_zero.mpr ne) pos.ne'
  have z : W (P j*P i)=0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination -g
  rw [mul_assoc,JF.cmul,z,mul_zero]

end
end ZonalGram
open Polynomial Finset in
theorem DistanceAux.GramFromMean (d m : ℕ) (hd : 2 ≤ d) (a : ℝ) (ha : 0<a) (W : JF.Func)
    (hW : JF.good W a a) (pw : 0<W 1)
    (H : ℕ → ℝ → ℝ)
    (ha' : ∀ n ≤ m, ∀ z A, op3583_angular_action d z A →
      A (H n) = (n:ℝ)*(n+(d:ℝ)-2)*H n z)
    (he : ∀ n ≤ m, ∀ u : ℝ, (1-u)^n =
      ∑ j ∈ range (n+1), op3583_expansion_coefficient d n j 1 * H (n-j) u)
    (P : ℕ → ℝ[X]) (hP : ∀ k ≤ m, ∀ z, H k z = (P k).eval ((1+z)/2))
    (hp : ∀ k ≤ m, (P k).natDegree ≤ k)
    (eig : ∀ j ≤ m, JF.L a a (P j) = -C ((j:ℝ)*(j+a+a-1))*P j)
    (b : ℕ → ℝ) (J : ℝ[X]) (eq : J = ∑ j ∈ range (m+1), C (b j)*P j)
    (hr : ∀ U : ℝ[X], U.natDegree ≤ m → |U.eval 0| ≤ -U.eval 1 → W (J*U) ≤ 0) :
    ZonalGram.has d (fun z => J.eval ((1+z)/2)) := by
  have e : (fun z : ℝ => J.eval ((1+z)/2)) =
      (fun z => ∑ j ∈ range (m+1), b j*H j z) := by
    ext z
    rw [eq,eval_finsetSum]
    apply sum_congr rfl
    intro j hj
    rw [eval_mul,eval_C,hP _ (by simpa using hj)]
  rw [e]
  apply ZonalGram.sum _ (fun j z => b j*H j z)
  intro j hj
  have h : j ≤ m := by simpa using hj
  have aa := ZonalGram.both hd (H:=H) (n:=j) (fun l hl => ha' l (hl.trans h))
    (fun l hl => he l (hl.trans h)) (b j)
  apply ZonalGram.sign hd aa
  intro bound z
  by_cases bz : b j=0
  · simp [bz]
  by_cases pz : P j=0
  · simp [hP j h,pz]
  have pos := JF.eigen_sq j a a ha ha W hW pw (P j) (hp _ h) pz (eig _ h)
  have ep : 0 < b j*(b j*W ((P j)^2)) := by
    rw [←mul_assoc,←sq]
    exact mul_pos (sq_pos_of_ne_zero bz) pos
  have hq : |(C (b j)*P j).eval 0| ≤ -(C (b j)*P j).eval 1 := by
    rw [hP j h,hP j h] at bound
    norm_num at bound
    simpa using bound
  have el := hr _ ((natDegree_C_mul_le _ _).trans ((hp j h).trans h)) hq
  rw [mul_left_comm,JF.cmul,ZonalGram.mean_part ha hW m P eig b J eq j h] at el
  exact (ep.not_ge el).elim

open Finset Polynomial
namespace SeedTest
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4200

lemma div (m : ℕ) (pm : 1 ≤ m) (U : ℝ[X]) (hu : U.natDegree ≤ m) (x : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree < m ∧ U = C (U.eval x)+(X-C x)*Q := by
  have d : X-C x ∣ U-C (U.eval x) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨Q,e⟩ := d
  refine ⟨Q,?_,by rw [←e];ring⟩
  by_cases z : Q=0
  · simpa [z] using (show 0 < m by omega)
  have h := natDegree_sub_le U (C (U.eval x))
  rw [e,natDegree_mul (X_sub_C_ne_zero x) z,natDegree_X_sub_C,natDegree_C] at h
  omega

lemma repro (m : ℕ) (hm : 1 ≤ m) (W : JF.Func) (J B : ℝ[X]) (y : ℝ)
    (orth : ∀ V : ℝ[X], V.natDegree < m → W (B*J*(X-C y)*V)=0)
    (U : ℝ[X]) (hu : U.natDegree ≤ m) :
    W (B*J*U) = U.eval y * W (B*J) := by
  obtain ⟨V,hv,e⟩ := div m hm U hu y
  calc W (B*J*U)
    _ = W (C (U.eval y)*(B*J)+B*J*(X-C y)*V) := by
      congr 1
      linear_combination B*J*e
    _ = _ := by rw [map_add,orth _ hv,add_zero,JF.cmul]

lemma right (m : ℕ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (W : JF.Func) (h : JF.good W a b) :
    let J := shifted_jacobi_polynomial m b (a-1)
    ∀ Q : ℝ[X], Q.natDegree < m → W ((1-X)*J*Q)=0 := by
  intro J Q hq
  have eig : JF.L a (b+1) J= -C ((m:ℝ)*(m+a+(b+1)-1))*J := by
    have j := JacobiFirstIterate.jacobi_ode m b (a-1)
    rw [show a-1+1=a by ring] at j
    exact (eq_neg_of_add_eq_zero_left j).trans (neg_mul _ _).symm
  rw [mul_assoc]
  exact JF.orth h.y ha (by positivity) m J eig Q
    (fun j hj => coeff_eq_zero_of_natDegree_lt (hq.trans_le hj))

lemma upper (m : ℕ) (a c : ℝ) (ha : 0<a) : 0 < (shifted_jacobi_polynomial m a c).eval 1 := by
  unfold shifted_jacobi_polynomial
  rw [eval_finsetSum,sum_eq_single 0]
  · simpa using JF.pos_choose m a ha
  · intro i _ ne
    simp [zero_pow ne]
  simp

lemma odd (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0<a) (W : JF.Func) (h : JF.good W a a)
    (J : ℝ[X]) (hJ : J = shifted_jacobi_polynomial m a a)
    (pos : 0<W (X*J^2)) (U : ℝ[X]) (hu : U.natDegree ≤ m)
    (hU : |U.eval 0| ≤ -U.eval 1) : W (J*U) ≤ 0 := by
  have hp : 0<J.eval 1 := hJ.symm ▸ upper m a a ha
  have eq : |J.eval 0| = J.eval 1 := by
    rw [hJ]
    unfold shifted_jacobi_polynomial
    rw [eval_finsetSum,eval_finsetSum,sum_eq_single m,sum_eq_single 0]
    · simp [abs_mul,abs_pow,abs_of_pos (JF.pos_choose m a ha)]
    · intro i _ ne; simp [zero_pow ne]
    · simp
    · intro i hi ne
      have r : m-i ≠ 0 := by simp at hi; omega
      simp [zero_pow r]
    simp
  have dg : J.natDegree ≤ m := hJ.symm ▸ JF.upper m a a
  have orth (Q : ℝ[X]) (hq : Q.natDegree < m) : W (JF.σ*J*Q)=0 := by
    have e := right m (a+1) a (by positivity) ha _ h.x Q hq
    rw [show a+1-1=a by ring,←hJ,JF.tilt_app] at e
    rw [show JF.σ*J*Q=X*((1-X)*J*Q) by unfold JF.σ;ring]
    exact e
  have rr (V : ℝ[X]) (hv : V.natDegree ≤ m) :
      W (X*J*V)=V.eval 1*W (X*J) := by
    refine repro m hm W J X 1 ?_ V hv
    intro Q hq
    rw [show X*J*(X-C 1)*Q= -(JF.σ*J*Q) by simp only [JF.σ,map_zero,map_one,sub_zero] <;> ring,map_neg,orth _ hq,neg_zero]
  have ll (V : ℝ[X]) (hv : V.natDegree ≤ m) :
      W ((1-X)*J*V)=V.eval 0*W ((1-X)*J) := by
    refine repro m hm W J (1-X) 0 ?_ V hv
    intro Q hq
    rw [show (1-X)*J*(X-C 0)*Q=JF.σ*J*Q by simp only [JF.σ,map_zero,map_one,sub_zero] <;> ring,orth _ hq]
  have bal : W (X*J^2) = W ((1-X)*J^2) := by
    have small : (derivative J).natDegree < m := by
      have dl := natDegree_derivative_le J
      omega
    have g := h (J^2)
    rw [show JF.σ*derivative (J^2)+JF.τ a a*J^2 =
        C 2*(JF.σ*J*derivative J) + C a*((1-X)*J^2)-C a*(X*J^2) by
          simp [JF.τ,derivative_pow];ring,
        map_sub,map_add,JF.cmul,JF.cmul,JF.cmul,orth _ small,mul_zero,zero_add,sub_eq_zero] at g
    exact (mul_left_cancel₀ ha.ne' g).symm
  have eqr := rr J dg
  have eql := ll J dg
  rw [mul_assoc,←sq] at eqr eql
  have pj : 0 < W (X*J) := pos_of_mul_pos_right (eqr ▸ pos) hp.le
  have eb : |W ((1-X)*J)| = W (X*J) := by
    apply mul_left_cancel₀ hp.ne'
    rw [←eqr,←eq,←abs_mul,←eql,←bal,abs_of_pos pos]
  rw [show J*U = X*J*U + (1-X)*J*U by ring,map_add,rr _ hu,ll _ hu]
  have z := le_abs_self (U.eval 0 * W ((1-X)*J))
  rw [abs_mul,eb] at z
  linarith only [z,mul_le_mul_of_nonneg_right hU pj.le]

end
end SeedTest
open Polynomial Finset in
theorem DistanceAux.JacobiEndpointPairing (a : ℝ) (ha : 0<a) (p : ℕ) (hp : 2 ≤ p)
    (W : JF.Func) (h : JF.good W a a) (pw : 0<W 1)
    (U : ℝ[X]) (hu : U.natDegree ≤ p/2) (hU : |U.eval 0| ≤ -U.eval 1) :
    W (shifted_jacobi_polynomial (p/2) a (a-1+((p%2:ℕ):ℝ))*U) ≤ 0 := by
  have h0 := (JF.initial a a ha ha h pw p hp).2.1
  rw [jacobi_fisher_iterate] at h0
  have hm : 1 ≤ p/2 := by omega
  rcases (show p%2=0 ∨ p%2=1 by omega) with e|e
  · simp only [e,Nat.cast_zero,add_zero,pow_zero,one_mul] at h0 ⊢
    let J := shifted_jacobi_polynomial (p/2) a (a-1)
    have hp' : 0 < J.eval 1 := SeedTest.upper _ _ _ ha
    have hh (V : ℝ[X]) (hv : V.natDegree ≤ p/2) : W (J*V)=V.eval 1*W J := by
      have l (Q : ℝ[X]) (hq : Q.natDegree < p/2) : W (1*J*(X-C 1)*Q)=0 := by
        rw [show 1*J*(X-C 1)*Q= -((1-X)*J*Q) by simp;ring,
          map_neg,SeedTest.right _ _ _ ha ha _ h Q hq,neg_zero]
      simpa using SeedTest.repro _ hm _ J 1 1 l V hv
    have x := hh J (JF.upper _ _ _)
    rw [←sq] at x
    change 0<W (J^2) at h0
    rw [x] at h0
    have pj := pos_of_mul_pos_right h0 hp'.le
    rw [hh _ hu]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg (U.eval 0)]) pj.le
  simp only [e,Nat.cast_one,pow_one,sub_add_cancel] at h0 ⊢
  exact SeedTest.odd _ hm a ha _ h _ rfl h0 U hu hU

open Finset Polynomial
namespace AngularBasis
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000

lemma finite (p : ℕ) (d : ℝ) (H : ℕ → ℝ → ℝ)
    (he : ∀ n ≤ p, ∀ z : ℝ, (1-z)^n =
      ∑ j ∈ range (n+1), op3583_expansion_coefficient d n j 1 * H (n-j) z)
    (k : ℕ) (hk : k ≤ p) : ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ z, H k z=P.eval ((1+z)/2) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ex (j : ℕ) : ∃ P : ℝ[X], j < k → P.natDegree ≤ k ∧ ∀ z, H (k-(j+1)) z=P.eval ((1+z)/2) := by
      by_cases h : j<k
      · obtain ⟨P,deg,hP⟩ := ih (k-(j+1)) (by omega) (by omega)
        exact ⟨P,fun _ => ⟨by omega,hP⟩⟩
      exact ⟨0,fun hj => (h hj).elim⟩
    choose P hP using ex
    let A := ∑ j ∈ range k, C (op3583_expansion_coefficient d k (j+1) 1)*P j
    let T : ℝ[X] := C 2*(1-X)
    refine ⟨T^k-A,?_,?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · rw [natDegree_pow]
        exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans
          (natDegree_sub_le _ _))).trans (by simp)
      apply natDegree_sum_le_of_forall_le _ _
      exact fun j hj => (natDegree_C_mul_le _ _).trans (hP j (mem_range.mp hj)).1
    intro z
    have h := he k hk z
    rw [sum_range_succ',Nat.sub_zero,show op3583_expansion_coefficient d k 0 1=1 by
      simp [op3583_expansion_coefficient,op3583_radial_rec],one_mul] at h
    have e : T.eval ((1+z)/2)=1-z := by simp [T]; ring
    rw [eval_sub,eval_pow,e,h]
    have a : A.eval ((1+z)/2)=
        ∑ j ∈ range k, op3583_expansion_coefficient d k (j+1) 1 * H (k-(j+1)) z := by
      unfold A
      rw [eval_finsetSum]
      apply sum_congr rfl
      intro j hj
      rw [eval_mul,eval_C,(hP j (mem_range.mp hj)).2]
    rw [a]
    ring

lemma repr {p : ℕ} {d : ℝ} {H : ℕ → ℝ → ℝ}
    (he : ∀ n ≤ p, ∀ z : ℝ, (1-z)^n =
      ∑ j ∈ range (n+1), op3583_expansion_coefficient d n j 1 * H (n-j) z)
    {P : ℕ → ℝ[X]} (hP : ∀ k ≤ p, ∀ z, H k z = (P k).eval ((1+z)/2))
    (F : ℝ[X]) (hF : F.natDegree ≤ p) :
    ∃ b : ℕ → ℝ, F = ∑ j ∈ range (p+1), C (b j)*P j := by
  let Q := F.comp (1-C (1/2)*X)
  have dq : Q.natDegree ≤ p := by
    apply natDegree_comp_le.trans
    have e : (1-C (1/2)*X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left _ e).trans (by simpa using hF)
  obtain ⟨b,_,e⟩ := ZonalGram.assemble he Q.coeff
  refine ⟨b,?_⟩
  apply Polynomial.funext
  intro x
  let z := 2*x-1
  have q : Q.eval (1-z) = F.eval x := by
    unfold Q
    rw [eval_comp]
    congr 1
    simp [z]
    ring
  rw [←q]
  have ev := congrArg (fun A : ℝ[X] => A.eval (1-z)) (Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le dq))
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at ev
  rw [ev,e,eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  rw [eval_mul,eval_C,hP _ (by simpa using hj),show (1+z)/2=x by unfold z;ring]

lemma action (d t : ℝ) (P : ℝ[X]) :
    ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d t B ∧
    B (fun z => P.eval ((1+z)/2)) = -(JF.L ((d-1)/2) ((d-1)/2) P).eval ((1+t)/2) := by
  obtain ⟨D,hD⟩ := op3583_linear_derivative
  let B : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (d-1)*(t*D f t) - (1-t^2)*D (D f) t
      map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
      map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
      B f = (d-1)*(t*g t) - (1-t^2)*b := by
    have he : D f = g := funext fun s => hD _ _ _ (hf s)
    change (d-1)*(t*D f t) - (1-t^2)*D (D f) t = _
    rw [he,hD _ _ _ hg]
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · rw [h _ (fun _ => 0) 0 (fun s => hasDerivAt_const s _) (hasDerivAt_const t _)]
    ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
    have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
      simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
    have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ] <;> ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*s^n
    have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
      simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
    have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ] <;> ring
  let s := fun z : ℝ => (1+z)/2
  have ds (z : ℝ) : HasDerivAt s (1/2) z := ((hasDerivAt_id' z).const_add 1).div_const 2
  have g (z : ℝ) : HasDerivAt (fun u => P.eval ((1+u)/2)) (P.derivative.eval (s z)*(1/2)) z :=
    (P.hasDerivAt (s z)).comp z (ds z)
  have dg : HasDerivAt (fun z => P.derivative.eval (s z)*(1/2))
      (P.derivative.derivative.eval (s t)*(1/2)*(1/2)) t :=
    ((P.derivative.hasDerivAt (s t)).comp t (ds t)).mul_const _
  rw [h _ _ _ g dg]
  simp [s,JF.L,JF.σ,JF.τ]
  ring

end
end AngularBasis
open Polynomial Finset in
theorem DistanceAux.AngularEigenbasis (d : ℝ) (p : ℕ) (H : ℕ → ℝ → ℝ)
    (ha : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+d-2)*H m z)
    (he : ∀ n ≤ p, ∀ z : ℝ, (1-z)^n =
      ∑ j ∈ range (n+1), op3583_expansion_coefficient d n j 1 * H (n-j) z) :
    let a := (d-1)/2
    ∃ P : ℕ → ℝ[X], (∀ k ≤ p, ∀ z, H k z = (P k).eval ((1+z)/2)) ∧
      (∀ k ≤ p, (P k).natDegree ≤ k) ∧
      (∀ j ≤ p, JF.L a a (P j) = -C ((j:ℝ)*(j+a+a-1))*P j) := by
  classical
  have h (k : ℕ) : ∃ P : ℝ[X], k ≤ p → P.natDegree ≤ k ∧ ∀ z, H k z=P.eval ((1+z)/2) := by
    by_cases hk : k ≤ p
    · obtain ⟨Q,hQ⟩ := AngularBasis.finite p d H he k hk
      exact ⟨Q,fun _ => hQ⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose P hP using h
  refine ⟨P,(fun k hk => (hP k hk).2),(fun k hk => (hP k hk).1),?_⟩
  intro j hj
  apply Polynomial.funext
  intro x
  let z := 2*x-1
  obtain ⟨A,hA,e⟩ := AngularBasis.action d z (P j)
  have b := ha j hj z A hA
  rw [funext (hP j hj).2,e,show (1+z)/2=x by unfold z;ring] at b
  simp only [eval_mul,eval_neg,eval_C]
  dsimp only at b
  rw [show (1+z)/2=x by unfold z;ring] at b
  linarith only [b]

open Finset Polynomial
namespace SeedArithmetic
noncomputable section
set_option maxHeartbeats 2800000

lemma choose (y : ℝ) (r : ℕ) :
    Ring.choose y (r+1) * ((r:ℝ)+1) = Ring.choose y r * (y-r) := by
  rw [Ring.choose_eq_smul,Ring.choose_eq_smul,descPochhammer_succ_right,smeval_mul]
  simp [smeval_sub,smeval_X,smeval_natCast,Nat.factorial_succ]
  field_simp

lemma recurrence {a b : ℝ} {W : JF.Func} (h : JF.good W a b) (i k : ℕ) :
    ((k:ℝ)+a)*W ((X-1)^(i+1)*X^k) = (-b-i)*W ((X-1)^i*X^(k+1)) := by
  let f : ℝ[X] := (X-1)^i*X^k
  have p : (X-1)*derivative ((X-1)^i : ℝ[X])=C (i:ℝ)*(X-1)^i := by
    cases i with
    | zero => simp
    | succ i => rw [derivative_pow,Nat.succ_sub_one,pow_succ];simp;ring
  have q : X*derivative (X^k : ℝ[X])=C (k:ℝ)*X^k := by
    cases k with
    | zero => simp
    | succ k => rw [derivative_X_pow,Nat.succ_sub_one,pow_succ];simp;ring
  have t := h f
  have r : JF.σ*derivative f+JF.τ a b*f =
      C (-b-i)*((X-1)^i*X^(k+1))-C ((k:ℝ)+a)*((X-1)^(i+1)*X^k) := by
    unfold JF.σ JF.τ f
    rw [derivative_mul,pow_succ,pow_succ]
    simp only [map_add,map_sub,map_neg]
    linear_combination -X*X^k*p - (X-1)*(X-1)^i*q
  rw [r,map_sub,JF.cmul,JF.cmul,sub_eq_zero] at t
  exact t.symm

end
end SeedArithmetic
open Polynomial Finset in
theorem DistanceAux.JacobiWeightedTerm {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {W : JF.Func} (h : JF.good W a b) (m i : ℕ) (hi : i ≤ m) :
    Ring.choose ((m:ℝ)+a-1) i * W ((X-1)^i * X^(m-i)) =
      Ring.choose (-b) i * W (X^m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let k := m-(i+1)
    have e : m-i=k+1 := by unfold k;omega
    have cm : (m:ℝ)+a-1-i=(k:ℝ)+a := by
      have q : m=k+1+i := by omega
      rw [q];push_cast;ring
    have u := ih (by omega)
    rw [e] at u
    apply mul_right_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)
    rw [mul_right_comm,SeedArithmetic.choose,cm,mul_right_comm (Ring.choose (-b) (i+1)),
      SeedArithmetic.choose,mul_assoc,SeedArithmetic.recurrence h]
    linear_combination (-b-i)*u

open Polynomial Finset in
theorem DistanceAux.JacobiLinearMean {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {W : JF.Func} (h : JF.good W a b) (m : ℕ) :
    W (shifted_jacobi_polynomial m b (a-1)) = W (X^m) := by
  have v := Ring.add_choose_eq m (Commute.all (-b) ((m:ℝ)+b))
  rw [show -b+((m:ℝ)+b)=m by ring,Ring.choose_natCast,Nat.choose_self,Nat.cast_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at v
  unfold shifted_jacobi_polynomial
  rw [map_sum]
  conv_rhs => rw [←one_mul (W _),v,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mul_assoc,JF.cmul,mul_assoc,show (m:ℝ)+(a-1)=m+a-1 by ring,DistanceAux.JacobiWeightedTerm ha hb h _ _ (by simpa using hj)]
  ring

open Polynomial Finset in
theorem DistanceAux.JacobiBetaPower {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {W : JF.Func} (h : JF.good W a b) (pw : W 1 = 1) (m : ℕ) :
    W (X^m) = JF.ρ a b m := by
  have tilt (k : ℕ) : JF.good (JF.tilt W (X^k)) (a+k) b := by
    induction k with
    | zero => simpa [JF.good] using h
    | succ k ih =>
      intro f
      have x := ih.x f
      rw [JF.tilt_app,JF.tilt_app,←mul_assoc,←pow_succ] at x
      push_cast
      rw [←add_assoc]
      exact x
  induction m with
  | zero => simp [JF.ρ,pw]
  | succ k ih =>
    have g := (tilt k).mean
    rw [JF.tilt_app,JF.tilt_app,mul_one,←pow_succ,ih] at g
    rw [JF.ρ,eq_div_iff (by positivity)]
    linarith only [g]

open Polynomial Finset in
theorem DistanceAux.JacobiSquareMean {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {W : JF.Func} (h : JF.good W a b) (m : ℕ) :
    let P := shifted_jacobi_polynomial m b (a-1)
    W (P^2) = Ring.choose ((m:ℝ)+b) m * W P := by
  intro J
  cases m with
  | zero =>
    simp [J,shifted_jacobi_polynomial]
  | succ k =>
    have hd : J.natDegree ≤ k+1 := JF.upper _ _ _
    have p := SeedTest.repro (k+1) (by omega) W J 1 1 (by
      intro Q hQ
      rw [show 1*J*(X-C 1)*Q= -((1-X)*J*Q) by simp;ring,map_neg,
        SeedTest.right _ _ _ ha hb _ h Q hQ,neg_zero]) J hd
    have top : J.eval 1 = Ring.choose (((k+1:ℕ):ℝ)+b) (k+1) := by
      unfold J shifted_jacobi_polynomial
      rw [eval_finsetSum,sum_eq_single 0]
      · simp
      · intro i _ ne; simp [zero_pow ne]
      simp
    rw [one_mul,←sq,top] at p
    exact p

open Polynomial Finset in
theorem DistanceAux.JacobiChooseFisher (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) :
    let a := ((d:ℝ)-1)/2
    let m := p/2
    let e := p%2
    Ring.choose ((m:ℝ)+a) m =
      (spherical_design_fisher_number d p:ℝ)*JF.ρ a a (m+e) := by
  intro a m e
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0<a := by unfold a;linarith
  have ha2 : 2*a=(d:ℝ)-1 := by unfold a;ring
  let B := fun k : ℕ => ((d+k-2).choose k:ℝ)
  let C := fun k : ℕ => Ring.choose ((k:ℝ)+a) k
  let R := JF.ρ a a
  have c (k : ℕ) : C (k+1)*((k:ℝ)+1) = ((k:ℝ)+a+1)*C k := by
    have e' := SeedArithmetic.choose (k+a) k
    unfold C
    push_cast
    rw [show (k:ℝ)+1+a=k+a+1 by ring,Ring.choose_succ_succ]
    linarith only [e']
  have b (k : ℕ) : B (k+1)*((k:ℝ)+1) = (2*a+k)*B k := by
    have e' : ((d+k-2+1).choose (k+1):ℝ)*((k:ℝ)+1) =
        (↑(d+k-2:ℕ)+1:ℝ)*((d+k-2).choose k:ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (d+k-2) k).symm
    rw [Nat.cast_sub (by omega : 2 ≤ d+k),Nat.cast_add,Nat.cast_ofNat,
      show d+k-2+1=d+(k+1)-2 by omega] at e'
    unfold B
    rw [e',ha2]
    ring
  have ratio (k : ℕ) : a*C k=(a+k)*B k*R k := by
    induction k with
    | zero => simp [B,C,R,JF.ρ]
    | succ k ih =>
      have rr : R (k+1)= (a+k)*R k/(2*a+k) := by
        unfold R
        rw [JF.ρ,two_mul]
      rw [rr]
      push_cast
      apply mul_right_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
      calc
        _ = a*(((k:ℝ)+a+1)*C k) := by rw [←c];ring
        _ = (a+((k:ℝ)+1))*(2*a+k)*B k*((a+k)*R k/(2*a+k)) := by
          field_simp
          linear_combination (k+a+1)*ih
        _ = _ := by rw [mul_assoc (a+_) (2*a+k),←b];ring
  have rel : (((d+m-1).choose m:ℝ))* (2*a) = B m*(2*a+m) := by
    have e' : ((d+m-2).choose m:ℝ)*((d+m-2:ℕ)+1:ℝ) =
        ((d+m-2+1).choose m:ℝ)*((d+m-2+1-m:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq (d+m-2) m
    rw [show d+m-2+1-m=d-1 by omega,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,
      Nat.cast_sub (by omega : 2 ≤ d+m),Nat.cast_add,Nat.cast_ofNat,
      show d+m-2+1=d+m-1 by omega] at e'
    unfold B
    rw [ha2,←e']
    ring
  have hm : 1 ≤ m := by unfold m; omega
  apply mul_left_cancel₀ ha.ne'
  change a*C m = a*((spherical_design_fisher_number d p:ℝ)*JF.ρ a a (m+e))
  rw [ratio]
  by_cases hp' : Even p
  · have e0 : e=0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hp')
    rw [e0,add_zero,spherical_design_fisher_number,if_pos hp']
    have pas : ((d+m-1).choose m:ℝ) = ((d+m-2).choose (m-1):ℝ) + B m := by
      have g := Nat.choose_succ_succ' (d+m-2) (m-1)
      rw [show d+m-2+1=d+m-1 by omega,Nat.sub_add_cancel hm] at g
      unfold B
      exact_mod_cast g
    change _ = a*((↑((d+m-1).choose m + (d+m-2).choose (m-1)):ℝ)*R m)
    rw [Nat.cast_add]
    linear_combination -(R m)*rel + (a*R m)*pas
  have e1 : e=1 := by
    have g : ¬2 ∣ p := fun v => hp' (even_iff_two_dvd.mpr v)
    rw [Nat.dvd_iff_mod_eq_zero] at g
    unfold e
    omega
  rw [e1,spherical_design_fisher_number,if_neg hp']
  change _ = a*((↑(2*(d+m-1).choose m):ℝ)*JF.ρ a a (m+1))
  rw [Nat.cast_mul,Nat.cast_ofNat,JF.ρ,←two_mul]
  change _ = a*(2*((d+m-1).choose m:ℝ)*((a+m)*R m/(2*a+m)))
  field_simp
  linear_combination -(R m)*rel

open Polynomial Finset in
theorem DistanceAux.JacobiFisherNormalization (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    {W : JF.Func} (pw : W 1 = 1)
    (h : JF.good W (((d:ℝ)-1)/2) (((d:ℝ)-1)/2)) :
    let a := ((d:ℝ)-1)/2
    let F := jacobi_fisher_iterate a a p 0
    F.eval 1 = (spherical_design_fisher_number d p:ℝ) * W F := by
  intro a F
  let e := p%2
  let m := p/2
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pa : 0<a := by unfold a;linarith
  have hw : JF.good (JF.tilt W (X^e)) (a+e) a := by
    rcases (show e=0∨e=1 by unfold e;omega) with l|l
    · simp only [l,Nat.cast_zero,pow_zero,add_zero,JF.good,JF.tilt_app,one_mul]
      exact h
    rw [l,pow_one,Nat.cast_one]
    exact JF.good.x h
  let J := shifted_jacobi_polynomial m a (a-1+(e:ℝ))
  let B := Ring.choose ((m:ℝ)+a) m
  have ev : J.eval 1=B := by
    unfold J B shifted_jacobi_polynomial
    rw [eval_finsetSum,sum_eq_single 0]
    · simp
    · intro i _ ne; simp [zero_pow ne]
    simp
  have mean : W F=B*JF.ρ a a (m+e) := by
    have l := DistanceAux.JacobiSquareMean (by positivity) pa hw m
    dsimp only at l
    rw [DistanceAux.JacobiLinearMean (by positivity) pa hw,JF.tilt_app,JF.tilt_app,
      ←pow_add,add_comm e m,DistanceAux.JacobiBetaPower pa pa h pw,
      show a+e-1=a-1+(e:ℝ) by ring] at l
    exact l
  have id : F=X^e*J^2 := rfl
  rw [mean,id,eval_mul,eval_pow,eval_X,one_pow,one_mul,eval_pow,ev]
  have n : B=(spherical_design_fisher_number d p:ℝ)*JF.ρ a a (m+e) :=
    DistanceAux.JacobiChooseFisher d p hd hp
  rw [n]
  ring

open Polynomial Finset in
theorem op3583_fisher_gram (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u) :
    ∃ b : ℕ → ℝ, 1 + (∑ j ∈ range p, b j * H (p-j) 1) = (spherical_design_fisher_number d p:ℝ) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * H (p-j) z) ∧
      ∀ {ι : Type} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → ∀ j < p, ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k,
      b j * H (p-j) (inner ℝ (v k) (v i)) = ∑ l, A l i * A l k := by
  classical
  let a := ((d:ℝ)-1)/2
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0<a := by unfold a; linarith
  obtain ⟨W,pw,hW⟩ := JF.exists_weight ha ha
  have pw' : 0 < W 1 := by rw [pw];norm_num
  let F := jacobi_fisher_iterate a a p 0
  let m := p/2
  let r := p%2
  let J := shifted_jacobi_polynomial m a (a-1+(r:ℝ))
  have fm : F=X^r*J^2 := rfl
  have deg := (JF.initial a a ha ha hW pw' p hp).1
  have pos : 0<W F := (JF.initial a a ha ha hW pw' p hp).2.1
  have h1 : F.eval 1=(spherical_design_fisher_number d p:ℝ)*W F :=
    DistanceAux.JacobiFisherNormalization d p hd hp pw hW
  have he (n) (hn : n ≤ p) := hexp n hn 1 le_rfl
  obtain ⟨P,hP,dP,ep⟩ := DistanceAux.AngularEigenbasis d p H hact he
  have eg (j : ℕ) (hj : j ≤ p) : JF.L a a (P j) =
      -C ((j:ℝ)*(j+a+a-1))*P j := ep _ hj
  have pm : m ≤ p := Nat.div_le_self _ _
  have he' (n) (hn : n ≤ m) := he n (hn.trans pm)
  have hP' (n) (hn : n ≤ m) := hP n (hn.trans pm)
  obtain ⟨c,hc⟩ := AngularBasis.repr he' hP' J (JF.upper _ _ _)
  have gJ : ZonalGram.has d (fun z => J.eval ((1+z)/2)) :=
    DistanceAux.GramFromMean d m hd a ha W hW pw' H
      (fun n hn => hact n (hn.trans pm)) he' P hP' (fun n hn => dP n (hn.trans pm))
      (fun n hn => eg n (hn.trans pm)) c J hc (DistanceAux.JacobiEndpointPairing a ha p hp W hW pw')
  have gx : ZonalGram.has d (fun z => (1+z)/2) := by
    have a' := ((ZonalGram.one d).add (ZonalGram.dot d)).scale (show (0:ℝ) ≤ 1/2 by norm_num)
    convert a' using 1
    ext z
    ring
  let Q := C (W F)⁻¹*F
  have g : ZonalGram.has d (fun z => Q.eval ((1+z)/2)) := by
    have e (x : ℝ) : Q.eval x=(W F)⁻¹*(x^r*(J.eval x)^2) := by
      simp only [Q,fm,eval_mul,eval_C,eval_pow,eval_X]
    simp_rw [e]
    exact ((gx.pow r).mul (gJ.pow 2)).scale (inv_nonneg.mpr pos.le)
  have dq : Q.natDegree ≤ p := (natDegree_C_mul_le _ _).trans deg
  obtain ⟨b,hb⟩ := AngularBasis.repr he hP Q dq
  have e (z : ℝ) : Q.eval ((1+z)/2) = ∑ j ∈ range (p+1), b j*H j z := by
    rw [hb,eval_finsetSum]
    apply sum_congr rfl
    intro j hj
    rw [eval_mul,eval_C,hP _ (by simpa using hj)]
  have p0 : P 0=1 := by
    apply Polynomial.funext
    intro x
    have e := hP 0 (by omega) (2*x-1)
    rw [h0,show (1+(2*x-1))/2=x by ring] at e
    simpa only [eval_one] using e.symm
  have mean (j : ℕ) (hj : j ≤ p) (nj : j ≠ 0) : W (P j)=0 := by
    have z := hW (derivative (P j))
    change W (JF.L a a (P j))=0 at z
    rw [eg j hj,neg_mul,map_neg,JF.cmul,neg_eq_zero] at z
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    exact (mul_eq_zero.mp z).resolve_left (mul_pos (by linarith) (by linarith)).ne'
  have b0 : b 0=1 := by
    have w : W Q=1 := by unfold Q;rw [JF.cmul,inv_mul_cancel₀ pos.ne']
    rw [hb,map_sum,sum_eq_single_of_mem 0 (by simp)] at w
    · rw [JF.cmul,p0,pw,mul_one] at w
      exact w
    intro j hj ne
    rw [JF.cmul,mean j (by simpa using hj) ne,mul_zero]
  have rev (z : ℝ) : Q.eval ((1+z)/2) = 1 + ∑ j ∈ range p, b (p-j)*H (p-j) z := by
    rw [e,←sum_range_reflect (fun j => b j * H j z) (p+1)]
    simp only [Nat.add_sub_cancel,sum_range_succ,Nat.sub_self,b0,h0,one_mul]
    rw [add_comm]
  refine ⟨fun j => b (p-j),?_,?_,?_⟩
  · rw [←rev,show ((1:ℝ)+1)/2=1 by norm_num]
    unfold Q
    rw [eval_mul,eval_C,h1,mul_left_comm,inv_mul_cancel₀ pos.ne',mul_one]
  · intro z hz
    rw [←rev]
    have x : 0 ≤ (1+z)/2 := by linarith [(abs_le.mp hz).1]
    unfold Q
    rw [eval_mul,eval_C]
    apply mul_nonneg (inv_nonneg.mpr pos.le)
    rw [fm,eval_mul,eval_pow,eval_X,eval_pow]
    positivity
  intro ι inst v hv j hj
  obtain ⟨n,A,hA⟩ := ZonalGram.project hd hact b g e (p-j) (Nat.sub_le _ _)
  refine ⟨n,fun l i => A l (v i),?_⟩
  intro i k
  rw [real_inner_comm (v i) (v k)]
  exact hA _ _ (hv i) (hv k)
