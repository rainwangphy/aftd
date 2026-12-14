import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# lu_two_split_prime_codes

Topic: graphs   Node: eb049c155c2d

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

Take two blocks of k distinct monic irreducibles of degree j, all 2k mutually distinct and each admitting two roots of H modulo it. Suppose binary words in W have pairwise Hamming distance at least r/j in the sense j times the distance is at least r. For the full product P there are two indexed families a,b, each Separate at r on W, with every sum a_x+b_y a root modulo P.
-/

namespace LUCover
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] {B : F[X]} {n j k r : ℕ} {K : F}
noncomputable section

lemma supported_crt (p : Fin k → F[X])
    (h : Pairwise fun i j => IsCoprime (p i) (p j))
    (hb : ∀ i, IsCoprime (p i) B) (u : Fin k → F[X]) (S : Finset (Fin k)) :
    ∃ Y : F[X], B ∣ Y ∧ ∀ i ∈ S, p i ∣ Y-u i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,dvd_zero _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Y,hY,g⟩ := ih
    let A := B * ∏ b ∈ s, p b
    have hc : IsCoprime (p i) A := (hb i).mul_right (IsCoprime.prod_right fun b hbs =>
      h (ne_of_mem_of_not_mem hbs hi).symm)
    obtain ⟨x,y,he⟩ := hc
    let Z := Y+A*(y*(u i-Y))
    have d : A ∣ Z-Y := by unfold Z;rw [add_sub_cancel_left];exact dvd_mul_right .. 
    have e : B ∣ Z-Y := (dvd_mul_right ..).trans d
    refine ⟨Z,(dvd_sub_left hY).mp e,?_⟩
    intro b hb
    rcases mem_insert.mp hb with eq|hx
    · subst b
      exact ⟨x*(Y-u i),by unfold Z;linear_combination (u i-Y)*he⟩
    · have l : p b ∣ Z-Y := ((dvd_prod_of_mem p hx).trans (dvd_mul_left ..)).trans d
      simpa using dvd_add l (g b hx)

variable [Fintype F]

lemma make_block (p : Fin k → F[X])
    (hp : ∀ i, p i ∈ primes F j ∧ 2 ≤ (solutions n K (p i)).card)
    (h : Pairwise fun i j => IsCoprime (p i) (p j)) (hb : IsCoprime (∏ i, p i) B)
    (W : Finset (Fin k → Bool))
    (dist : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      r ≤ j * (univ.filter fun i => x i ≠ y i).card) :
    ∃ a : (Fin k → Bool) → F[X],
      (∀ x, B ∣ a x) ∧ (∀ x, (∏ i, p i) ∣ H n K (a x)) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate ((∏ i, p i)*B) r (a x) (a y) := by
  have distinct (i) : ∃ V : Bool → F[X], Function.Injective V ∧
      ∀ v, V v ∈ solutions n K (p i) := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (hp i).2
    refine ⟨fun b => if b then x else y,?_,?_⟩
    · intro v w e
      cases v <;> cases w <;> simp_all only [Bool.false_eq_true,if_false,if_true,ne.symm]
    · intro v
      cases v <;> simp [hx,hy]
  choose V vi mem using distinct
  have g (x : Fin k → Bool) : ∃ Y, B ∣ Y ∧ ∀ i, p i ∣ Y-V i (x i) := by
    obtain ⟨Y,hY,hy⟩ := supported_crt p h (fun i => hb.of_prod_left i (mem_univ i))
      (fun i => V i (x i)) univ
    exact ⟨Y,hY,fun i => hy i (mem_univ i)⟩
  choose a az ha using g
  have pp (i) := mem_primes.mp (hp i).1
  have sol (i v) := (mem_sol (pp i).1.ne_zero).mp (mem i v)
  refine ⟨a,az,?_,?_⟩
  · intro x
    exact Fintype.prod_dvd_of_coprime h fun i => H_dvd (sol i (x i)).2 (ha x i)
  intro x hx y hy ne
  let s := univ.filter fun i => x i ≠ y i
  let t := univ.filter fun i => ¬ x i ≠ y i
  refine ⟨(∏ i ∈ t,p i)*B,∏ i ∈ s,p i,?_,?_,?_,?_⟩
  · rw [show (∏ i, p i) = (∏ i ∈ s,p i)*(∏ i ∈ t,p i)
      from (prod_filter_mul_prod_filter_not _ _ _).symm]
    ring
  · have c : IsCoprime (∏ i ∈ t,p i) B := IsCoprime.prod_left fun i _ =>
      hb.of_prod_left i (mem_univ _)
    apply c.mul_dvd _ (dvd_sub (az x) (az y))
    apply Finset.prod_dvd_of_coprime (h.set_pairwise t)
    intro i hi
    have e : x i=y i := not_ne_iff.mp (mem_filter.mp hi).2
    have a1 := ha x i
    rw [e] at a1
    simpa using dvd_sub a1 (ha y i)
  · apply IsCoprime.prod_right
    intro i hi
    apply IsCoprime.symm
    apply (pp i).2.1.coprime_iff_not_dvd.mpr
    intro hxy
    have dv := dvd_sub hxy (dvd_sub (ha x i) (ha y i))
    have l : p i ∣ V i (x i)-V i (y i) := by
      convert dv using 1
      ring
    exact (mem_filter.mp hi).2 (vi i (short_eq (pp i).1.ne_zero (sol i _).1 (sol i _).1 l))
  · rw [natDegree_prod_of_monic _ _ (fun i _ => (pp i).1),
      sum_congr rfl (g:=fun _ => j) (fun i _ => (pp i).2.2),sum_const,smul_eq_mul,mul_comm]
    exact dist x hx y hy ne

end
end LUCover

open Polynomial Finset LUCover LUCount LUPoly Classical in
theorem lu_two_split_prime_codes {F : Type} [Field F] [Fintype F] {K : F} {n j k r : ℕ}
    (p : Bool → Fin k → F[X])
    (inj : Function.Injective (fun z : Bool × Fin k => p z.1 z.2))
    (hp : ∀ e i, p e i ∈ primes F j ∧ 2 ≤ (solutions n K (p e i)).card)
    (W : Finset (Fin k → Bool))
    (dist : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      r ≤ j * (univ.filter fun i => x i ≠ y i).card) :
    let P := (∏ i, p false i) * ∏ i, p true i
    ∃ a b : (Fin k → Bool) → F[X],
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate P r (a x) (a y)) ∧
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate P r (b x) (b y)) ∧
      ∀ x ∈ W, ∀ y ∈ W, P ∣ H n K (a x+b y) := by
  let C := fun e => ∏ i, p e i
  have pp (e i) := mem_primes.mp (hp e i).1
  have pair (e f : Bool) (i l : Fin k) (ne : (e,i) ≠ (f,l)) : IsCoprime (p e i) (p f l) :=
    (pp e i).2.1.coprime_iff_not_dvd.mpr
      (LUPoly.sep ⟨(pp e i).1,(pp e i).2.1⟩ ⟨(pp f l).1,(pp f l).2.1⟩ (fun h => ne (inj h)))
  have same (e) : Pairwise fun i l => IsCoprime (p e i) (p e l) :=
    fun i l ne => pair e e i l (by simp [ne])
  have cop : IsCoprime (C false) (C true) :=
    IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun l _ => pair _ _ i l (by simp)
  obtain ⟨a,az,ah,ha⟩ := LUCover.make_block _ (hp false) (same _) cop W dist
  obtain ⟨b,bz,bh,hb⟩ := LUCover.make_block _ (hp true) (same _) cop.symm W dist
  intro P
  refine ⟨a,b,ha,?_,?_⟩
  · change ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate (C false*C true) r (b x) (b y)
    rw [mul_comm]
    exact hb
  · intro x _ y _
    apply cop.mul_dvd
    · exact H_dvd (ah x) (by simpa using bz y)
    · exact H_dvd (bh y) (by simpa using az x)
