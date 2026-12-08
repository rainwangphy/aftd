import AFTD.Prelude
import AFTD.Kb.NumberTheory.SymmetricIntegerSlabParitySelection
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.Tcs.F

/-!
# five_point_atom_has_two_removable_coordinate_intervals

Topic: elementary_number_theory   Node: b32b33eed816

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

For a positive minimal integer relation on five planar columns spanning rank two and any integral linear objective taking value L>1 on it, two coordinate bounds may be discarded: every relation respecting the three other coordinate intervals has objective at most zero or at least L.
-/

set_option maxHeartbeats 1200000

private theorem rank_three_integer_module_slab_selection
    {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℤ V] [Module.Free ℤ V] [Module.Finite ℤ V]
    (rank : Module.finrank ℤ V ≤ 3) (f : I → V →ₗ[ℤ] ℤ) (x : V)
    (t : I → ℤ) (tp : ∀ i,0 < t i)
    (empty : ∀ v,∃ i,t i ≤ |2*f i v-f i x|) :
    ∃ S : Finset I,S.card ≤ 4 ∧ ∀ v,∃ i ∈ S,t i ≤ |2*f i v-f i x| := by
  classical
  let n := Module.finrank ℤ V
  let e : V ≃ₗ[ℤ] (Fin n → ℤ) := (Module.finBasis ℤ V).equivFun
  let color (v : V) : Fin n → ZMod 2 := fun j => e v j
  let F (i : I) (v : V) := 2*f i v-f i x
  have mid (v w : V) (h : color v=color w) : ∃ z,∀ i,2*F i z=F i v+F i w := by
    let z := e.symm (fun j => (e v j+e w j)/2)
    have eq : (2:ℤ) • z=v+w := by
      apply e.injective
      ext j
      have hh := (ZMod.intCast_eq_intCast_iff' (e v j) (e w j) 2).mp (congrFun h j)
      simp [z,Pi.smul_apply,smul_eq_mul]
      omega
    refine ⟨z,fun i => ?_⟩
    have double : z+z=v+w := by simpa only [two_zsmul] using eq
    have h' := congrArg (f i) double
    simp only [map_add] at h'
    dsimp [F]
    linarith only [h']
  obtain ⟨S,card,cert⟩ := symmetric_integer_slab_parity_selection F color (fun v => x-v)
    (by intro v i;dsimp [F];rw [map_sub];ring) mid t tp empty
  have pow : 2^n ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) rank
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at card
  exact ⟨S,by omega,cert⟩

private theorem sum_fin_remove_two {n : ℕ} (a b : Fin n) (ne : a ≠ b) (g : Fin n → ℤ) :
    (∑ i,g i) = g a+g b+∑ i ∈ (Finset.univ.erase a).erase b,g i := by
  have e := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  have f := Finset.sum_erase_add (Finset.univ.erase a) g (show b ∈ Finset.univ.erase a by simp [ne.symm])
  omega

private theorem planar_five_kernel_rank_le_three (P : Fin 5 → ℤ×ℤ) (a b : Fin 5) (d : davenport_det (P a) (P b) ≠ 0) :
    Module.finrank ℤ (planar_five_integral_kernel P) ≤ 3 := by
  classical
  have ab : a ≠ b := by rintro rfl;apply d;simp [davenport_det,mul_comm]
  let S := (Finset.univ.erase a).erase b
  have mem (i : Fin 5) : i ∈ S ↔ i ≠ a ∧ i ≠ b := by simp [S,and_comm]
  have sc : S.card = 3 := by
    simp [S,Finset.card_erase_of_mem,ab.symm]
  let proj : planar_five_integral_kernel P →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun v i => v.1 i
      map_add' := by intro u v;rfl
      map_smul' := by intro s u;rfl }
  have inj : Function.Injective proj := by
    intro u v eq
    have other (j) (hj : j ∈ S) : u.1 j=v.1 j := congrFun eq ⟨j,hj⟩
    have form (f : Fin 5 → ℤ) (uz : (∑ i,u.1 i*f i)=0) (vz : (∑ i,v.1 i*f i)=0) :
        (u.1 a-v.1 a)*f a+(u.1 b-v.1 b)*f b=0 := by
      rw [sum_fin_remove_two a b ab] at uz vz
      have rest : (∑ j ∈ S,u.1 j*f j)=(∑ j ∈ S,v.1 j*f j) :=
        Finset.sum_congr rfl (fun j hj => congrArg (·*f j) (other j hj))
      change u.1 a*f a+u.1 b*f b+(∑ j ∈ S,u.1 j*f j)=0 at uz
      rw [rest] at uz
      linear_combination uz-vz
    obtain ⟨ux,uy⟩ := u.property
    obtain ⟨vx,vy⟩ := v.property
    have eX := form (fun i => (P i).1) ux vx
    have eY := form (fun i => (P i).2) uy vy
    have e0 : davenport_det (P a) (P b)*(u.1 a-v.1 a)=0 := by
      dsimp [davenport_det];linear_combination (P b).2*eX-(P b).1*eY
    have e1 : davenport_det (P a) (P b)*(u.1 b-v.1 b)=0 := by
      dsimp [davenport_det];linear_combination (P a).1*eY-(P a).2*eX
    apply Subtype.ext
    ext i
    by_cases ia : i=a
    · exact ia ▸ sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left d)
    by_cases ib : i=b
    · exact ib ▸ sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left d)
    exact other i ((mem i).mpr ⟨ia,ib⟩)
  simpa [sc] using proj.finrank_le_finrank_of_injective inj

theorem five_point_atom_has_two_removable_coordinate_intervals
    (P : Fin 5 → ℤ×ℤ) (r s : Fin 5) (d : davenport_det (P r) (P s) ≠ 0)
    (x : Fin 5 → ℤ) (pos : ∀ i,0 < x i)
    (zero : x ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ x i) → y=0 ∨ y=x)
    (w : Fin 5 → ℤ) (L : ℤ) (eq : ∑ i,w i*x i=L) (long : 1 < L) :
    ∃ a b : Fin 5, a ≠ b ∧ ∀ y ∈ planar_five_integral_kernel P,
      (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ x i) →
      (∑ i,w i*y i) ≤ 0 ∨ L ≤ ∑ i,w i*y i := by
  classical
  let V := planar_five_integral_kernel P
  let h : V →ₗ[ℤ] ℤ :=
    { toFun := fun v => ∑ j,w j*v.1 j
      map_add' := by intro u v;simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro s u;simp [smul_eq_mul,mul_left_comm,Finset.mul_sum] }
  let eval (i : Fin 5) : V →ₗ[ℤ] ℤ :=
    { toFun := fun v => v.1 i
      map_add' := by intro u v;rfl
      map_smul' := by intro s u;rfl }
  let f : Option (Fin 5) → V →ₗ[ℤ] ℤ := fun o => o.elim h eval
  let t : Option (Fin 5) → ℤ := fun o => o.elim (L-1) (fun i => x i+1)
  let X : V := ⟨x,zero⟩
  have hx : h X = L := eq
  have tp (o) : 0 < t o := by cases o with
    | none => change 0<L-1; omega
    | some i => change 0<x i+1;have := pos i;omega
  have empty (v : V) : ∃ o,t o ≤ |2*f o v-f o X| := by
    by_contra! inside
    have bounds (i) : 0 ≤ v.1 i ∧ v.1 i ≤ x i := by
      have hv := inside (some i)
      change |2*v.1 i-x i|<x i+1 at hv
      rw [abs_lt] at hv;omega
    have hh := inside none
    change |2*h v-h X|<L-1 at hh
    rw [hx,abs_lt] at hh
    rcases minimal v.1 v.2 bounds with nul|full
    · have ev : v=0 := Subtype.ext nul
      rw [ev,map_zero] at hh;omega
    · have ev : v=X := Subtype.ext full
      rw [ev,hx] at hh;omega
  obtain ⟨S,cap,rule⟩ := rank_three_integer_module_slab_selection (planar_five_kernel_rank_le_three P r s d) f X t tp empty
  have ns : none ∈ S := by
    obtain ⟨o,ho,bad⟩ := rule 0
    cases o with
    | none => exact ho
    | some i =>
        change x i+1 ≤ |2*0-x i| at bad
        simp [abs_of_pos (pos i)] at bad
  have card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin] at card
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ\S).card by omega)
  have outA := (Finset.mem_sdiff.mp ha).2
  have outB := (Finset.mem_sdiff.mp hb).2
  cases a with
  | none => contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      refine ⟨a,b,fun e => ne (congrArg some e),?_⟩
      intro y ker bounds
      obtain ⟨o,ho,hh⟩ := rule ⟨y,ker⟩
      cases o with
      | none =>
        change L-1 ≤ |2*(∑ i,w i*y i)-h X| at hh
        rw [hx,le_abs] at hh;omega
      | some j =>
        have g := bounds j (fun e => outA (e ▸ ho)) (fun e => outB (e ▸ ho))
        change x j+1 ≤ |2*y j-x j| at hh
        rw [le_abs] at hh;omega
