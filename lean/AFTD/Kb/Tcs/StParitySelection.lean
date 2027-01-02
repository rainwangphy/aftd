import AFTD.Prelude
import AFTD.Kb.Tcs.StSpinAlternative
import AFTD.Kb.Tcs.StSpinBalance

/-!
# st_parity_selection

Topic: graphs   Node: 1983b25d48ca

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

Let D be a symmetric relation on a finite type, with sets F of unconstrained vertices and S of vertices demanding odd degree. Suppose every D-closed set disjoint from F contains evenly many elements of S. There is a symmetric subrelation with degree odd exactly on S at all vertices outside F.
-/

namespace STSpin

variable {V : Type*} [Fintype V]
private def profiles (D : V → V → Prop) (free : Set V) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | ∃ E : V → V → ZMod 2, (∀ u v, E u v = E v u) ∧
    (∀ u v, ¬ D u v → E u v = 0) ∧ (∀ u ∉ free, (∑ v, E u v) = f u)}
  zero_mem' := ⟨fun _ _ => 0,by simp⟩
  add_mem' := by
    rintro f g ⟨E,hE,eE,sE⟩ ⟨F,hF,eF,sF⟩
    refine ⟨fun i j => E i j + F i j, fun i j => by dsimp only; rw [hE i j,hF i j],?_,?_⟩
    · intro i j h
      simp [eE i j h,eF i j h]
    · intro i h
      rw [Finset.sum_add_distrib,sE i h,sF i h]
      rfl
  smul_mem' := by
    rintro c f ⟨E,hE,eE,sE⟩
    refine ⟨fun i j => c * E i j, fun i j => by dsimp only; rw [hE i j],?_,?_⟩
    · intro i j h
      simp [eE i j h]
    · intro i h
      rw [← Finset.mul_sum,sE i h]
      rfl

private theorem edge_profile {D : V → V → Prop} {free : Set V}
    {u v : V} (h : D u v) (h' : D v u) :
    (fun w => STSpin.bit (w = u)) + (fun w => STSpin.bit (w = v)) ∈ profiles D free := by
  classical
  refine ⟨fun i j => STSpin.bit (i = u ∧ j = v) + STSpin.bit (i = v ∧ j = u),?_,?_,?_⟩
  · intro i j
    dsimp only
    rw [add_comm,@and_comm (i = u) (j = v),@and_comm (i = v) (j = u)]
  · intro i j hij
    dsimp only
    rw [bit_false (p := i = u ∧ j = v) (by rintro ⟨rfl,rfl⟩; exact hij h),
      bit_false (p := i = v ∧ j = u) (by rintro ⟨rfl,rfl⟩; exact hij h'), add_zero]
  · intro i _
    rw [Finset.sum_add_distrib,Pi.add_apply]
    have h1 (a b : V) : (∑ j, STSpin.bit (i = a ∧ j = b)) = STSpin.bit (i = a) := by
      by_cases hi : i = a <;> simp [STSpin.bit,hi]
    exact congrArg₂ (· + ·) (h1 u v) (h1 v u)

private theorem binary (c : ZMod 2) : c = STSpin.bit (c ≠ 0) := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with h|h <;> simp [STSpin.bit,h]

end STSpin

open STSpin

theorem st_parity_selection {V : Type*} [Finite V] (D : V → V → Prop)
    (sym : ∀ ⦃u v⦄, D u v → D v u)
    (free S : Set V)
    (cut : ∀ A : Set V, Disjoint A free →
      (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ S).ncard) :
    ∃ R : V → V → Prop, (∀ ⦃u v⦄, R u v → R v u) ∧ (∀ ⦃u v⦄, R u v → D u v) ∧
      ∀ u ∉ free, ({v | R u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S) := by
  classical
  letI := Fintype.ofFinite V
  let L := STSpin.profiles D free
  let g := fun u => STSpin.bit (u ∈ S)
  have hg : g ∈ L := by
    by_contra h
    obtain ⟨φ,ne,bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have zero (f : V → ZMod 2) (hf : f ∈ L) : φ f = 0 := by
      have hm : φ f ∈ L.map φ := ⟨f,hf,rfl⟩
      rwa [bot,Submodule.mem_bot] at hm
    let d := fun u : V => fun w : V => STSpin.bit (w = u)
    let A := {u | φ (d u) ≠ 0}
    have dis : Disjoint A free := by
      rw [Set.disjoint_left]
      intro u ha hu
      apply ha
      apply zero
      refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ _ => rfl,?_⟩
      intro w hw
      have e : w ≠ u := by rintro rfl; contradiction
      simp [d,STSpin.bit,e]
    have cls : ∀ u ∈ A, ∀ v, D u v → v ∈ A := by
      intro u ha v huv he
      have h0 := zero (d u + d v) (STSpin.edge_profile huv (sym huv))
      rw [map_add,he,add_zero] at h0
      exact ha h0
    have sum : g = ∑ u, g u • d u := by
      ext w
      rw [Finset.sum_apply,Finset.sum_eq_single w]
      · simp [d,STSpin.bit]
      · intro u _ hu
        simp [d,STSpin.bit,Ne.symm hu]
      · simp
    apply ne
    rw [sum,map_sum]
    calc
      _ = ∑ u : V, STSpin.bit (u ∈ A ∩ S) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [map_smul,smul_eq_mul]
        change STSpin.bit (u ∈ S) * φ (d u) = STSpin.bit (u ∈ A ∩ S)
        by_cases hu : u ∈ S
        · rw [bit_true hu,one_mul]
          simpa only [Set.mem_inter_iff,hu,and_true,A,Set.mem_setOf_eq] using STSpin.binary (φ (d u))
        · simp [hu,STSpin.bit]
      _ = 0 := by
        rw [STSpin.sum_bit,show {u | u ∈ A ∩ S} = A ∩ S by rfl]
        obtain ⟨k,hk⟩ := cut A dis cls
        rw [hk,Nat.cast_add,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  obtain ⟨E,es,ed,sum⟩ := hg
  refine ⟨fun i j => E i j ≠ 0,fun i j h eq => h ((es i j).trans eq),?_,?_⟩
  · exact fun i j h => by by_contra hj; exact h (ed i j hj)
  · intro i hi
    rw [← STSpin.sum_bit,← show ∑ j, E i j = STSpin.bit (i ∈ S) from sum i hi]
    exact Finset.sum_congr rfl fun j _ => (STSpin.binary _).symm
