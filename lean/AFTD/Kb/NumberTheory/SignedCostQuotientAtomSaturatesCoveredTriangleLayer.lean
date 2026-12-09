import AFTD.Prelude
import AFTD.Kb.NumberTheory.GroupAtomHasOneLayerInFrequentGeneratorCoordinates
import AFTD.Kb.NumberTheory.SignedGapGeneratorSwapSaturatesOneLayer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# signed_cost_quotient_atom_saturates_covered_triangle_layer

Topic: elementary_number_theory   Node: 004b4d6492dc

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

In a signed-cost quotient satisfying a gap, a positive minimal quotient subatom supplies a single full layer when its generator occurs at least D/2 times and all available block representatives meet one of the two stated slot-to-loss budgets.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem ms_sum_pointwise {α : Type*} (S : Multiset α) (f g : α → ℕ)
    (p : ∀ v ∈ S, f v ≤ g v) : (S.map f).sum ≤ (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons v S ih =>
    simp only [map_cons,sum_cons]
    exact Nat.add_le_add (p v (mem_cons_self ..)) (ih (fun z hz => p z (mem_cons_of_mem hz)))

theorem signed_cost_quotient_atom_saturates_covered_triangle_layer
    {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (p : α) (E O U : Multiset α) (X D W L H : ℕ) (g : G)
    (phase : α → G) (A : α → ℤ) (k b : α → ℕ)
    (dec : O=replicate X p+E) (pp : p ∉ E)
    (dp : 1 < D) (lp : 0 < L) (deficit : L+H=W) (ord : addOrderOf g=D)
    (pk : k p=1) (pb : b p=0)
    (phase_eq : ∀ z ∈ O,phase z=k z • g) (slots : ∀ z ∈ O,k z < D)
    (price : ∀ z ∈ O,A z=(k z:ℤ)*W-(D:ℤ)*b z)
    (total : (O.map A).sum=(D:ℤ)*L)
    (gap : ∀ S ≤ O,(S.map phase).sum=0 → 0 < (S.map A).sum → (D:ℤ)*L ≤ (S.map A).sum)
    (ue : U ≤ O) (zero : (U.map phase).sum=0) (expensive : (D:ℤ)*L ≤ (U.map A).sum)
    (free : ∀ S  <  U.map phase,S.sum=0 → S=0)
    (long : D ≤ 2*(U.map phase).count g) (large : 1 < U.card)
    (atMost : ∀ z ∈ E,b z < W) (short : ∀ z ∈ E,2*k z ≤ D → b z < L)
    (budget : (2*H ≤ D ∧ ∀ z ∈ E,k z ≤ b z) ∨ (H ≤ D ∧ ∀ z ∈ E,2*k z ≤ b z)) :
    X+(E.map k).sum=D ∧ (E.map b).sum=H := by
  classical
  have subE : E ≤ O := dec ▸ Multiset.le_add_left E (replicate X p)
  have dp' : 0 < (D:ℤ) := by exact_mod_cast (show 0 < D by omega)
  have phaseRep (Z : Multiset α) (le : Z ≤ O) :
      (Z.map k).map (fun n => n • g)=Z.map phase := by
    rw [map_map]
    exact Multiset.map_congr rfl (fun z hz => (phase_eq z (mem_of_le le hz)).symm)
  have phaseSum (Z : Multiset α) (le : Z ≤ O) : (Z.map phase).sum=(Z.map k).sum • g := by
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons z Z ih =>
      simp only [map_cons,sum_cons,add_nsmul]
      rw [phase_eq z (mem_of_le le (mem_cons_self ..)),ih ((le_cons_self ..).trans le)]
  have priceSum (Z : Multiset α) (le : Z ≤ O) :
      (Z.map A).sum=((Z.map k).sum:ℤ)*W-(D:ℤ)*(Z.map b).sum := by
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons z Z ih =>
      simp only [map_cons,sum_cons,Nat.cast_add]
      rw [price z (mem_of_le le (mem_cons_self ..)),ih ((le_cons_self ..).trans le)]
      ring
  have upos (v : ℕ) (hv : v ∈ U.map k) : 0 < v ∧ v < D := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    refine ⟨?_,slots z (mem_of_le ue hz)⟩
    by_contra! no
    have zer : phase z=0 := by rw [phase_eq z (mem_of_le ue hz),show k z=0 by omega,zero_nsmul]
    have sub : ({phase z}:Multiset G)  <  U.map phase := lt_of_le_of_ne
      (singleton_le.mpr (mem_map_of_mem _ hz)) (by intro h;have hh := congrArg card h;simp at hh;omega)
    have impossible := free _ sub (by simp [zer])
    simp at impossible
  have rep := phaseRep U ue
  have one := group_atom_has_one_layer_in_frequent_generator_coordinates g D (by omega) ord (U.map k) upos
    (rep ▸ zero) (rep ▸ free) (rep ▸ long)
  have split (Z : Multiset α) : Z=replicate (Z.count p) p+Z.filter (fun x => x ≠ p) := by
    ext z
    by_cases h : z=p
    · subst z;simp
    · simp [h,Ne.symm h,Multiset.count_replicate]
  let F := U.filter (fun x => x ≠ p)
  have fE : F ≤ E := by
    have le := filter_le_filter (p:=fun x => x ≠ p) ue
    rw [dec,filter_add] at le
    have er : E.filter (fun z => z ≠ p)=E := Multiset.filter_eq_self.mpr (fun z hz e => pp (e ▸ hz))
    have nul : (replicate X p).filter (fun z => z ≠ p)=0 := Multiset.filter_eq_nil.mpr (fun z hz => not_not.mpr (Multiset.eq_of_mem_replicate hz))
    rw [nul,zero_add,er] at le
    exact le
  have cnt := count_le_of_le p ue
  rw [dec,count_add,count_replicate_self,count_eq_zero.mpr pp,add_zero] at cnt
  have umap (f : α → ℕ) : (U.map f).sum=U.count p*f p+(F.map f).sum := by
    conv_lhs => rw [split U]
    simp [F,nsmul_eq_mul]
  have kU := umap k
  rw [pk,mul_one,one] at kU
  have pU := priceSum U ue
  rw [one,umap b,pb,mul_zero,zero_add] at pU
  have bU : (F.map b).sum ≤ H := by
    have e : (L:ℤ)+H=W := by exact_mod_cast deficit
    apply (Nat.cast_le (α:=ℤ)).mp
    apply (mul_le_mul_iff_right₀ dp').mp
    nlinarith only [expensive,pU,congrArg (fun x : ℤ => (D:ℤ)*x) e]
  have sumO (f : α → ℕ) : (O.map f).sum=X*f p+(E.map f).sum := by rw [dec];simp [nsmul_eq_mul]
  have block (Z : Multiset α) (le : Z ≤ E) (cap : (Z.map k).sum ≤ D) (av : D ≤ X+(Z.map k).sum) :
       (Z.map b).sum ≤ H ∨ W ≤ (Z.map b).sum := by
    let n := D-(Z.map k).sum
    let V := replicate n p+Z
    have nn : n+(Z.map k).sum=D := by dsimp [n];omega
    have sub : V ≤ O := dec ▸ add_le_add ((replicate_le_replicate _).mpr (by dsimp [n];omega)) le
    have vk : (V.map k).sum=D := by simpa [V,pk,nsmul_eq_mul] using nn
    have vb : (V.map b).sum=(Z.map b).sum := by simp [V,pb,nsmul_eq_mul]
    have vz : (V.map phase).sum=0 := by rw [phaseSum V sub,vk,←ord,addOrderOf_nsmul_eq_zero]
    have val := priceSum V sub
    rw [vk,vb] at val
    by_cases pos : 0 < (V.map A).sum
    · left
      have h := gap V sub vz pos
      have e : (L:ℤ)+H=W := by exact_mod_cast deficit
      apply (Nat.cast_le (α:=ℤ)).mp
      apply (mul_le_mul_iff_right₀ dp').mp
      nlinarith only [h,val,congrArg (fun x : ℤ => (D:ℤ)*x) e]
    · right
      apply (Nat.cast_le (α:=ℤ)).mp
      apply (mul_le_mul_iff_right₀ dp').mp
      nlinarith only [val,le_of_not_gt pos]
  have all := priceSum O le_rfl
  rw [total,sumO k,sumO b,pk,pb,mul_one,mul_zero,zero_add] at all
  apply signed_gap_generator_swap_saturates_one_layer E k b X D W L H (by omega) lp deficit
    (by exact_mod_cast (show (W:ℤ)*(X+(E.map k).sum)=(D:ℤ)*(L+(E.map b).sum) by
      simp only [Nat.cast_add] at all ⊢; nlinarith only [all])) (fun z hz => (slots z (mem_of_le subE hz)).le)
    atMost short _ block ⟨F,fE,by omega,by omega,bU⟩
  intro S le lo
  rcases budget with ⟨big,pw⟩|⟨big,pw⟩
  · have h := ms_sum_pointwise S k b (fun z hz => pw z (mem_of_le le hz));omega
  · have h := ms_sum_pointwise S (fun z => 2*k z) b (fun z hz => pw z (mem_of_le le hz))
    have twice (T : Multiset α) : (T.map (fun z => 2*k z)).sum=2*(T.map k).sum := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons z T ih => simp only [map_cons,sum_cons,ih,Nat.mul_add]
    rw [twice] at h
    omega
