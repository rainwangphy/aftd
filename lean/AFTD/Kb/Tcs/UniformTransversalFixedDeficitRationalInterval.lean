import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonPrivateColorCost
import AFTD.Kb.Tcs.TransversalPoissonCoreCloneInvariance
import AFTD.Kb.Tcs.TransversalDisjointPrivatePaddingDeficit
import AFTD.Kb.Tcs.TransversalSampleSimultaneousRowCount
import AFTD.Kb.Tcs.LeafMarkingMono
import AFTD.Kb.Tcs.UniformTransversalBoundedPoissonCoreReduction
import AFTD.Kb.Tcs.UniformTransversalQuantitativePoissonCoreRealization
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.UniformTransversalColorSubsamplingIdentity
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Tau
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.M
import AFTD.Kb.GameTheoryEconomics.Deficit
import AFTD.Kb.Tcs.Weight

/-!
# uniform_transversal_fixed_deficit_rational_interval

Topic: combinatorics   Node: 42fee7734bc3

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

An explicit rational finite search returns a value q(k,n) such that q(k,n)−7/n ≤ Γ(k) ≤ q(k,n), with Γ the infimum of all finite uniform-family weights of deficit at most k. The search enumerates only the prescribed row counts and uniformities on the common bounded ground set.
-/

open Finset
namespace TransversalSampling
open scoped Classical
open TransversalBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem palette_congr (s : ℕ) (F : Finset (Finset V)) (B D : Finset V)
    (eq : ∀ x∈F.biUnion id,x∈B ↔ x∈D) :
    poisson_leaf_core_objective s F B = poisson_leaf_core_objective s F D := by
  classical
  have vi : TransversalLeaf.visible F B=TransversalLeaf.visible F D := by
    ext x; simp only [TransversalLeaf.visible,mem_inter]
    exact ⟨fun h => ⟨(eq x h.2).mp h.1,h.2⟩,fun h => ⟨(eq x h.2).mpr h.1,h.2⟩⟩
  unfold poisson_leaf_core_objective; rw [vi]; congr 1; funext Q
  apply congrArg (uniform_minimal_transversal_weight s)
  apply image_congr; intro E e; ext x; simp only [mem_sdiff]
  constructor
  · rintro ⟨xe,xb⟩; exact ⟨xe,fun xd => xb ((eq x (mem_biUnion.mpr ⟨E,(mem_filter.mp e).1,xe⟩)).mpr xd)⟩
  · rintro ⟨xe,xd⟩; exact ⟨xe,fun xb => xd ((eq x (mem_biUnion.mpr ⟨E,(mem_filter.mp e).1,xe⟩)).mp xb)⟩
theorem fill (r : ℕ) (hr : 0 < r) (F : Finset (Finset V)) (D K : Finset V)
    (ne : ∀ E∈F,E.Nonempty) (room : ∀ E∈F,(E∩K).card ≤ r) :
    ∃ (N : ℕ) (G : Finset (Finset (Fin N))) (P : Finset (Fin N)),(∀ E∈G,E.card=r) ∧ G.card ≤ F.card ∧
      P.card ≤ D.card ∧ P.card ≤ F.card*r ∧ finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ finset_transversal_number (G.filter (fun E => Disjoint E P)) ∧
      poisson_leaf_core_objective r G P ≤ poisson_leaf_core_objective r (cut F K) D + (∑ E∈F,(r-(E∩K).card):ℕ)/(r:ℝ) := by
  classical
  let I := {E // E∈F}
  let W := V ⊕ (I × Fin r)
  let f : V → W := Sum.inl
  have fi : Function.Injective f := Sum.inl_injective
  let fillCount (i : I) := r-(i.val∩K).card
  let label (i : I) (j : Fin (fillCount i)) : W := Sum.inr (i,⟨j.val,j.isLt.trans_le (Nat.sub_le ..)⟩)
  have ji (i : I) : Function.Injective (label i) := by
    intro a b eq; exact Fin.ext (congrArg (fun z : I×Fin r => z.2.val) (Sum.inr.inj eq))
  let added (i : I) := (univ : Finset (Fin (fillCount i))).image (label i)
  let X := (univ : Finset I).biUnion added
  let base (i : I) := (i.val∩K).image f
  let rows (i : I) := base i ∪ added i
  let A := (univ : Finset I).image rows
  let P := (D∩K∩F.biUnion id).image f
  have oldclean (x : V) : f x∉X := by
    intro h; obtain ⟨i,_,z⟩ := mem_biUnion.mp h; obtain ⟨j,_,e⟩ := mem_image.mp z; cases e
  have dX : Disjoint P X := by
    apply disjoint_left.mpr; intro y yp; obtain ⟨x,_,rfl⟩ := mem_image.mp yp; exact oldclean x
  have inc (i : I) : added i ⊆ X := fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have bc (i : I) : Disjoint (base i) X := by
    apply disjoint_left.mpr; intro y yb; obtain ⟨x,_,rfl⟩ := mem_image.mp yb; exact oldclean x
  have ac (i : I) : (added i).card=fillCount i := by simp [added,card_image_of_injective _ (ji i)]
  have sr (i : I) : (rows i).card=r := by
    have c := room i.val i.property
    dsimp only [rows]; rw [card_union_of_disjoint ((bc i).mono_right (inc i)),ac,card_image_of_injective _ fi]
    dsimp only [fillCount]; omega
  have uniformA : ∀ E∈A,E.card=r := by intro E e; obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact sr i
  have cardA : A.card ≤ F.card := by simpa [A,I] using (card_image_le (s:=univ) (f:=rows))
  have cc : X.card ≤ ∑ E∈F,(r-(E∩K).card) := by
    have h := card_biUnion_le (s:=univ) (t:=added)
    simp_rw [ac] at h
    exact h.trans_eq (Finset.sum_attach F (fun E => r-(E∩K).card))
  have onlybase (i : I) : rows i ∩ (univ\X)=base i := by
    ext y; simp only [rows,mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    exact ⟨fun ⟨h,no⟩ => h.resolve_right (fun hx => no (inc i hx)),fun h => ⟨Or.inl h,disjoint_left.mp (bc i) h⟩⟩
  have core : cut A (univ\X)=(cut F K).image (fun E => E.image f) := by
    ext R; simp only [cut,A,mem_image,mem_univ,true_and]; constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i.val∩K,⟨_,i.property,rfl⟩,onlybase i |>.symm⟩
    · rintro ⟨_,⟨E,e,rfl⟩,rfl⟩; let i : I := ⟨E,e⟩
      exact ⟨rows i,⟨i,rfl⟩,onlybase i⟩
  let D₀ := D∩K∩F.biUnion id
  have markeq : ∀ x,f x∈P ↔ x∈D₀ := fun x => by simp [P,D₀,mem_image,fi.eq_iff]
  have baseobj : poisson_leaf_core_objective r (cut A (univ\X)) P=poisson_leaf_core_objective r (cut F K) D := by
    rw [core,TransversalClone.poisson_embed r (cut F K) D₀ P f fi markeq]
    have ins : (cut F K).biUnion id ⊆ K∩F.biUnion id := by
      intro x h; obtain ⟨_,rr,xR⟩ := mem_biUnion.mp h; obtain ⟨E,e,rfl⟩ := mem_image.mp rr
      exact mem_inter.mpr ⟨(mem_inter.mp xR).2,mem_biUnion.mpr ⟨E,e,(mem_inter.mp xR).1⟩⟩
    apply palette_congr; intro x hx; have know := ins hx
    simp only [D₀,mem_inter] at *
    tauto
  have cost := deleted_mixed_cost r hr A (fun E e => (uniformA E e).le) P X dX
  rw [baseobj] at cost
  have pay : poisson_leaf_core_objective r A P ≤ poisson_leaf_core_objective r (cut F K) D + (∑ E∈F,(r-(E∩K).card):ℕ)/(r:ℝ) :=
    cost.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast cc : (X.card:ℝ) ≤ ((∑ E∈F,(r-(E∩K).card):ℕ):ℝ)) (show (0:ℝ) ≤ r by positivity)))
  choose rep rep_mem using (fun i : I => ne i.val i.property)
  let back : W → V := Sum.elim id (fun v => rep v.1)
  have backrow (i : I) (x) (xx : x∈rows i) : back x ∈ i.val := by
    rcases mem_union.mp xx with b|a
    · obtain ⟨y,yb,rfl⟩ := mem_image.mp b; exact (mem_inter.mp yb).1
    · obtain ⟨j,_,rfl⟩ := mem_image.mp a; exact rep_mem i
  have dn (i : I) (dj : Disjoint i.val D) : Disjoint (rows i) P := by
    apply disjoint_left.mpr; intro y yr yp
    obtain ⟨x,xx,rfl⟩ := mem_image.mp yp; exact disjoint_left.mp dj (backrow i (f x) yr) (mem_inter.mp (mem_inter.mp xx).1).1
  let U := A.filter (fun E => Disjoint E P)
  have nz : ∀ E∈A,E.Nonempty := fun E e => card_pos.mp ((uniformA E e).symm ▸ hr)
  obtain ⟨Z,zh,zt⟩ := TransversalClone.hit_card U (fun E e => nz E (mem_filter.mp e).1)
  have rob (E) (e : E∈F.filter (fun R => Disjoint R D)) : ((Z.image back)∩E).Nonempty := by
    let i : I := ⟨E,(mem_filter.mp e).1⟩
    have er := zh (rows i) (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),dn i (mem_filter.mp e).2⟩)
    obtain ⟨x,xr⟩ := er; exact ⟨back x,mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp xr).1,backrow i x (mem_inter.mp xr).2⟩⟩
  have tau := (TransversalPad.tau_le rob).trans (card_image_le.trans_eq zt)
  have pal : P.card ≤ F.card*r := by
    rw [show P.card=D₀.card from card_image_of_injective _ fi]
    have sub : D₀ ⊆ F.biUnion (fun E => E∩K) := by
      intro x h; obtain ⟨E,e,xe⟩ := mem_biUnion.mp (mem_inter.mp h).2
      exact mem_biUnion.mpr ⟨E,e,mem_inter.mpr ⟨xe,(mem_inter.mp (mem_inter.mp h).1).2⟩⟩
    calc _ ≤ _ := card_le_card sub
         _ ≤ _ := card_biUnion_le
         _ ≤ ∑ _∈F,r := sum_le_sum room
         _ = _ := by simp
  let en := Fintype.equivFin W
  let G := A.image (fun E => E.image en)
  have image_dis (E : Finset W) : Disjoint (E.image en) (P.image en) ↔ Disjoint E P := by
    rw [disjoint_iff_inter_eq_empty,←image_inter _ _ en.injective,image_eq_empty,disjoint_iff_inter_eq_empty]
  have filtered : G.filter (fun E => Disjoint E (P.image en))=U.image (fun E => E.image en) := by
    ext E; simp only [G,U,mem_image,mem_filter]; constructor
    · rintro ⟨⟨R,e,rfl⟩,dj⟩; exact ⟨R,⟨e,(image_dis R).mp dj⟩,rfl⟩
    · rintro ⟨R,⟨e,dj⟩,rfl⟩; exact ⟨⟨R,e,rfl⟩,(image_dis R).mpr dj⟩
  refine ⟨_,G,P.image en,?_,(card_image_le.trans cardA),?_,?_,?_,?_⟩
  · intro E e; obtain ⟨R,rr,rfl⟩ := mem_image.mp e; rw [card_image_of_injective _ en.injective,uniformA R rr]
  · rw [card_image_of_injective _ en.injective,show P.card=D₀.card from card_image_of_injective _ fi]
    exact card_le_card (inter_subset_left.trans inter_subset_left)
  · rwa [card_image_of_injective _ en.injective]
  · rw [filtered,TransversalPad.tau_embed _ (fun E e => nz E (mem_filter.mp e).1) _ en.injective]; exact tau
  · exact (TransversalClone.poisson_embed r A P (P.image en) en en.injective (fun x => by simp)).le.trans pay
end TransversalSampling

open Finset
namespace TransversalSampling
open scoped Classical
open TransversalBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
def slack (b n : ℕ) := (b+1)^2*n^2
def target_mean (b n : ℕ) := (b+1)^3*n^3
def width (b n : ℕ) := target_mean b n+slack b n
theorem objective_range (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V) (hF : ∀ E∈F,E.card ≤ s) :
    0 ≤ poisson_leaf_core_objective s F D ∧ poisson_leaf_core_objective s F D ≤ 1 := by
  let q := 1-Real.exp (-(1/(s:ℝ)))
  have q0 : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have q1 : q ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  rw [poisson_all]
  constructor
  · rw [←const q D 0]
    exact mono q q0 q1 D (fun Q _ => (TransversalLeaf.bounded_weight s hs _ (leaf_residual_card_le s F D Q hF)).1)
  · exact (mono q q0 q1 D (f:=TransversalLeaf.value s F D) (g:=fun _ => 1) (fun Q _ => (TransversalLeaf.bounded_weight s hs _ (leaf_residual_card_le s F D Q hF)).2)).trans_eq (const q D 1)
theorem sample_at_width (n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (hF : ∀ E∈F,E.card=s) (large : width F.card n ≤ s) :
    let r := width F.card n
    ∃ K : Finset V, poisson_leaf_core_objective r (cut F K) D ≤ poisson_leaf_core_objective s F D + 2/(n:ℝ) ∧
      (∀ E∈F,(E∩K).card ≤ r) ∧ (∑ E∈F,(r-(E∩K).card):ℕ)/(r:ℝ) ≤ 2/(n:ℝ) := by
  classical
  let b := F.card
  let d := slack b n
  let t := target_mean b n
  let r := width b n
  let p : ℝ := t/s
  let w := poisson_leaf_core_objective s F D
  let g (K : Finset V) := poisson_leaf_core_objective r (cut F K) D
  have npos : 0<n := by omega
  have dN : 0<d := by dsimp [d,slack]; positivity
  have tN : 0<t := by dsimp [t,target_mean]; positivity
  have re : r=t+d := rfl
  have rs : r ≤ s := large
  have sR : (0:ℝ)<s := by exact_mod_cast hs
  have nR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have dR : (0:ℝ)<d := by exact_mod_cast dN
  have rR : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have tR : (0:ℝ)<t := by exact_mod_cast tN
  have p0 : 0 ≤ p := div_nonneg tR.le sR.le
  have p1 : p ≤ 1 := (div_le_one sR).mpr (by exact_mod_cast (by omega : t ≤ s))
  have ps : p*s=t := by dsimp [p]; field_simp
  have act : p*(1/(r:ℝ)) ≤ 1/s := by dsimp [p]; field_simp; exact_mod_cast (by omega : t ≤ r)
  have mark : p*(1-Real.exp (-(1/(r:ℝ)))) ≤ 1-Real.exp (-(1/(s:ℝ))) := by
    have lo := Real.one_sub_le_exp_neg (1/(r:ℝ))
    have hsExp := Real.add_one_le_exp (1/(s:ℝ))
    have hlow : 1/(s+1:ℝ) ≤ 1-Real.exp (-(1/(s:ℝ))) := by
      rw [Real.exp_neg]
      have pos := Real.exp_pos (1/(s:ℝ))
      field_simp
      have he := mul_le_mul_of_nonneg_right hsExp sR.le
      have h1 : (1/(s:ℝ)+1)*s=1+s := by field_simp
      rw [h1] at he
      linarith
    refine (mul_le_mul_of_nonneg_left (by linarith : 1-Real.exp (-(1/(r:ℝ))) ≤ 1/(r:ℝ)) p0).trans (le_trans ?_ hlow)
    dsimp [p]; field_simp
    have tr : t*(s+1) ≤ s*r := by nlinarith [Nat.mul_le_mul_left s (show t+1 ≤ r by omega),show t ≤ s by omega]
    exact_mod_cast tr
  have range_ := objective_range s hs F D (fun E he => (hF E he).le)
  have gw := mixed_sample r s hs p p0 p1 act mark F D (fun E he => (hF E he).le)
  have g0 (K) : 0 ≤ g K := by
    rw [show g K=poisson_leaf_core_objective r (cut F K) D from rfl,poisson_all]
    unfold avg
    apply sum_nonneg; intro Q _
    apply mul_nonneg
    · apply mul_nonneg
      · apply pow_nonneg; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · apply pow_nonneg; rw [sub_sub_cancel]; positivity
    · rw [TransversalLeaf.value,weight_eq]; apply sum_nonneg; intro T _; positivity
  have ratio : (b:ℝ)*t/d^2 ≤ 1/n := by
    apply (div_le_div_iff₀ (sq_pos_of_pos dR) nR).mpr
    dsimp only [d,t,slack,target_mean]; push_cast
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ (b+1:ℝ)^3 by positivity) (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)]
  have margin : w+(w+2/(n:ℝ))*((F.card:ℝ)*t/d^2)<w+2/(n:ℝ) := by
    have wl : 0 ≤ w := range_.1
    have wu : w ≤ 1 := range_.2
    have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have eb : (2:ℝ)/n<1 := (div_lt_one nR).mpr (by linarith)
    have h := mul_le_mul_of_nonneg_left ratio (show 0 ≤ w+2/(n:ℝ) by positivity)
    have less : (w+2/(n:ℝ))*(1/(n:ℝ))<2/(n:ℝ) := by
      rw [←div_eq_mul_one_div,div_lt_div_iff_of_pos_right nR]; linarith
    exact add_lt_add_of_le_of_lt le_rfl (h.trans_lt less)
  obtain ⟨K,wg,cl⟩ := select_good p t d w (2/(n:ℝ)) p0 p1 dR range_.1 (by positivity) F s hF ps g g0 gw margin
  have bounds (E) (e : E∈F) : (E∩K).card ≤ r ∧ r-(E∩K).card ≤ 2*d := by
    have c := cl E e; rw [inter_comm K E] at c
    have cabs := abs_le_of_sq_le_sq' c dR.le
    have cs : (E∩K).card ≤ t+d ∧ t ≤ (E∩K).card+d := by
      constructor
      · exact_mod_cast (show ((E∩K).card:ℝ) ≤ t+d by linarith only [cabs.2])
      · exact_mod_cast (show (t:ℝ) ≤ (E∩K).card+d by linarith only [cabs.1])
    omega
  refine ⟨K,wg,fun E e => (bounds E e).1,?_⟩
  have cost : (∑ E∈F,(r-(E∩K).card)) ≤ b*(2*d) := by
    calc _ ≤ ∑ _∈F,2*d := sum_le_sum (fun E e => (bounds E e).2)
         _ = _ := by simp [b]
  apply (div_le_div_iff₀ rR nR).mpr
  have final : b*(2*d)*n ≤ 2*r := by
    dsimp [r,width,d,slack,target_mean]; nlinarith only [Nat.zero_le ((b+1)^2*n^3),Nat.zero_le ((b+1)^2*n^2)]
  exact_mod_cast ((Nat.mul_le_mul_right n cost).trans final)
end TransversalSampling

open Finset
namespace TransversalSampling
open scoped Classical
open TransversalBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem core_compress (n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (hu : ∀ E∈F,E.card=s) :
    ∃ (N r : ℕ) (G : Finset (Finset (Fin N))) (P : Finset (Fin N)), 0 < r ∧ r ≤ width F.card n ∧
       (∀ E∈G,E.card=r) ∧ G.card ≤ F.card ∧ P.card ≤ F.card*r ∧
       finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ finset_transversal_number (G.filter (fun E => Disjoint E P)) ∧
       poisson_leaf_core_objective r G P ≤ poisson_leaf_core_objective s F D+4/(n:ℝ) := by
  classical
  have npos : 0<n := by omega
  have ne : ∀ E∈F,E.Nonempty := fun E e => card_pos.mp ((hu E e).symm ▸ hs)
  have nR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  by_cases sm : s ≤ width F.card n
  · obtain ⟨N,G,P,sz,card,_,pal,tau,pay⟩ := fill s hs F D univ ne (by intro E e; simp [hu E e])
    have same : cut F univ=F := by simp [cut]
    have z : ∑ E∈F,(s-(E∩univ).card)=0 := sum_eq_zero (fun E e => by simp [hu E e])
    rw [same,z,Nat.cast_zero,zero_div,add_zero] at pay
    exact ⟨N,s,G,P,hs,sm,sz,card,pal,tau,pay.trans (le_add_of_nonneg_right (by positivity))⟩
  · let r := width F.card n
    have rr : 0<r := by dsimp [r,width,target_mean,slack]; positivity
    obtain ⟨K,wt,good,low⟩ := sample_at_width n s hn hs F D hu (by omega)
    obtain ⟨N,G,P,sz,card,_,pal,tau,pay⟩ := fill r rr F D K ne good
    refine ⟨N,r,G,P,rr,le_rfl,sz,card,pal,tau,?_⟩
    change _ ≤ poisson_leaf_core_objective r (cut F K) D+_ at pay
    dsimp only [r] at pay ⊢
    simp only [div_eq_mul_inv] at wt low pay ⊢
    linarith only [wt,low,pay]
def core_limit (k n : ℕ) := 4*k+2*k*(k+1)*n
def copies (b n : ℕ) := (b+1)*n+2
theorem bounded_witness (k n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (A : Finset (Finset V))
    (hu : ∀ E∈A,E.card=s) (hk : A.card-finset_transversal_number A ≤ k) :
    let b := core_limit k n
    let rMax := copies b n * width b n
    ∃ (N r : ℕ) (G : Finset (Finset (Fin N))),0 < r ∧ r ≤ rMax ∧ (∀ R∈G,R.card=r) ∧
      G.card ≤ b+b*rMax ∧ G.card-finset_transversal_number G ≤ k ∧
      uniform_minimal_transversal_weight r G ≤ uniform_minimal_transversal_weight s A+7/(n:ℝ) := by
  classical
  let b := core_limit k n
  let l := copies b n
  have nR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have kR : (0:ℝ)<(k:ℝ)+1 := by positivity
  let η : ℝ := 1/(((k:ℝ)+1)*n)
  obtain ⟨F,fa,_,cost,tau,original⟩ := uniform_transversal_bounded_poisson_core_reduction A s k η hs (by dsimp [η]; positivity) hu hk
  let L := A\F
  let D := L.biUnion id
  have eq : F.filter (fun E => Disjoint E D)=F.filter (fun E => ∀ B∈L,Disjoint E B) := by
    ext E; simp only [D,mem_filter,Finset.disjoint_biUnion_right,id_eq]
  have cc : F.card ≤ b := by
    have bv : (b:ℝ)=4*k+2*k/η := by dsimp [b,core_limit,η]; push_cast; simp only [one_div,div_inv_eq_mul]; ring
    exact_mod_cast (cost.trans_eq bv.symm)
  have reg := card_sdiff_add_card_eq_card fa
  have df : F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ k := by
    rw [eq]; dsimp only [L]; omega
  have er : (k:ℝ)*η ≤ 1/n := by
    dsimp [η]; field_simp; linarith
  obtain ⟨M,t,C,P,t0,cap,sz,small,pal,lift,pay⟩ := core_compress n s hn hs F D (fun E e => hu _ (fa e))
  have wmax : width F.card n ≤ width b n := by dsimp [width,target_mean,slack]; gcongr
  have l2 : 2 ≤ l := by dsimp [l,copies]; omega
  have bl : b*n ≤ l := by dsimp [l,copies]; nlinarith
  have bl' : b ≤ l := by nlinarith [Nat.mul_le_mul_left b (show 1 ≤ n by omega)]
  obtain ⟨N,G,full,cr,exactD,err⟩ := TransversalRealization.finite_size t l t0 l2 C sz P (small.trans (cc.trans bl'))
  have tw : t ≤ width b n := cap.trans wmax
  have count : G.card ≤ b+b*(l*width b n) := by
    calc _ ≤ _ := cr
         _ ≤ b+l*(b*t) := Nat.add_le_add (small.trans cc) (Nat.mul_le_mul_left _ (pal.trans (Nat.mul_le_mul_right _ cc)))
         _ ≤ b+b*(l*width b n) := by rw [←Nat.mul_assoc, Nat.mul_comm l b, Nat.mul_assoc]; gcongr
  have realization_cost : 3*(P.card:ℝ)/(2*l*t^2) ≤ 2/(n:ℝ) := by
    have lp : (0:ℝ)<l := by exact_mod_cast (by omega : 0<l)
    have tp : (0:ℝ)<t := by exact_mod_cast t0
    apply (div_le_div_iff₀ (by positivity) nR).mpr
    have bn : P.card*n ≤ l*t := by
      calc _ ≤ (b*t)*n := Nat.mul_le_mul_right n (pal.trans (Nat.mul_le_mul_right t cc))
           _ = (b*n)*t := by ring
           _ ≤ l*t := Nat.mul_le_mul_right t bl
    have fin : 3*P.card*n ≤ 2*(2*l*t^2) := by nlinarith [Nat.mul_le_mul_left (l*t) (show 1 ≤ t by omega)]
    exact_mod_cast fin
  refine ⟨N,l*t,G,Nat.mul_pos (by omega) t0,Nat.mul_le_mul_left _ tw,full,count,?_,?_⟩
  · rw [exactD]; omega
  · have ex := (abs_le.mp err).2
    change poisson_leaf_core_objective s F D - (k:ℝ)*η ≤ _ at original
    simp only [div_eq_mul_inv] at ex realization_cost pay original er ⊢
    linarith only [ex,realization_cost,pay,original,er]
end TransversalSampling

open Finset
namespace TransversalSampling
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem compact_ground (r N : ℕ) (hr : 0 < r) (G : Finset (Finset V)) (hu : ∀ E∈G,E.card=r)
    (hn : G.card*r ≤ N) :
    ∃ F : Finset (Finset (Fin N)),(∀ E∈F,E.card=r) ∧ F.card=G.card ∧
      finset_transversal_number F=finset_transversal_number G ∧
      uniform_minimal_transversal_weight r F=uniform_minimal_transversal_weight r G := by
  classical
  let U := G.biUnion id
  let V' := {x // x ∈ U}
  let toV : V' → V := Subtype.val
  have inj : Function.Injective toV := Subtype.val_injective
  let lift (E : Finset V) := (univ : Finset V').filter (fun x => x.val∈E)
  let L := G.image lift
  have recover (E : Finset V) (e : E∈G) : (lift E).image toV=E := by
    ext x; constructor
    · intro hx; obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hz).2
    · intro hx
      let z : V' := ⟨x,mem_biUnion.mpr ⟨E,e,hx⟩⟩
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have orig : L.image (fun R => R.image toV)=G := by
    dsimp only [L]; rw [image_image]
    conv_rhs => rw [←(image_id : G.image id=G)]
    exact image_congr recover
  have lc : L.card=G.card := by rw [←orig,card_image_of_injective _ (image_injective inj)]
  have sz : ∀ E∈L,E.card=r := by
    intro E e; obtain ⟨K,k,rfl⟩ := mem_image.mp e
    rw [←card_image_of_injective _ inj,recover K k,hu K k]
  have ne : ∀ E∈L,E.Nonempty := fun E e => card_pos.mp ((sz E e).symm ▸ hr)
  have cap : Fintype.card V' ≤ N := by
    change Fintype.card ↥U ≤ N
    rw [Fintype.card_coe]
    exact (card_biUnion_le_card_mul G id r (fun E e => (hu E e).le)).trans hn
  let en := Fintype.equivFin V'
  let into : V' → Fin N := fun x => (en x).castLE cap
  have ei : Function.Injective into := fun x y e => en.injective (Fin.ext (congrArg (fun i : Fin N => i.val) e))
  refine ⟨L.image (fun E => E.image into),?_,?_,?_,?_⟩
  · intro R z; obtain ⟨E,e,rfl⟩ := mem_image.mp z; rw [card_image_of_injective _ ei,sz E e]
  · rw [card_image_of_injective _ (image_injective ei),lc]
  · rw [TransversalPad.tau_embed _ ne _ ei,←orig,TransversalPad.tau_embed _ ne _ inj]
  · rw [uniform_transversal_weight_injective_relabel _ _ _ ei,←orig,uniform_transversal_weight_injective_relabel _ _ _ inj]
def width_limit (k n : ℕ) := copies (core_limit k n) n * width (core_limit k n) n
def row_limit (k n : ℕ) := core_limit k n*(1+width_limit k n)
def ground_limit (k n : ℕ) := row_limit k n * width_limit k n
theorem finite_approx (k n s : ℕ) (hn : 3 ≤ n) (hs : 0 < s) (A : Finset (Finset V))
    (hu : ∀ E∈A,E.card=s) (hk : A.card-finset_transversal_number A ≤ k) :
    ∃ (r : ℕ) (F : Finset (Finset (Fin (ground_limit k n)))),0 < r ∧ r ≤ width_limit k n ∧
      (∀ E∈F,E.card=r) ∧ F.card ≤ row_limit k n ∧ F.card-finset_transversal_number F ≤ k ∧
      uniform_minimal_transversal_weight r F ≤ uniform_minimal_transversal_weight s A+7/(n:ℝ) := by
  obtain ⟨N,r,G,hr,hsize,sz,hcard,deficit,weight⟩ := bounded_witness k n s hn hs A hu hk
  have width_le : r ≤ width_limit k n := hsize
  have rows_le : G.card ≤ row_limit k n := by simpa [row_limit,width_limit,Nat.mul_add] using hcard
  obtain ⟨F,full,num,tau,pay⟩ := compact_ground r (ground_limit k n) hr G sz (Nat.mul_le_mul rows_le width_le)
  exact ⟨r,F,hr,width_le,full,by rwa [num],by rwa [num,tau],by rwa [pay]⟩
end TransversalSampling

open Finset
namespace TransversalSampling
def exact_weight {N : ℕ} (r : ℕ) (F : Finset (Finset (Fin N))) : ℚ :=
  ∑ T∈(univ.filter (fun T : Finset (Fin N) =>
    (∀ E∈F,(T∩E).Nonempty) ∧ ∀ U : Finset (Fin N), U ⊂ T → ¬ ∀ E∈F,(U∩E).Nonempty)),(1/(r:ℚ))^T.card
theorem exact_weight_cast {N : ℕ} (r : ℕ) (F : Finset (Finset (Fin N))) :
    (exact_weight r F:ℝ)=uniform_minimal_transversal_weight r F := by
  classical
  unfold exact_weight uniform_minimal_transversal_weight
  push_cast
  rfl
def acceptable {N : ℕ} (k b r : ℕ) (F : Finset (Finset (Fin N))) : Bool :=
  decide (0 < r ∧ (∀ E∈F,E.card=r) ∧ F.card ≤ b ∧
    ∀ T : Finset (Fin N), (∀ E∈F,(T∩E).Nonempty) → F.card ≤ k+T.card)
theorem acceptable_iff {N : ℕ} (k b r : ℕ) (F : Finset (Finset (Fin N))) :
    acceptable k b r F=true ↔ 0 < r ∧ (∀ E∈F,E.card=r) ∧ F.card ≤ b ∧ F.card-finset_transversal_number F ≤ k := by
  simp only [acceptable,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,sz,cap,all⟩
    obtain ⟨T,hit,t⟩ := TransversalClone.hit_card F (fun E e => card_pos.mp ((sz E e).symm ▸ hr))
    have h := all T hit
    exact ⟨hr,sz,cap,by omega⟩
  · rintro ⟨hr,sz,cap,df⟩; refine ⟨hr,sz,cap,?_⟩
    intro T ht; have z := TransversalPad.tau_le ht; omega
def row_families (N r b : ℕ) : Finset (Finset (Finset (Fin N))) :=
  (range (b+1)).biUnion (fun h => ((univ : Finset (Fin N)).powersetCard r).powersetCard h)
theorem row_families_mem {N r b : ℕ} (F : Finset (Finset (Fin N)))
    (sz : ∀ E∈F,E.card=r) (cap : F.card ≤ b) : F∈row_families N r b :=
  mem_biUnion.mpr ⟨F.card,mem_range.mpr (by omega),mem_powersetCard.mpr
    ⟨fun E e => mem_powersetCard.mpr ⟨subset_univ _,sz E e⟩,rfl⟩⟩
def finite_values (k n : ℕ) : Finset ℚ :=
  (range (width_limit k n+1)).biUnion (fun r =>
    ((row_families (ground_limit k n) r (row_limit k n)).filter (fun F => acceptable k (row_limit k n) r F)).image (exact_weight r))
def approx_value (k n : ℕ) : ℚ :=
  (insert 1 (finite_values k n)).min' (insert_nonempty ..)
def feasible_values (k : ℕ) : Set ℝ :=
  { x | ∃ (N r : ℕ) (F : Finset (Finset (Fin N))),0 < r ∧ (∀ E∈F,E.card=r) ∧
    F.card-finset_transversal_number F ≤ k ∧ uniform_minimal_transversal_weight r F=x }
noncomputable def extremal_weight (k : ℕ) := sInf (feasible_values k)
theorem exact_interval (k n : ℕ) (hn : 3 ≤ n) :
    (approx_value k n:ℝ)-7/(n:ℝ) ≤ extremal_weight k ∧ extremal_weight k ≤ (approx_value k n:ℝ) := by
  classical
  have one : (1:ℝ)∈feasible_values k := by
    refine ⟨0,1,∅,by decide,by simp,by simp,?_⟩
    exact TransversalBernoulli.empty_weight 1
  have zero : BddBelow (feasible_values k) := by
    refine ⟨0,?_⟩; intro x hx
    obtain ⟨N,r,F,_,_,_,rfl⟩ := hx
    rw [TransversalBernoulli.weight_eq]; exact sum_nonneg (fun _ _ => by positivity)
  constructor
  · apply le_csInf ⟨1,one⟩
    intro x hx
    obtain ⟨N,s,A,hs,sz,df,rfl⟩ := hx
    obtain ⟨r,F,hr,width,reg,small,defi,err⟩ := finite_approx k n s hn hs A sz df
    have mem : exact_weight r F∈finite_values k n := by
      apply mem_biUnion.mpr; refine ⟨r,mem_range.mpr (by omega),mem_image.mpr ⟨F,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨row_families_mem F reg small,(acceptable_iff ..).mpr ⟨hr,reg,small,defi⟩⟩
    have le_ : approx_value k n ≤ exact_weight r F := min'_le _ _ (mem_insert_of_mem mem)
    have rr : (approx_value k n:ℝ) ≤ (exact_weight r F:ℝ) := by exact_mod_cast le_
    rw [exact_weight_cast] at rr; linarith
  · apply csInf_le zero
    have mem := min'_mem (insert 1 (finite_values k n)) (insert_nonempty ..)
    change approx_value k n ∈ insert 1 (finite_values k n) at mem
    rcases mem_insert.mp mem with eq|real
    · simpa [eq] using one
    · obtain ⟨r,_,hh⟩ := mem_biUnion.mp real
      obtain ⟨F,h,e⟩ := mem_image.mp hh
      obtain ⟨hr,sz,_,df⟩ := (acceptable_iff ..).mp (mem_filter.mp h).2
      refine ⟨_,r,F,hr,sz,df,?_⟩
      rw [←exact_weight_cast,←e]
end TransversalSampling

open TransversalBernoulli TransversalSampling Finset in
open scoped Classical in
theorem uniform_transversal_fixed_deficit_rational_interval (k n : ℕ) (hn : 3 ≤ n) :
    (approx_value k n:ℝ)-7/(n:ℝ) ≤ extremal_weight k ∧ extremal_weight k ≤ (approx_value k n:ℝ) := by
  exact exact_interval k n hn
