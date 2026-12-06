import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalDisjointPrivatePaddingDeficit
import AFTD.Kb.Tcs.TransversalPoissonCoreCloneInvariance
import AFTD.Kb.Tcs.DisjointLeavesPoissonCoreTwoSidedError
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.LeafError
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.Tau

/-!
# uniform_transversal_quantitative_poisson_core_realization

Topic: combinatorics   Node: ec629d8576a8

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For every full uniform core, palette D, and n≥max(2,number of core rows), a finite ns-uniform family has exactly the core row count minus the unexposed transversal number as its deficit; its weight differs from the marked objective by at most 3|D|/(2ns²).
-/

open Finset
namespace TransversalRealization
open scoped Classical
open TransversalClone TransversalPad
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem finite_size (s n : ℕ) (hs : 0 < s) (hn : 2≤n) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s)
    (D : Finset V) (large : F.card≤n) :
    ∃ (N : ℕ) (G : Finset (Finset (Fin N))), (∀ R∈G,R.card=n*s) ∧
      G.card ≤ F.card+n*D.card ∧
      G.card-finset_transversal_number G=F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ∧
      |uniform_minimal_transversal_weight (n*s) G-poisson_leaf_core_objective s F D| ≤ 3*(D.card:ℝ)/(2*n*s^2) := by
  classical
  let r := n*s
  have rn : 2≤r := by dsimp [r]; nlinarith
  let j : Fin r := ⟨0,by omega⟩
  let C := row n D
  let A := F.image (row n)
  let P := A.image (fun E => E.image (put j))
  let L := C.image (leaf r)
  let H := P ∪ L
  have szA : ∀ E∈A,E.card=r := by
    intro E he; obtain ⟨R,rr,rfl⟩ := mem_image.mp he
    simp [row,hF _ rr,r,Nat.mul_comm]
  have szP : ∀ E∈P,E.card=r := by
    intro E he; obtain ⟨R,rr,rfl⟩ := mem_image.mp he; rw [card_image_of_injective _ (put_inj j),szA _ rr]
  have szL : ∀ E∈L,E.card=r := by intro E he; obtain ⟨x,_,rfl⟩ := mem_image.mp he; simp [leaf]
  have szH : ∀ E∈H,E.card=r := by intro E he; exact (mem_union.mp he).elim (szP E) (szL E)
  have neA : ∀ E∈A,E.Nonempty := by intro E e; exact card_pos.mp (by rw [szA E e]; omega)
  have ca : A.card=F.card := card_image_of_injective _ (inj n (by omega))
  have cd : C.card=D.card*n := by simp [C,row]
  have pure : A.filter (fun E => Disjoint E C)=(F.filter (fun E => Disjoint E D)).image (row n) := by
    have e (R : Finset V) : Disjoint (row n R) C ↔ Disjoint R D := by
      simp only [disjoint_left]; constructor
      · intro d x xr xd
        exact d (a:=(x,(⟨0,by omega⟩ : Fin n))) (mem_product.mpr ⟨xr,mem_univ _⟩) (mem_product.mpr ⟨xd,mem_univ _⟩)
      · intro d x xr xd; exact d (mem_product.mp xr).1 (mem_product.mp xd).1
    ext R; simp only [A,mem_filter,mem_image]; constructor
    · rintro ⟨⟨E,ee,rfl⟩,dis⟩; exact ⟨E,⟨ee,(e E).mp dis⟩,rfl⟩
    · rintro ⟨E,⟨ee,dis⟩,rfl⟩; exact ⟨⟨E,ee,rfl⟩,(e E).mpr dis⟩
  have rich : ∀ E∈A,¬Disjoint E C → A.card ≤ (E∩C).card := by
    intro E he d; obtain ⟨R,rr,rfl⟩ := mem_image.mp he
    obtain ⟨x,xr,xd⟩ := not_disjoint_iff.mp d
    have sub : ({x.1} ×ˢ (univ : Finset (Fin n))) ⊆ row n R ∩ C := by
      intro y hy; obtain ⟨yx,_⟩ := mem_product.mp hy
      have eq : y.1=x.1 := mem_singleton.mp yx
      exact mem_inter.mpr ⟨mem_product.mpr ⟨eq ▸ (mem_product.mp xr).1,mem_univ _⟩,mem_product.mpr ⟨eq ▸ (mem_product.mp xd).1,mem_univ _⟩⟩
    have z := card_le_card sub; simp only [card_product,card_singleton,card_univ,Fintype.card_fin,one_mul] at z
    exact ca.le.trans (large.trans z)
  have count := counts j A C neA rich rn
  change H.card-finset_transversal_number H=A.card-finset_transversal_number (A.filter _) at count
  have nn : ∀ E∈F.filter (fun E => Disjoint E D),E.Nonempty := fun E e => card_pos.mp ((hF E (mem_filter.mp e).1).symm ▸ hs)
  rw [ca,pure,tau n (by omega) _ nn] at count
  have clos := TransversalLeaf.two_sided r (by omega) P L (fun E e => (szP _ e).le) szL (leaf_dis r C)
  have object : poisson_leaf_core_objective r P (L.biUnion id) = poisson_leaf_core_objective s F D := by
    change poisson_leaf_core_objective r P ((C.image (leaf r)).biUnion id)=_
    rw [leaf_union]
    have emb := poisson_embed r A C (C ×ˢ (univ : Finset (Fin r))) (put j) (put_inj j) (by intro x; simp [put])
    exact emb.trans (poisson_clone n s (by omega) F D)
  rw [object] at clos
  let en := Fintype.equivFin ((V×Fin n)×Fin r)
  let G := H.image (fun E => E.image en)
  refine ⟨_,G,?_,?_,?_,?_⟩
  · intro R z; obtain ⟨E,e,rfl⟩ := mem_image.mp z; rw [card_image_of_injective _ en.injective,szH _ e]
  · calc G.card ≤ H.card := card_image_le
         _ ≤ P.card+L.card := card_union_le .. 
         _ ≤ A.card+C.card := Nat.add_le_add card_image_le card_image_le
         _ = _ := by rw [ca,cd,Nat.mul_comm D.card n]
  · change (H.image (fun E => E.image en)).card -finset_transversal_number (H.image (fun E => E.image en))=_
    rw [card_image_of_injective _ (image_injective en.injective),tau_embed H (by intro E e; exact card_pos.mp (by rw [szH E e]; omega)) en en.injective]; exact count
  · change |uniform_minimal_transversal_weight r (H.image (fun E => E.image en)) - _| ≤ _
    rw [uniform_transversal_weight_injective_relabel r H en en.injective]
    refine clos.trans ((mul_le_mul_of_nonneg_left (error_bound j A C) (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
    rw [cd]; dsimp only [r]; push_cast
    have nz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have sz : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
    field_simp <;> ring
theorem finite (s n : ℕ) (hs : 0 < s) (hn : 2≤n) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s)
    (D : Finset V) (large : F.card≤n) :
    ∃ (N : ℕ) (G : Finset (Finset (Fin N))), (∀ R∈G,R.card=n*s) ∧
      G.card-finset_transversal_number G=F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ∧
      |uniform_minimal_transversal_weight (n*s) G-poisson_leaf_core_objective s F D| ≤ 3*(D.card:ℝ)/(2*n*s^2) := by
  obtain ⟨N,G,sz,_,df,err⟩ := finite_size s n hs hn F hF D large
  exact ⟨N,G,sz,df,err⟩
theorem realization (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s)
    (D : Finset V) (ε : ℝ) (he : 0<ε) :
    ∃ (N r : ℕ) (G : Finset (Finset (Fin N))), 0 < r ∧ (∀ E∈G,E.card=r) ∧
      G.card - finset_transversal_number G = F.card - finset_transversal_number (F.filter (fun E => Disjoint E D)) ∧
      |uniform_minimal_transversal_weight r G - poisson_leaf_core_objective s F D| < ε := by
  obtain ⟨k,kk⟩ := exists_nat_gt (3*(D.card:ℝ)/ε)
  let n := k+F.card+2
  have nn : 2≤n := by dsimp [n]; omega
  obtain ⟨N,G,sz,df,cl⟩ := finite s n hs nn F hF D (by dsimp [n]; omega)
  refine ⟨N,n*s,G,by positivity,sz,df,cl.trans_lt ?_⟩
  have sn : (1:ℝ) ≤ s := by exact_mod_cast hs
  have cn : (k:ℝ)<n := by exact_mod_cast (show k<n by dsimp [n]; omega)
  have n0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hi : 3*(D.card:ℝ)<ε*n := by have h := (div_lt_iff₀ he).mp (kk.trans cn); linarith
  apply (div_lt_iff₀ (by positivity)).mpr
  have e : (n:ℝ)≤2*n*s^2 := by nlinarith [sq_nonneg ((s:ℝ)-1),mul_nonneg n0.le (show 0≤(s:ℝ)^2-1 by nlinarith)]
  exact hi.trans_le (mul_le_mul_of_nonneg_left e he.le)
end TransversalRealization

open TransversalRealization Finset in
open scoped Classical in
theorem uniform_transversal_quantitative_poisson_core_realization {V : Type*} [Fintype V] [DecidableEq V] (s n : ℕ) (hs : 0 < s) (hn : 2≤n) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s)
    (D : Finset V) (large : F.card≤n) :
    ∃ (N : ℕ) (G : Finset (Finset (Fin N))), (∀ R∈G,R.card=n*s) ∧
      G.card-finset_transversal_number G=F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ∧
      |uniform_minimal_transversal_weight (n*s) G-poisson_leaf_core_objective s F D| ≤ 3*(D.card:ℝ)/(2*n*s^2) := by
  exact TransversalRealization.finite s n hs hn F hF D large
