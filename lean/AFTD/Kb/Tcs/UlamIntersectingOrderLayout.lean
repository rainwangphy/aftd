import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSupportClique
import AFTD.Kb.Tcs.UlamGlueTriples
import AFTD.Kb.Tcs.UlamLiftedLayoutLoss
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLayoutProgram
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLayoutRigidity

/-!
# ulam_intersecting_order_layout

Topic: combinatorics   Node: 3d1c4640b0cd

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let n=d+t with t≥3. Let F be a family of words on Fin n. Let A be a nonempty finite collection of pools of t+1 labels, with p assigning a word on Fin n to each pool. Suppose every S,T in A satisfy t ≤ (S ∩ T).card and UBound.Same (p S) (p T) (S ∩ T). For every a in F suppose some S in A satisfies UBound.Same a (p S) S. Then there are a pool R of size t and a subfamily G of F with both properties. For every a,b in G, if UBound.pos a i equals UBound.pos b i for all i outside R then a=b. Also (t+1)*F.card ≤ t*n.descFactorial d + G.card.
-/

set_option maxHeartbeats 1000000
open UBound Finset
namespace ULocalOrder
variable {n t : ℕ}

lemma triples (V : Pool n) (A : Finset (Pool n)) (vp : V.card = t+2)
    (sub : ∀ S ∈ A, S ⊆ V) (st : ∀ S ∈ A, S.card = t+1) (many : 4 ≤ A.card) :
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∃ S ∈ A, x ∈ S ∧ y ∈ S ∧ z ∈ S := by
  intro x hx y hy z hz
  by_contra none
  have spread : A ⊆ {V.erase x,V.erase y,V.erase z} := by
    intro S hs
    have eq (w) (hw : w ∈ V) (nw : w ∉ S) : S = V.erase w := by
      refine eq_of_subset_of_card_le (fun v hv => mem_erase.mpr ⟨fun e => nw (e ▸ hv),
        sub S hs hv⟩) ?_
      rw [card_erase_of_mem hw,vp,st S hs]; omega
    rw [mem_insert,mem_insert,mem_singleton]
    by_cases a : x ∈ S
    · by_cases b : y ∈ S
      · exact Or.inr (Or.inr (eq _ hz (fun c => none ⟨S,hs,a,b,c⟩)))
      exact Or.inr (Or.inl (eq _ hy b))
    exact Or.inl (eq _ hx a)
  have one := (card_le_card spread).trans (card_insert_le _ _)
  have two := card_insert_le (V.erase y) {V.erase z}
  rw [card_singleton] at two
  omega
end ULocalOrder

theorem ulam_intersecting_order_layout {n t d : ℕ} (ht : 3 ≤ t) (dn : n = d+t)
    (F : Fam n) (A : Finset (Pool n)) (p : Pool n → Word n) (ne : A.Nonempty)
    (st : ∀ S ∈ A, S.card = t+1)
    (meet : ∀ S ∈ A, ∀ T ∈ A, t ≤ (S ∩ T).card)
    (agree : ∀ S ∈ A, ∀ T ∈ A, Same (p S) (p T) (S ∩ T))
    (cov : ∀ a ∈ F, ∃ S ∈ A, Same a (p S) S) :
    ∃ (R : Pool n) (G : Fam n), R.card = t ∧ G ⊆ F ∧
      (∀ a ∈ G, ∀ b ∈ G, (∀ i ∉ R, pos a i = pos b i) → a = b) ∧
      (t+1)*F.card ≤ t*n.descFactorial d + G.card := by
  classical
  rcases ulam_support_clique A ne st meet with ⟨R,rt,sub⟩|⟨V,vt,sub⟩
  · have inj (a) (af : a ∈ F) (b) (bf : b ∈ F) (eq : ∀ i ∉ R, pos a i = pos b i) :
        a = b := by
      obtain ⟨S,sa,as'⟩ := cov _ af
      obtain ⟨T,ta,bt⟩ := cov _ bf
      have same := ((as'.mono (sub _ sa)).trans
        ((agree _ sa _ ta).mono (subset_inter (sub _ sa) (sub _ ta)))).trans
          (bt.symm.mono (sub _ ta))
      exact fill a b (univ \ R) (by simpa using same)
        (fun i hi => eq i (mem_sdiff.mp hi).2)
    have rd : (univ \ R).card = d := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,rt]
      omega
    have lim := (UAllMarks.cover R rd F inj).1
    refine ⟨R,F,rt,Subset.refl _,inj,?_⟩
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left t lim) _
  have vn : V.card ≤ n := by simpa using card_le_univ V
  by_cases many : 4 ≤ A.card
  · obtain ⟨w,good⟩ := ulam_glue_triples V A p (ULocalOrder.triples V A vt sub st many) agree
    have rd : (univ \ V).card + 2 = d := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    refine ulam_lifted_layout_loss dn ht F F (univ \ V) w rd (Subset.refl _) ?_ (by simp)
    intro a af
    obtain ⟨S,hs,as'⟩ := cov _ af
    have co := good S hs
    rw [inter_eq_left.mpr (sub _ hs)] at co
    have e : Same a w (V \ (V \ S)) := by
      rw [Finset.sdiff_sdiff_eq_self (sub S hs)]
      exact as'.trans co.symm
    have lim := dist_le e
    rw [card_sdiff_of_subset (sub S hs),st S hs,vt] at lim
    rw [show univ \ (univ \ V) = V by ext; simp]
    exact lim.trans (by omega)
  let D (S : Pool n) := cylinder (p S) (univ \ S)
  have below : F ⊆ A.biUnion D := by
    intro a af
    obtain ⟨S,hs,as'⟩ := cov _ af
    exact mem_biUnion.mpr ⟨S,hs,mem_cylinder.mpr (by simpa using as')⟩
  have limit : F.card ≤ t*n.descFactorial (d-1) := by
    calc
      F.card ≤ ∑ S ∈ A, (D S).card := (card_le_card below).trans card_biUnion_le
      _ = ∑ _ ∈ A, n.descFactorial (d-1) := by
        refine sum_congr rfl (fun S hs => ?_)
        rw [show D S = cylinder (p S) (univ \ S) from rfl,card_cylinder,
          card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st _ hs,
          show n-(t+1) = d-1 by omega]
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨R,_,rt⟩ := exists_subset_card_eq (show t ≤ V.card by omega)
  refine ⟨R,∅,rt,empty_subset _,by simp,?_⟩
  have prod : n.descFactorial d = (t+1)*n.descFactorial (d-1) := by
    conv => lhs; rw [show d = (d-1)+1 by omega,Nat.descFactorial_succ]
    rw [show n-(d-1) = t+1 by omega]
  rw [prod,card_empty,Nat.add_zero,mul_left_comm t]
  exact Nat.mul_le_mul_left _ limit
