import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeFiniteReduction
import AFTD.Kb.Tcs.UlamThreeFiniteTest
import AFTD.Kb.Tcs.UlamTwoOrderReduction
import AFTD.Kb.Tcs.UlamGrowingAnticode
import AFTD.Kb.Tcs.UlamPolynomialAnticode
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_finite_program

Topic: combinatorics   Node: b983aeb7f753

Provenance: helper lemma. IN-3898, OP-4544. For ulam_anticode_conjecture, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Extends ulam_three_finite_reduction, using the t=3 rigidity in ulam_three_finite_test, ulam_growing_anticode and the attainment proof of ulam_polynomial_anticode. See state/campaigns/ulam_anticode_conjecture/general.md and bounded.md.

There exist T and k₀ such that the following gives sharp size, attainment and the stated uniqueness for each positive n and d at most n. Write t=n−d. Only if 3≤t<T do we require any hypotheses. At this t take m≥t and an integer k. Assume bounded coverage UTest.Holds t m k with error n!/k on every alphabet n≥m, and the finite stability test UTest.Check t m k on m labels at shortfall and error m!/k. If t=3 we require k>k₀. Alternatively for any t in the range require cross-extension expansion UTest.Thin t t (t!+1) M with 2 t! M<k. The coverage and expansion hypotheses themselves are uniform statements in the alphabet size and are not established in this result.
-/

set_option maxHeartbeats 1500000
namespace UTest
open UBound Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

def Thin (s t k M : ℕ) : Prop :=
  ∀ n : ℕ, s ≤ n → ∀ S : Pool n, S.card = s →
    ∀ a b : Word n, s < UBound.dist a b S + t →
    ∀ A B : Fam n, (∀ f ∈ A, Same f a S) → (∀ g ∈ B, Same g b S) →
    (∀ f ∈ A, ∀ g ∈ B, t ≤ ulam_lcs n f g) →
    M*(n.descFactorial (n-s) - A.card) < n.descFactorial (n-s) →
    k*B.card ≤ n.descFactorial (n-s) - A.card

def Holds (t m k : ℕ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∀ F : Fam n, Anti F (n-t) →
    ∃ (S : Pool n) (G : Fam n), S.card = m ∧ G ⊆ F ∧
      (∀ f ∈ G, ∀ g ∈ G, UBound.dist f g S + t ≤ S.card) ∧
      k*(F.card-G.card) ≤ n.factorial

def Close (t : ℕ) (F : Fam n) (k d : ℕ) : Prop :=
  ∃ (V : Pool n) (b : Word n) (G : Fam n), V.card = t ∧ G ⊆ F ∧
    (∀ g ∈ G, Same g b V) ∧ k*(F.card-G.card) ≤ d*n.factorial

def Check (t m k : ℕ) : Prop :=
  ∀ A : Fam m, Anti A (m-t) →
    k*m.descFactorial (m-t) ≤ k*A.card + m.factorial → Close t A k 1

def Rigid (t k : ℕ) : Prop :=
  ∀ n : ℕ, t ≤ n → ∀ F : Fam n, Anti F (n-t) →
    n.descFactorial (n-t) ≤ F.card → Close t F k 2 →
    ∃ (Q : Pool n) (v : Word n), Q.card = n-t ∧ F = cylinder v Q

lemma small {n d : ℕ} (_hn : 1 ≤ n) (hd : d ≤ n) (h : n-d ≤ 2)
    (F : Fam n) (hf : Anti F d) : F.card ≤ n.descFactorial d := by
  have fac := Nat.factorial_mul_descFactorial hd
  by_cases ht : n-d = 2
  · have dis : Disjoint F (F.image (@UWinding.reverse n)) := by
      refine disjoint_left.mpr ?_
      intro z hz him
      obtain ⟨w, hw, rfl⟩ := mem_image.mp him
      have bd := UBound.dist_of_lcs (hf w hw _ hz)
      obtain ⟨U, sub, size, agree⟩ := UBound.deletion w (UWinding.reverse w) univ
      have one : (univ \ U).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro x hx y hy
        by_contra hxy
        have e := agree x hx y hy
        change w.symm x < w.symm y ↔ (w.symm x).rev < (w.symm y).rev at e
        rw [Fin.rev_lt_rev] at e
        rcases lt_or_gt_of_ne (w.symm.injective.ne hxy) with lt | gt
        · exact (not_lt_of_ge lt.le) (e.mp lt)
        · exact (not_lt_of_ge gt.le) (e.mpr gt)
      rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin] at one
      omega
    have inv : Function.Involutive (@UWinding.reverse n) := UWinding.rev_rev
    have bound := card_le_univ (F ∪ F.image (@UWinding.reverse n))
    rw [card_union_of_disjoint dis, card_image_of_injective _ inv.injective] at bound
    simp only [Word, Fintype.card_perm, Fintype.card_fin] at bound
    rw [ht, show (2 : ℕ).factorial = 2 by decide] at fac
    omega
  have unit : (n-d).factorial = 1 := by
    rcases (show n-d = 0 ∨ n-d = 1 by omega) with eq | eq <;> rw [eq] <;> decide
  rw [unit, one_mul] at fac
  rw [fac]
  simpa only [Word, Fintype.card_perm, Fintype.card_fin] using card_le_univ F
private lemma carry_fact {a b : ℕ} (ab : a ≤ b) :
    a.factorial * b.descFactorial (b-a) = b.factorial := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le b a)
  rwa [show b-(b-a) = a by omega] at h

lemma carry {t m k : ℕ} (hm : t ≤ m) (cover : Holds t m k) (test : Check t m k)
    (mn : m ≤ n) (F : Fam n) (anti : Anti F (n-t))
    (big : n.descFactorial (n-t) ≤ F.card) : Close t F k 2 := by
  obtain ⟨S,G,sm,gf,ga,small⟩ := cover n mn F anti
  obtain ⟨u,e,_,rel,metric,cap,onto⟩ := ULocal.project S sm
  let A := G.image u
  let M := n.descFactorial (n-m)
  have posM : 0 < M := Nat.descFactorial_pos.mpr (Nat.sub_le n m)
  have total : M*m.factorial = n.factorial :=
    (Nat.mul_comm M m.factorial).trans (carry_fact mn)
  have mult : n.descFactorial (n-t) = M*m.descFactorial (m-t) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
    rw [carry_fact (hm.trans mn), Nat.mul_left_comm, carry_fact hm, total]
  have ant : Anti A (m-t) := by
    intro a ha b hb
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
    have h := metric f g
    rw [dist_univ] at h
    have d := ga f hf g hg
    omega
  have bound : k*m.descFactorial (m-t) ≤ k*A.card + m.factorial := by
    have count : G.card ≤ M*A.card := cap G G (Subset.refl _)
    apply Nat.le_of_mul_le_mul_left _ posM
    calc
      M*(k*m.descFactorial (m-t)) = k*n.descFactorial (n-t) := by
        rw [mult, Nat.mul_left_comm]
      _ ≤ k*F.card := Nat.mul_le_mul_left k big
      _ = k*G.card + k*(F.card-G.card) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (card_le_card gf)]
      _ ≤ k*(M*A.card) + n.factorial :=
        Nat.add_le_add (Nat.mul_le_mul_left k count) small
      _ = M*(k*A.card + m.factorial) := by rw [← total]; ring
  obtain ⟨V,v,T,vt,ta,ord,loss⟩ := test A ant bound
  obtain ⟨b,hb⟩ := onto v
  let H := G.filter fun g => u g ∈ T
  have hg : H ⊆ G := filter_subset _ _
  refine ⟨V.image e,b,H,?_,hg.trans gf,?_,?_⟩
  · rw [card_image_of_injective _ e.injective, vt]
  · intro g h
    apply (rel g b V).mp
    rw [hb]
    exact ord _ (mem_filter.mp h).2
  · have sub : (G \ H).image u ⊆ A \ T := by
      intro y hy
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hy
      obtain ⟨gin,gout⟩ := mem_sdiff.mp hg'
      exact mem_sdiff.mpr ⟨mem_image_of_mem u gin,
        fun h => gout (mem_filter.mpr ⟨gin,h⟩)⟩
    have count : (G \ H).card ≤ M*(A \ T).card :=
      (cap (G \ H) (G \ H) (Subset.refl _)).trans
        (Nat.mul_le_mul_left M (card_le_card sub))
    rw [card_sdiff_of_subset hg, card_sdiff_of_subset ta] at count
    rw [one_mul] at loss
    have tail : k*(G.card-H.card) ≤ n.factorial := by
      calc
        _ ≤ k*(M*(A.card-T.card)) := Nat.mul_le_mul_left k count
        _ = M*(k*(A.card-T.card)) := Nat.mul_left_comm _ _ _
        _ ≤ M*m.factorial := Nat.mul_le_mul_left M loss
        _ = n.factorial := total
    have cut : F.card-H.card = (F.card-G.card) + (G.card-H.card) := by
      have h₁ := card_le_card hg
      have h₂ := card_le_card gf
      omega
    rw [cut, Nat.mul_add, two_mul]
    exact Nat.add_le_add small tail

lemma covered {t m k : ℕ} (ht : 3 ≤ t) (hm : t ≤ m) (cover : Holds t m k)
    (test : Check t m k) (rig : Rigid t k) :
    ∀ n : ℕ, t ≤ n → ∀ F : Fam n, Anti F (n-t) →
      n.descFactorial (n-t) ≤ F.card →
      ∃ (Q : Pool n) (v : Word n), Q.card = n-t ∧ F = cylinder v Q := by
  refine ulam_two_order_reduction (t := t) ht ?_
  intro j
  let N := max m j
  have mn : m ≤ N := le_max_left _ _
  have hn : t ≤ N := hm.trans mn
  refine ⟨N, le_max_right _ _, ?_⟩
  intro F anti big
  obtain ⟨Q, v, hQ, hF⟩ := rig N hn F anti big (carry hm cover test mn F anti big)
  refine ⟨univ \ Q, v, v, F, ?_, Subset.refl _, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hQ]
    omega
  · intro f hf
    rw [hF] at hf
    exact Or.inl (mem_cylinder.mp hf)
  · simp

lemma utest_rigid {t k M : ℕ} (thin : Thin t t (t.factorial+1) M)
    (high : 2 * t.factorial * M < k) : Rigid t k := by
  intro n tn F anti big near
  obtain ⟨V,b,G,vt,gf,same,fee⟩ := near
  let Q : Pool n := univ \ V
  have qs : Q.card = n-t := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, vt]
  let C := cylinder b Q
  let D := n.descFactorial (n-t)
  have cs : C.card = D := by
    unfold C D
    rw [card_cylinder, qs]
  have mem (f : Word n) : f ∈ C ↔ Same f b V := by
    simpa [Q] using (mem_cylinder (a := f) (b := b) (Q := Q))
  let A := F ∩ C
  let O := F \ A
  have af : A ⊆ F := inter_subset_left
  have ga : G ⊆ A := fun f hf => mem_inter.mpr ⟨gf hf, (mem f).mpr (same f hf)⟩
  have os : O.card = F.card - A.card := card_sdiff_of_subset af
  have hd : D ≤ F.card := big
  have holes : D - A.card ≤ O.card := by rw [os]; exact Nat.sub_le_sub_right hd _
  have fact : t.factorial * D = n.factorial := by
    have e := Nat.factorial_mul_descFactorial (Nat.sub_le n t)
    rwa [show n-(n-t) = t by omega] at e
  have small : M * (D - A.card) < D := by
    rcases Nat.eq_zero_or_pos (D - A.card) with z | p
    · rw [z, mul_zero]
      exact Nat.descFactorial_pos.mpr (Nat.sub_le n t)
    have miss : D - A.card ≤ F.card - G.card := by
      have := card_le_card ga
      omega
    have hi := Nat.mul_lt_mul_of_pos_right high p
    by_contra! bad
    apply hi.not_ge
    calc
      k * (D - A.card) ≤ 2 * n.factorial := (Nat.mul_le_mul_left k miss).trans fee
      _ = 2 * t.factorial * D := by rw [mul_assoc, fact]
      _ ≤ 2 * t.factorial * (M * (D - A.card)) := Nat.mul_le_mul_left _ bad
      _ = 2 * t.factorial * M * (D - A.card) := (mul_assoc _ _ _).symm
  obtain ⟨u,e,inside,rel,_,_,_⟩ := ULocal.project V vt
  have full : univ.image e = V := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin, vt]
  let B (z : Word t) := O.filter fun g => u g = z
  have bound (z : Word t) (hz : z ∈ O.image u) :
      (t.factorial+1) * (B z).card ≤ D - A.card := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨wf,wa⟩ := mem_sdiff.mp hw
    have bad : t < UBound.dist b w V + t := by
      by_contra! le
      obtain ⟨L,_,ls,ord⟩ := deletion b w V
      have empty : L = ∅ := card_eq_zero.mp (by omega)
      rw [empty, sdiff_empty] at ord
      exact wa (mem_inter.mpr ⟨wf, (mem w).mpr ord.symm⟩)
    refine thin n tn V vt b w bad A (B (u w)) ?_ ?_ ?_ small
    · exact fun f hf => (mem f).mp (mem_inter.mp hf).2
    · intro g hg
      have eq : u g = u w := (mem_filter.mp hg).2
      have sm : Same (u g) (u w) univ := by rw [eq]; exact Same.refl _ _
      have hs := (rel g w univ).mp sm
      rwa [full] at hs
    · intro f hf g hg
      have co := anti f (af hf) g (mem_sdiff.mp (mem_filter.mp hg).1).1
      omega
  have total : (∑ z ∈ O.image u, (B z).card) = O.card := by
    have cov : ∀ x ∈ O, u x ∈ O.image u := fun _ hx => mem_image_of_mem u hx
    exact (sum_card_fiberwise_eq_card_filter O (O.image u) u).trans
      (congrArg card (filter_true_of_mem cov))
  have num : (O.image u).card ≤ t.factorial := by
    simpa only [Word, Fintype.card_perm, Fintype.card_fin] using card_le_univ (O.image u)
  have out : (t.factorial+1) * O.card ≤ t.factorial * O.card := by
    have sumBound := sum_le_sum bound
    rw [← mul_sum, total, sum_const, Nat.nsmul_eq_mul] at sumBound
    exact sumBound.trans (Nat.mul_le_mul num holes)
  rw [add_mul, one_mul] at out
  have empty : O = ∅ := card_eq_zero.mp (by omega)
  refine ⟨Q,b,qs,eq_of_subset_of_card_le ?_ (cs.le.trans hd)⟩
  intro f hf
  by_contra fc
  have fo : f ∈ O := mem_sdiff.mpr ⟨hf, fun ha => fc (mem_inter.mp ha).2⟩
  rw [empty] at fo
  exact notMem_empty _ fo


end
end UTest

open UTest UBound Finset

theorem ulam_finite_program :
    ∃ T k₀ : ℕ, ∀ n d : ℕ, 1 ≤ n → d ≤ n →
    (let t := n-d
     3 ≤ t → t < T →
       ∃ k m : ℕ, t ≤ m ∧ Holds t m k ∧ Check t m k ∧
         ((t = 3 ∧ k₀ < k) ∨
          ∃ M : ℕ, Thin t t (t.factorial+1) M ∧ 2*t.factorial*M < k)) →
    let ok := fun F : Finset (Equiv.Perm (Fin n)) =>
      ∀ π ∈ F, ∀ σ ∈ F, n - d ≤ ulam_lcs n π σ
    IsGreatest {s : ℕ | ∃ F : Finset (Equiv.Perm (Fin n)), ok F ∧ F.card = s}
      (n.descFactorial d) ∧
    (d + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)), ok F →
      F.card = n.descFactorial d →
      ∃ (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)), A.card = n - d ∧
        ∀ π : Equiv.Perm (Fin n), π ∈ F ↔
          ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ τ.symm x < τ.symm y)) := by
  classical
  obtain ⟨T,long⟩ := ulam_growing_anticode
  obtain ⟨L,three⟩ := USlim.rigid_of_local
  refine ⟨T,12*L,?_⟩
  intro n d hn hd tests
  have large (ht : 3 ≤ n-d) (F : Fam n) (hf : Anti F d) (big : n.descFactorial d ≤ F.card) :
      ∃ (Q : Pool n) (v : Word n), Q.card = d ∧ F = cylinder v Q := by
    by_cases high : T ≤ n-d
    · exact long n (n-d) d (by omega) high F hf big
    obtain ⟨k,m,tm,cover,test,route⟩ := tests ht (by omega)
    have r : Rigid (n-d) k := by
      rcases route with ⟨eq,hk⟩ | ⟨M,thin,hk⟩
      · rw [eq]
        exact three k hk
      · exact utest_rigid thin hk
    have rule := UTest.covered ht tm cover test r n (Nat.sub_le n d)
    rw [Nat.sub_sub_self hd] at rule
    exact rule F hf big
  obtain ⟨Q,_,hq⟩ := Finset.exists_subset_card_eq
    (show d ≤ (univ : Pool n).card by simpa using hd)
  let b : Word n := Equiv.refl _
  have size : (cylinder b Q).card = n.descFactorial d := by rw [card_cylinder,hq]
  refine ⟨⟨⟨cylinder b Q,anti_cylinder b Q hq,size⟩,?_⟩,?_⟩
  · rintro s ⟨F,hf,rfl⟩
    by_cases ht : n-d ≤ 2
    · exact UTest.small hn hd ht F hf
    by_contra! bad
    obtain ⟨D,a,e,r⟩ := large (by omega) F hf bad.le
    rw [r, card_cylinder, e] at bad
    exact (lt_irrefl _) bad
  · intro h F hf eq
    obtain ⟨D,a,e,r⟩ := large (by omega) F hf eq.ge
    refine ⟨univ \ D,a,?_,?_⟩
    · rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, e]
    intro π
    rw [r]
    exact mem_cylinder
