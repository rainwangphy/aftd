import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDenseAnticode
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_shared_supports

Topic: combinatorics   Node: 7508b7c21589

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The local reduction from small supports in the OP-4544 campaign. Arbitrarily many different labels are allowed among the extra sets.

Suppose n=d+t. Fix t labels W. Associate at most J more labels with each permutation in F. If every two permutations in F have t labels in common order chosen from W and the additional labels associated with both, and t>2^51 (128 J²)^6, any family at least as large as n falling d is a cylinder with d free labels.
-/

namespace ULocal
open UBound Finset

lemma heavy {n t J : ℕ} (F : Fam n) (W : Pool n) (R : Word n → Pool n)
    (ne : F.Nonempty) (wt : W.card = t) (size : ∀ a ∈ F, (R a).card ≤ J)
    (common : ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ W ∪ (R a ∩ R b), t ≤ S.card ∧ Same a b S) :
    ∃ Y : Pool n, W ⊆ Y ∧ Y.card ≤ t+128*J^2 ∧
      ∀ a ∈ F, 128*(F.filter fun b => Y.card-t < UBound.dist a b Y).card ≤ F.card := by
  classical
  let K := max 1 J
  have kp : 0 < K := le_max_left 1 J
  have jk : J ≤ K := le_max_right 1 J
  have prod : K * J = J^2 := by
    by_cases hj : J = 0
    · simp [hj]
    · have ke : K = J := max_eq_right (by omega)
      rw [ke, pow_two]
  let U : Fin n → Fam n := fun x => F.filter fun b => x ∈ R b
  let H : Pool n := univ.filter fun x => F.card ≤ 128*K*(U x).card
  have inc : (∑ x ∈ H, (U x).card) = ∑ b ∈ F, (H.filter fun x => x ∈ R b).card := by
    simp only [U, card_filter]
    exact sum_comm
  have low : ∀ x ∈ H, F.card ≤ 128*K*(U x).card :=
    fun _ hx => (mem_filter.mp hx).2
  have up : ∀ b ∈ F, (H.filter fun x => x ∈ R b).card ≤ J := by
    intro b hb
    refine le_trans (card_le_card ?_) (size b hb)
    intro x hx
    exact (mem_filter.mp hx).2
  have small : H.card ≤ 128*J^2 := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
    calc
      H.card * F.card = ∑ _x ∈ H, F.card := by simp
      _ ≤ ∑ x ∈ H, 128*K*(U x).card := sum_le_sum low
      _ = 128*K * ∑ b ∈ F, (H.filter fun x => x ∈ R b).card := by
        rw [← mul_sum, inc]
      _ ≤ 128*K * ∑ _b ∈ F, J := Nat.mul_le_mul_left _ (sum_le_sum up)
      _ = 128*J^2 * F.card := by
        simp only [sum_const, smul_eq_mul]
        rw [← prod]
        ring
  let Y := W ∪ H
  refine ⟨Y, subset_union_left, (card_union_le W H).trans (Nat.add_le_add wt.le small), ?_⟩
  intro a ha
  let X := R a \ H
  let B := F.filter fun b => Y.card-t < UBound.dist a b Y
  have cover : B ⊆ X.biUnion U := by
    intro b hb
    obtain ⟨bf, far⟩ := mem_filter.mp hb
    obtain ⟨S, ss, big, agree⟩ := common a ha b bf
    by_contra miss
    have sy : S ⊆ Y := by
      intro x hx
      rcases mem_union.mp (ss hx) with hw | hr
      · exact mem_union_left _ hw
      refine mem_union_right W ?_
      by_contra nh
      obtain ⟨xa, xb⟩ := mem_inter.mp hr
      exact miss (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨xa, nh⟩, mem_filter.mpr ⟨bf, xb⟩⟩)
    have hs : S ∈ Y.powerset.filter (Same a b) :=
      mem_filter.mpr ⟨mem_powerset.mpr sy, agree⟩
    have ub : S.card ≤ (Y.powerset.filter (Same a b)).sup Finset.card :=
      Finset.le_sup (f := Finset.card) hs
    unfold UBound.dist at far
    exact (not_lt_of_ge (Nat.sub_le_sub_left (big.trans ub) Y.card)) far
  have light : ∀ x ∈ X, 128*K*(U x).card ≤ F.card := by
    intro x hx
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, h.le⟩)
  have xs : X ⊆ R a := sdiff_subset
  have xk : X.card ≤ K := (card_le_card xs).trans ((size a ha).trans jk)
  change 128 * B.card ≤ F.card
  apply Nat.le_of_mul_le_mul_left _ kp
  calc
    K * (128 * B.card) = 128*K*B.card := by ring
    _ ≤ 128*K * ∑ x ∈ X, (U x).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ x ∈ X, 128*K*(U x).card := mul_sum _ _ _
    _ ≤ ∑ _x ∈ X, F.card := sum_le_sum light
    _ = X.card * F.card := by simp
    _ ≤ K * F.card := Nat.mul_le_mul_right _ xk

end ULocal

namespace ULocal
open UBound Finset

lemma project {n m : ℕ} (Y : Pool n) (hy : Y.card = m) :
    ∃ (u : Word n → Word m) (e : Fin m ↪ Fin n), (∀ i, e i ∈ Y) ∧
      (∀ a b : Word n, ∀ S : Pool m, Same (u a) (u b) S ↔ Same a b (S.image e)) ∧
      (∀ a b : Word n, UBound.dist (u a) (u b) univ = UBound.dist a b Y) ∧
      (∀ F : Fam n, Cap u F (n.descFactorial (n-m))) ∧
      ∀ b : Word m, ∃ a : Word n, u a = b := by
  classical
  let o : Fin m ≃o ↥Y := Y.orderIsoOfFin hy
  let e : Fin m ↪ Fin n :=
    ⟨fun i => (o i).val, fun _ _ h => o.injective (Subtype.ext h)⟩
  have inside (i : Fin m) : e i ∈ Y := (o i).property
  have full : univ.image e = Y := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin, hy]
  let slots (a : Word n) : Pool n := Y.image a.symm
  have sz (a : Word n) : (slots a).card = m := by
    unfold slots
    rw [card_image_of_injective _ a.symm.injective, hy]
  let ranker (a : Word n) : Fin m ≃o ↥(slots a) := (slots a).orderIsoOfFin (sz a)
  let loc (a : Word n) (i : Fin m) : ↥(slots a) :=
    ⟨a.symm (e i), mem_image_of_mem a.symm (inside i)⟩
  let p (a : Word n) (i : Fin m) := (ranker a).symm (loc a i)
  have inj (a : Word n) : Function.Injective (p a) := by
    intro i j h
    have eq : loc a i = loc a j := (ranker a).symm.injective h
    exact e.injective (a.symm.injective (congrArg Subtype.val eq))
  let u (a : Word n) : Word m :=
    (Equiv.ofBijective (p a) (Finite.injective_iff_bijective.mp (inj a))).symm
  have ord (a : Word n) (i j : Fin m) :
      pos (u a) i < pos (u a) j ↔ pos a (e i) < pos a (e j) := by
    change p a i < p a j ↔ a.symm (e i) < a.symm (e j)
    exact (ranker a).symm.lt_iff_lt (x := loc a i) (y := loc a j)
  have trace (a b : Word n) (S : Pool m) :
      Same (u a) (u b) S ↔ Same a b (S.image e) := by
    constructor
    · intro h x hx y hy'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy'
      exact (ord a i j).symm.trans ((h i hi j hj).trans (ord b i j))
    · intro h i hi j hj
      exact (ord a i j).trans ((h _ (mem_image_of_mem e hi) _
        (mem_image_of_mem e hj)).trans (ord b i j).symm)
  have metric (a b : Word n) :
      UBound.dist (u a) (u b) univ = UBound.dist a b Y := by
    apply le_antisymm
    · obtain ⟨D, _, eq, ok⟩ := deletion a b Y
      let E := univ.filter fun i => e i ∈ D
      have small : E.card ≤ D.card := by
        rw [← card_image_of_injective E e.injective]
        exact card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
      refine (UBound.dist_le (U := E) ((trace a b _).mpr (ok.mono ?_))).trans (small.trans eq.le)
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨inside i, fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    · obtain ⟨D, _, eq, ok⟩ := deletion (u a) (u b) univ
      have size : (D.image e).card = UBound.dist (u a) (u b) univ :=
        (card_image_of_injective D e.injective).trans eq
      refine (UBound.dist_le (U := D.image e) (((trace a b _).mp ok).mono ?_)).trans size.le
      intro x hx
      obtain ⟨xy, nd⟩ := mem_sdiff.mp hx
      rw [← full] at xy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp xy
      exact mem_image_of_mem e (mem_sdiff.mpr ⟨hi, fun h => nd (mem_image_of_mem e h)⟩)
  have bound (S : Fam n) : S.card ≤ n.descFactorial (n-m) * (S.image u).card := by
    by_cases ne : S.Nonempty
    · obtain ⟨b, _, G, _, gn, large, fixed⟩ := UBound.pin S ne u (S.image u)
        (fun _ h => mem_image_of_mem u h) (le_refl _)
      obtain ⟨a, ha⟩ := gn
      have sub : G ⊆ cylinder a (univ \ Y) := by
        intro c hc
        have same := (trace c a univ).mp
          (show Same (u c) (u a) univ by rw [fixed c hc, fixed a ha]; exact Same.refl _ _)
        rw [full] at same
        apply mem_cylinder.mpr
        apply same.mono
        intro x hx
        by_contra h
        exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have small := card_le_card sub
      rw [card_cylinder, card_sdiff_of_subset (subset_univ Y), card_univ,
        Fintype.card_fin, hy] at small
      exact large.trans ((Nat.mul_le_mul_left _ small).trans_eq (Nat.mul_comm _ _))
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp
  refine ⟨u, e, inside, trace, metric, fun _ S _ => bound S, ?_⟩
  have mn : m ≤ n := by simpa [hy] using card_le_univ Y
  have eq : (univ : Fam n).image u = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.descFactorial_pos.mpr (Nat.sub_le n m))
    have h := bound univ
    simp only [card_univ, Word, Fintype.card_perm, Fintype.card_fin] at h
    have cnt : (univ : Fam m).card = m.factorial := by
      simp only [card_univ, Word, Fintype.card_perm, Fintype.card_fin]
    rw [cnt, Nat.mul_comm _ m.factorial]
    have tot := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
    rw [show n - (n - m) = m by omega] at tot
    exact tot.le.trans h
  intro b
  obtain ⟨a, _, ha⟩ := mem_image.mp (show b ∈ (univ : Fam n).image u by
    rw [eq]; exact mem_univ _)
  exact ⟨a, ha⟩

end ULocal

namespace ULocal
open UBound Finset
variable {n t J d : ℕ}

lemma project_target (F : Fam n) (Y : Pool n) (ht : t ≤ Y.card) (dn : n = d+t)
    (room : 2^51*(Y.card-t)^6 < Y.card)
    (anti : ∀ a ∈ F, 128*(F.filter fun b => Y.card-t < UBound.dist a b Y).card ≤ F.card)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  let m := Y.card
  let M := n.descFactorial (n-m)
  have mn : m ≤ n := by simpa using (card_le_univ Y)
  have eq : n.descFactorial d = M*m.descFactorial (m-t) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
    calc
      _ = n.factorial := by
        have a := Nat.factorial_mul_descFactorial (show d ≤ n by omega)
        rwa [show n-d=t by omega] at a
      _ = m.factorial*M := by
        have a := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
        rw [show n-(n-m)=m by omega] at a
        exact a.symm
      _ = _ := by
        have a := Nat.factorial_mul_descFactorial (show m-t ≤ m from Nat.sub_le m t)
        rw [show m-(m-t)=t by omega] at a
        rw [← a]
        ring
  have mp : 0 < M := by
    have a := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (Nat.factorial_pos n) a.symm)
  obtain ⟨u,e,into,rel,measure,limit,onto⟩ := project Y (m := m) rfl
  have near : Dense u F (m-t) := by
    intro a ha
    simpa only [measure] using anti a ha
  rw [eq] at big
  obtain ⟨R,b,rc,keep⟩ := sharp u F room near (limit F) mp big
  obtain ⟨v,vb⟩ := onto b
  let S := (univ \ R).image e
  have sc : S.card = t := by
    unfold S
    rw [card_image_of_injective _ e.injective, card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,rc]
    omega
  have dc : (univ \ S).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sc]
    omega
  refine ⟨univ \ S,v,dc,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    apply mem_cylinder.mpr
    have sv : Same a v S := (rel a v _).mp (by rw [vb]; exact keep a ha)
    simpa using sv
  rw [card_cylinder,dc,eq]
  exact big

end ULocal
open Finset UBound

theorem ulam_shared_supports {n d t J : ℕ} (dn : n = d+t) (F : Fam n)
    (W : Pool n) (R : Word n → Pool n) (wt : W.card = t)
    (size : ∀ a ∈ F, (R a).card ≤ J) (room : 2^51*(128*J^2)^6 < t)
    (common : ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ W ∪ (R a ∩ R b), t ≤ S.card ∧ Same a b S)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  have ne : F.Nonempty := by
    have e := Nat.factorial_mul_descFactorial (show d ≤ n by omega)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (Nat.factorial_pos n) e.symm)).trans_le big)
  obtain ⟨Y,wy,ys,h⟩ := ULocal.heavy F W R ne wt size common
  have ty := (wt.symm.le.trans (card_le_card wy))
  have lim : 2^51*(Y.card-t)^6 < Y.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (room.trans_le ty)
    omega
  exact ULocal.project_target F Y ty dn lim h big
