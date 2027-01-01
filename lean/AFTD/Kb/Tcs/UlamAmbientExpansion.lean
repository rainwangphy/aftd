import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamCouplingExpansion
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_ambient_expansion

Topic: combinatorics   Node: f623675ea3aa

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Proposed extension to t ≥ n^ε, state/campaigns/ulam_anticode_conjecture/coupling.md, Section 8 after fixing both sets of anchor priorities. Uses ulam_rank_tail for rank discrepancy.

Consider two systems encoding permutations on n labels by k independent uniform cyclic cells of size N. Take an event E in the first system and a set Z in the second. Exterior labels use fixed coordinates. Their priorities strictly increase in the row order on E and weakly increase outside Z. Their ranks amongst the fixed set V are functions U,W of their cells. Suppose every cross pair from E and the complement of Z matches on at least |V| labels but differs on V. A mask in [0,1] forbids all pairs with ranks differing by at most 2D and has row and column sums at most Nb. Under the conditions of ulam_sparse_shifts and 1<s<2, 800b≤(s−1)N^(2(s−2)), the uniform mass of Z is at least the uniform mass of E to the power s−1.
-/

set_option maxHeartbeats 1200000
namespace UAmbient
open Finset UBound
variable {N n D : ℕ} [NeZero N]

private lemma exterior (a c : Word n) (V L : Pool n)
    (x y : Fin n → ZMod N) (r : Fin D → ZMod N)
    (ord : ∀ i ∉ V, ∀ j ∉ V, pos a i < pos a j → (x i).val < (x j).val)
    (mono : ∀ i ∉ V, ∀ j ∉ V, pos c i < pos c j → (y i).val ≤ (y j).val)
    (meet : Same a c L) (cover : ∀ i, ∃ u, r u = x i + y i) :
    (L \ V).card ≤ 2*D := by
  let z (i : Fin n) := (x i).val + (y i).val
  let lo := univ.image (fun u => (r u).val)
  let hi := univ.image (fun u => (r u).val+N)
  have mem (i : Fin n) : z i ∈ lo ∪ hi := by
    obtain ⟨u,hu⟩ := cover i
    rcases lt_or_ge (z i) N with lt|ge
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact ZMod.val_add_of_lt lt⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact (ZMod.val_add_val_of_le ge).symm⟩)
  have strict (i : Fin n) (hi : i ∈ L \ V) (j : Fin n) (hj : j ∈ L \ V)
      (ij : pos a i < pos a j) : z i < z j := by
    obtain ⟨il,iv⟩ := mem_sdiff.mp hi
    obtain ⟨jl,jv⟩ := mem_sdiff.mp hj
    exact Nat.add_lt_add_of_lt_of_le (ord i iv j jv ij)
      (mono i iv j jv ((meet i il j jl).mp ij))
  have inj : Set.InjOn z ↑(L \ V) := by
    intro i hi j hj e
    rcases lt_trichotomy (pos a i) (pos a j) with l|eq|g
    · exact ((strict i hi j hj l).ne e).elim
    · exact pos_inj a eq
    · exact ((strict j hj i hi g).ne e.symm).elim
  calc
    _ ≤ (lo ∪ hi).card := card_le_card_of_injOn z (fun i _ => mem i) inj
    _ ≤ lo.card+hi.card := card_union_le _ _
    _ ≤ D+D := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
    _ = _ := by omega

private lemma forced (a c : Word n) (V : Pool n) (x y : Fin n → ZMod N) (r : Fin D → ZMod N)
    (ord : ∀ i ∉ V, ∀ j ∉ V, pos a i < pos a j → (x i).val < (x j).val)
    (mono : ∀ i ∉ V, ∀ j ∉ V, pos c i < pos c j → (y i).val ≤ (y j).val)
    (long : V.card ≤ ulam_lcs n a c) (cover : ∀ i, ∃ u, r u = x i + y i)
    (gap : ∀ i ∉ V, ¬ (rk a V i ≤ rk c V i + 2*D ∧ rk c V i ≤ rk a V i + 2*D)) :
    Same a c V := by
  obtain ⟨U,_,sz,same⟩ := deletion a c univ
  let L : Pool n := univ \ U
  have vl : V.card ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz,dist_univ]
    have := card_le_univ V
    rw [Fintype.card_fin] at this
    omega
  have bound := exterior a c V L x y r ord mono same cover
  have sum : (L \ V).card + (L ∩ V).card = L.card := card_sdiff_add_card_inter _ _
  have lv : L ⊆ V := by
    intro i hi
    by_contra iv
    have u := UPacket.match_rank (S := V) (show Same a c L from same) hi
    have v := UPacket.match_rank (S := V) (show Same c a L from same.symm) hi
    exact gap i iv (by omega)
  exact (show Same a c L from same).mono ((eq_of_subset_of_card_le lv vl).symm.subset)

end UAmbient

open Finset UBound

theorem ulam_ambient_expansion {n k N D : ℕ} [NeZero N] {b s : ℝ}
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 12*(N : ℝ) < Real.exp (D*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (V : Pool n) (idx : Fin n → Fin k)
    (U W : ZMod N → ℕ) (m : ZMod N → ZMod N → ℝ)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b)
    (mask : ∀ i j, U i ≤ W j + 2*D → W j ≤ U i + 2*D → m i j = 1)
    (E Z : Finset (Fin k → ZMod N))
    (A C : (Fin k → ZMod N) → Word n)
    (ord : ∀ x ∈ E, ∀ i ∉ V, ∀ j ∉ V, pos (A x) i < pos (A x) j →
      (x (idx i)).val < (x (idx j)).val)
    (mono : ∀ y ∉ Z, ∀ i ∉ V, ∀ j ∉ V, pos (C y) i < pos (C y) j →
      (y (idx i)).val ≤ (y (idx j)).val)
    (left : ∀ x ∈ E, ∀ i ∉ V, rk (A x) V i = U (x (idx i)))
    (right : ∀ y ∉ Z, ∀ i ∉ V, rk (C y) V i = W (y (idx i)))
    (cross : ∀ x ∈ E, ∀ y ∉ Z,
      V.card ≤ ulam_lcs n (A x) (C y) ∧ ¬ Same (A x) (C y) V) :
    ((E.card : ℝ) / (N : ℝ)^k)^(s-1) ≤ (Z.card : ℝ) / (N : ℝ)^k := by
  let p : ZMod N → ℝ := fun _ => 1/N
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have nn' : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have pn (i) : 0 ≤ p i := by unfold p; positivity
  have pt : ∑ i, p i = 1 := by simp [p,ZMod.card,nn.ne']
  have pb (i) : N*p i ≤ 5 := by
    unfold p
    rw [one_div,mul_inv_cancel₀ nn.ne']
    norm_num
  obtain ⟨r,L,ln,lz,lr,lc,mix⟩ :=
    ulam_sparse_shifts dp bp bs cost p p m pn pn pt pt pb pb mb mr mc
  have pa (i) (_ : 0 < p i) : 1 ≤ p i * (N:ℝ)^2 := by
    unfold p
    rw [sq,← mul_assoc,one_div,inv_mul_cancel₀ nn.ne',one_mul]
    exact nn'
  have cover : ∀ x ∈ E, ∀ y ∉ Z, ∃ i, L (x i) (y i) = 0 := by
    intro x xe y yz
    by_contra! nz
    have h (i) := lz _ _ (nz (idx i))
    obtain ⟨long,diff⟩ := cross x xe y yz
    refine diff (UAmbient.forced _ _ V (fun i => x (idx i)) (fun i => y (idx i))
      r (ord x xe) (mono y yz) long (fun i => (h i).2) ?_)
    intro i iv bad
    rw [left x xe i iv,right y yz i iv] at bad
    exact (h i).1.ne (mask _ _ bad.1 bad.2)
  have z := ulam_coupling_expansion lo hi nn' p p L pn pn ln pt pt lr lc pa pa
    (by positivity) gain mix k E Z cover
  simpa [p,div_eq_mul_inv] using z
