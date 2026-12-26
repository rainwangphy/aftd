import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.ColoringProfileLowDeletionBound
import AFTD.Kb.Tcs.ColoringProfileHighReinsertion
import AFTD.Kb.Tcs.ColoringProfileSparseErrors
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# coloring_profile_cut_comparison

Topic: information   Node: e2998a5a55ff

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

Fix 0<θ≤min(1, ε/2). Sufficiently far in the intermediate regime, let B=t⌊c²/4⌋, let r be the first positive signed independence zero, and let G be the letters whose incident rows miss at most ε/r letters. If Br exp(qr)≤2q, then for every 0≤a≤min(1/2,ε/4), (1−4θ)q≤((1−a)B+a|G|q)r exp(qr).
-/

namespace AlphCut
open Finset
variable {q : ℕ}

def nb (F : Finset (Finset (Fin q))) (x : Fin q) :=
  (F.filter (fun I => x ∈ I)).biUnion id

lemma load (F : Finset (Finset (Fin q))) (A B : Finset (Fin q)) (M : ℕ)
    (h : ∀ I ∈ F, (A ∩ I).card * (B ∩ I).card ≤ M) :
    ∑ x ∈ A, (B ∩ nb F x).card ≤ M * F.card := by
  classical
  calc
    _ ≤ ∑ x ∈ A, ∑ I ∈ F, if x ∈ I then (B ∩ I).card else 0 := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter]
      have eq : B ∩ nb F x = (F.filter (fun I => x ∈ I)).biUnion (fun I => B ∩ I) := by
        ext y
        simp only [nb, mem_inter, mem_biUnion, id_eq]
        grind
      rw [eq]
      exact card_biUnion_le
    _ ≤ ∑ _I ∈ F, M := by
      rw [sum_comm]
      refine sum_le_sum fun I hI => ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
      exact h I hI
    _ = _ := by simp [Nat.mul_comm]

lemma row (c : ℕ) (L H I : Finset (Fin q)) (d : Disjoint L H) (hc : I.card = c) :
    (H ∩ I).card * (L ∩ I).card ≤ c ^ 2 / 4 := by
  have sub : (H ∩ I) ∪ (L ∩ I) ⊆ I :=
    union_subset inter_subset_right inter_subset_right
  have ds : Disjoint (H ∩ I) (L ∩ I) :=
    d.symm.mono inter_subset_left inter_subset_left
  have s := card_le_card sub
  rw [card_union_of_disjoint ds,hc] at s
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have sq := Nat.pow_le_pow_left s 2
  set a := (H ∩ I).card
  set b := (L ∩ I).card
  have aux : (a:ℤ)*b*4 ≤ (c:ℤ)^2 := by
    have sq' : ((a:ℤ)+b)^2 ≤ (c:ℤ)^2 := by exact_mod_cast sq
    nlinarith only [sq',sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast aux

lemma total {c t : ℕ} (F : Finset (Finset (Fin q))) (ft : F.card = t)
    (fc : ∀ I ∈ F, I.card = c) (hc : 3 ≤ c) (A : Finset (Fin q)) :
    ∑ x ∈ A, (nb F x).card ≤ 8 * (c^2/4*t) := by
  have l := load F A univ (c^2) (by
    intro I hi
    rw [univ_inter, pow_two]
    exact Nat.mul_le_mul ((card_le_card inter_subset_right).trans_eq (fc I hi)) (fc I hi).le)
  simp only [univ_inter, ft] at l
  have h9 : 9 ≤ c^2 := Nat.pow_le_pow_left hc 2
  rw [← mul_assoc]
  exact l.trans (Nat.mul_le_mul_right _ (by omega))

lemma high_count {c t : ℕ} (F : Finset (Finset (Fin q))) (ft : F.card = t)
    (fc : ∀ I ∈ F, I.card = c) (hc : 3 ≤ c) (H : Finset (Fin q))
    (high : ∀ x ∈ H, q/4 < (nb F x).card) :
    H.card * q ≤ 32 * (c^2/4*t) := by
  calc
    _ = ∑ _x ∈ H, q := by simp
    _ ≤ ∑ x ∈ H, 4 * (nb F x).card :=
      sum_le_sum fun x hx => by have := high x hx; omega
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have := Nat.mul_le_mul_left 4 (total F ft fc hc H)
      omega
end AlphCut

namespace AlphPrice
open Finset
set_option maxHeartbeats 1200000

lemma point {q d m b h r ε a : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (eq : d+m+h=q) (miss : q-b ≤ m+h)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hae : 4*a ≤ ε)
    (hsm : h*r ≤ 1) (hse : h*r ≤ ε/2) :
    (q*r)*Real.exp (-(m*r)) ≤
      (1-a)*r*d + a*r*(if (q-b)*r ≤ ε then q else 0) + 2 := by
  let E := Real.exp (-(m*r))
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hr.le))
  have hu : m*r*E ≤ 1 := by
    dsimp [E]
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (m*r)]
  have hh' : h*r*E ≤ 1 := (mul_le_of_le_one_right (mul_nonneg hh hr.le) he).trans hsm
  have main : d*r*E ≤ (1-a)*r*d + a*r*(if (q-b)*r ≤ ε then q else 0) := by
    split
    next =>
      have hq : d ≤ q := by linarith
      linarith only [mul_le_of_le_one_right (mul_nonneg hd hr.le) he,
        mul_le_mul_of_nonneg_left hq (mul_nonneg ha hr.le)]
    next no =>
      have h2 : 2*a ≤ m*r := by
        linarith only [no,hae,hse,mul_le_mul_of_nonneg_right miss hr.le]
      have e' : E ≤ 1-a := by
        dsimp [E]
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        have p := mul_le_mul_of_nonneg_left
          (show 1+2*a ≤ Real.exp (m*r) by linarith only [h2,Real.add_one_le_exp (m*r)])
          (show 0 ≤ 1-a by linarith)
        nlinarith only [p,mul_le_mul_of_nonneg_left ha' ha]
      linarith only [mul_le_mul_of_nonneg_left e' (mul_nonneg hd hr.le)]
  rw [← eq]
  change (d+m+h)*r*E ≤ (1-a)*r*d + a*r*(if (d+m+h-b)*r ≤ ε then d+m+h else 0) + 2
  rw [← eq] at main
  linarith only [hu,hh',main]

lemma price {q : ℕ} (L H : Finset (Fin q)) (N : Fin q → Finset (Fin q))
    (hs : L.card + H.card = q)
    (B r ε a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hae : 4*a ≤ ε)
    (hsm : (H.card : ℝ)*r ≤ 1) (hse : (H.card : ℝ)*r ≤ ε/2)
    (cut : ((∑ x ∈ H, (L ∩ N x).card : ℕ) : ℝ) ≤ B) :
    let G := univ.filter (fun x : Fin q => ((q : ℝ) - (N x).card) * r ≤ ε)
    (q*r) * (∑ x ∈ H, Real.exp (-(((L \ N x).card : ℝ)*r))) ≤
      (1-a)*r*B + a*r*((G.card : ℝ)*q) + 2*H.card := by
  classical
  intro G
  have per (x : Fin q) :
      (q*r) * Real.exp (-(((L \ N x).card : ℝ)*r)) ≤
      (1-a)*r*((L ∩ N x).card : ℝ) + a*r*(if ((q : ℝ)-(N x).card)*r ≤ ε then (q : ℝ) else 0) + 2 := by
    have eq : ((L ∩ N x).card : ℝ) + (L \ N x).card + H.card = q := by
      exact_mod_cast (show (L ∩ N x).card + (L \ N x).card + H.card = q by
        rw [card_inter_add_card_sdiff,hs])
    have hb : ((L ∩ N x).card : ℝ) ≤ (N x).card := by
      exact_mod_cast (card_le_card (show L ∩ N x ⊆ N x from inter_subset_right))
    exact point hr (by positivity) (by positivity) (by positivity) eq (by linarith only [eq,hb])
      ha ha' hae hsm hse
  have pg : ∑ x ∈ H, (if ((q : ℝ)-(N x).card)*r ≤ ε then (q : ℝ) else 0) ≤
      (G.card : ℝ)*q := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun x (_ : x ∈ H) => per x)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_const,nsmul_eq_mul,
      mul_comm (H.card : ℝ) 2]
  push_cast at cut
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left cut (mul_nonneg (by linarith only [ha']) hr.le))
    (mul_le_mul_of_nonneg_left pg (mul_nonneg ha hr.le))) le_rfl

end AlphPrice

namespace AlphCut

lemma parameters {n q t c : ℕ} (hn : 32 ≤ n) (hc : 3 ≤ c)
    (big : n * q ≤ c * t) (small : n * c ^ 2 * t ≤ q ^ 2) :
    let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
    (q : ℝ) ≤ B ∧ (n : ℝ) * B ≤ (q : ℝ)^2 := by
  have h3 : 3*c ≤ c^2 := by simpa [pow_two] using Nat.mul_le_mul_right c hc
  have h9 : 9 ≤ c^2 := Nat.pow_le_pow_left hc 2
  have h8 : c ≤ 8*(c^2/4) := by omega
  have hi : 32*q ≤ 8*(c^2/4*t) := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right q hn).trans (big.trans (Nat.mul_le_mul_right _ h8))
  have hq : q ≤ c^2/4*t := by omega
  have hN : n*(c^2/4*t) ≤ q^2 := by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right t (Nat.mul_le_mul_left n (Nat.div_le_self _ _))) small
  dsimp only
  constructor
  · exact_mod_cast hq
  · exact_mod_cast hN

lemma lower {q D : ℕ} (L : Finset (Fin q)) (N : Fin q → Finset (Fin q))
    (W : Finset (Fin q) → ℝ) (r θ B : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (ht : θ ≤ 1)
    (he : W ∅ = 1) (hn : ∀ A, 0 ≤ W A)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x))
    (hD : ∀ x ∈ L, (N x).card ≤ D)
    (hcost : ((∑ x ∈ L, (N x).card : ℕ) : ℝ) ≤ 8*B)
    (err : 8*B*r^2 / (1-r)^(2*D+1) ≤ θ)
    (rel : (1-θ)*Real.exp (-(q*r)) ≤ (1-r)^q) :
    1-2*θ ≤ W L * Real.exp (q*r) := by
  have hp := sub_pos.mpr hr1
  have d := coloring_profile_low_deletion_bound L N W r hr hr1 he hn recW D hD
  have cl : L.card ≤ q := by simpa using Finset.card_le_univ L
  have e : ((∑ x ∈ L, (N x).card : ℕ) : ℝ)*r^2 / (1-r)^(2*D+1) ≤ θ :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (sq_nonneg r)) (by positivity)) err
  have k : (1-θ)*Real.exp (-(q*r)) * (1-θ) ≤ W L := by
    refine le_trans ?_ d
    exact mul_le_mul (rel.trans (pow_le_pow_of_le_one hp.le (by linarith) cl))
      (sub_le_sub_left e 1) (sub_nonneg.mpr ht) (by positivity)
  calc
    _ ≤ (1-θ)*(1-θ) := by nlinarith only [sq_nonneg θ]
    _ = (1-θ)*Real.exp (-(q*r)) * (1-θ) * Real.exp (q*r) := by
      rw [Real.exp_neg]
      have := Real.exp_pos (q*r)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right k (Real.exp_pos _).le
end AlphCut

set_option maxHeartbeats 1800000 in
theorem coloring_profile_cut_comparison (ε θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθε : θ ≤ ε/2) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ q t c : ℕ, 0 < q → 3 ≤ c →
      n*q ≤ c*t → n*c^2*t ≤ q^2 →
      ∀ F : Finset (Finset (Fin q)), F.card = t → (∀ I ∈ F, I.card = c) →
      ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph F) r →
        let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
        let G := Finset.univ.filter (fun x : Fin q =>
          ((q : ℝ) - ((F.filter (fun I => x ∈ I)).biUnion id).card) * r ≤ ε)
        B*r*Real.exp (q*r) ≤ 2*q →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1/2 → 4*a ≤ ε →
          (1-4*θ)*q ≤ ((1-a)*B + a*((G.card : ℝ)*q))*r*Real.exp (q*r) := by
  classical
  obtain ⟨n,h32,uniform⟩ := coloring_profile_sparse_errors θ hθ
  refine ⟨n, by omega, ?_⟩
  intro q t c hq hc big small F ft fc r rad B G hS a ha ha' hae
  have hr := rad.1
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨bq,bn⟩ := AlphCut.parameters h32 hc big small
  obtain ⟨hr1,err1,err2,rel,err3⟩ := uniform q B r hq bq bn hr hS
  obtain ⟨W,he,hw,hn,recW,up⟩ := coloring_profile_radius_values F rad
  let N := AlphCut.nb F
  let H := Finset.univ.filter (fun x => q/4 < (N x).card)
  let L := Finset.univ \ H
  have low (x) (hx : x ∈ L) : (N x).card ≤ q/4 := by
    have := (Finset.mem_sdiff.mp hx).2
    simpa [H] using this
  have high (x) (hx : x ∈ H) : q/4 < (N x).card := (Finset.mem_filter.mp hx).2
  have ds : Disjoint L H := Finset.sdiff_disjoint
  have un : L ∪ H = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ H)
  have size : L.card + H.card = q := by
    rw [← Finset.card_union_of_disjoint ds,un,Finset.card_univ,Fintype.card_fin]
  have hcst : ((∑ x ∈ L, (N x).card : ℕ) : ℝ) ≤ 8*B := by
    unfold B
    exact_mod_cast AlphCut.total F ft fc hc L
  have lo := AlphCut.lower L N W r θ B hr hr1 hθ1 he hn recW low hcst err2 rel
  have hcount : (H.card : ℝ)*q ≤ 32*B := by
    unfold B
    exact_mod_cast AlphCut.high_count F ft fc hc H high
  have hsmall : (H.card : ℝ)*r ≤ θ := by
    apply le_of_mul_le_mul_right _ qp
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hcount hr.le).trans err1
  have hex : (H.card : ℝ)*Real.exp (q*r) ≤ θ*q := by
    apply le_of_mul_le_mul_right _ qp
    rw [mul_right_comm,mul_assoc θ,← sq]
    exact (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans err3
  have cut : ((∑ x ∈ H, (L ∩ N x).card : ℕ) : ℝ) ≤ B := by
    have hh := AlphCut.load F H L (c^2/4) (fun I hI => AlphCut.row c L H I ds (fc I hI))
    rw [ft] at hh
    unfold B
    exact_mod_cast hh
  have upper := coloring_profile_high_reinsertion L H ds un N W r hr hw recW up
  have pp := AlphPrice.price L H N size B r ε a hr ha ha' hae
    (hsmall.trans hθ1) (hsmall.trans hθε) cut
  have upper' : (q : ℝ)*W L ≤ (1-a)*r*B + a*r*((G.card : ℝ)*q) + 2*H.card := by
    refine (mul_le_mul_of_nonneg_left upper qp.le).trans ?_
    rw [← mul_assoc]
    exact pp
  linarith only [mul_le_mul_of_nonneg_left lo qp.le,
    mul_le_mul_of_nonneg_right upper' (Real.exp_pos (q*r)).le,hex]
