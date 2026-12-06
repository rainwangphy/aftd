import AFTD.Prelude
import AFTD.Kb.Tcs.OseOneStrongPreimageSimilarity
import AFTD.Kb.Tcs.OseL1ProductCoverCardLeTwice
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_scaled_hamming_subcube_cover

Topic: algorithms   Node: 954e096c0796

Provenance: helper lemma. OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

Suppose distances at Hamming separations at most d in an n-dimensional binary cube are given, in an ambient metric, by a positive multiple of Hamming distance, where 2 ≤ d ≤ n. Any k one-strongly Euclidean ambient sets covering the image require 2^d ≤ 2k.
-/

namespace OSECube
private theorem append_hamming {d q : ℕ} (a c : Fin d → Bool) (b e : Fin q → Bool) :
    hammingDist (Fin.append a b) (Fin.append c e) = hammingDist a c + hammingDist b e := by
  simp only [hammingDist,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fin.sum_univ_add]; simp
end OSECube

theorem ose_scaled_hamming_subcube_cover {n d k : ℕ} (hd : 2≤d) (hdn : d≤n)
    {X : Type} [MetricSpace X] (b : (Fin n → Bool) → X) (s : ℝ) (hs : 0<s)
    (hlocal : ∀ x y, hammingDist x y≤d → dist (b x) (b y)=s*(hammingDist x y:ℝ))
    (U : Fin k → Set X) (hU : ∀ i,IsOneStronglyEuclidean (U i)) (hcov : ∀ x,∃ i,b x ∈ U i) :
    2^d ≤ 2*k := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hdn
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  have ht' : d = 1+(t+1) := by omega
  clear ht
  subst d
  let A := Hamming (fun _ : Fin 1 => Bool)
  let B := Hamming (fun _ : Fin (t+1) => Bool)
  let P := WithLp 1 (A × B)
  let word (a : P) := Fin.append (Fin.append (Hamming.ofHamming a.fst) (Hamming.ofHamming a.snd))
      (fun _ : Fin q => false)
  have hh (x y : P) : hammingDist (word x) (word y) =
      hammingDist (Hamming.ofHamming x.fst) (Hamming.ofHamming y.fst) +
      hammingDist (Hamming.ofHamming x.snd) (Hamming.ofHamming y.snd) := by
    simp [word,OSECube.append_hamming]
  have hsmall (x y : P) : hammingDist (word x) (word y) ≤ 1+(t+1) := by
    rw [hh]; exact Nat.add_le_add (by simpa using hammingDist_le_card_fintype (x:=Hamming.ofHamming x.fst) (y:=Hamming.ofHamming y.fst))
      (by simpa using hammingDist_le_card_fintype (x:=Hamming.ofHamming x.snd) (y:=Hamming.ofHamming y.snd))
  let f (x : P) := b (word x)
  have hdist (x y : P) : dist (f x) (f y)=s*dist x y := by
    have hP : dist x y = dist x.fst y.fst + dist x.snd y.snd := by
      simpa using WithLp.prod_dist_eq_add (p:=1) (by norm_num) x y
    rw [hP]
    dsimp only [f]
    rw [hlocal _ _ (hsmall x y),hh,Nat.cast_add]; rfl
  have hc := ose_l1_product_cover_card_le_twice k (fun i => f ⁻¹' U i) (by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr (hcov (word x))) (fun i => ose_one_strong_preimage_similarity f s hs hdist _ (hU i))
  rw [Set.encard_univ,ENat.card_congr (WithLp.equiv 1 (A×B)),ENat.card_eq_coe_fintype_card] at hc
  have hcard : Fintype.card (A×B) = 2^(1+(t+1)) := by
    rw [Fintype.card_prod,Fintype.card_congr (Hamming.ofHamming (β:=fun _ : Fin 1 => Bool)),
      Fintype.card_congr (Hamming.ofHamming (β:=fun _ : Fin (t+1) => Bool)),pow_add]
    simp
  rw [hcard] at hc
  exact_mod_cast hc
