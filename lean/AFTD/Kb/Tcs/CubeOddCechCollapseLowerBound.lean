import AFTD.Prelude
import AFTD.Kb.Tcs.HammingBall
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.M

/-!
# cube_odd_cech_collapse_lower_bound

Topic: combinatorics   Node: b1ac6c896931

Provenance: original. Related work: Related work: arXiv:2212.05871 (Čech complexes of hypercube graphs), Question 7.4, odd clause: for n ≥ k+2, is the collapsibility number of N(I_n, 2k+1) equal to 3·2^k − 1? The paper proves the value 5 at k = 1 (Theorem 5.9, n ≥ 4); k = 0 gives 2. New here: a lower bound valid for every k and every n ≥ k+2, from a minimal nonface of size 2^(k+2) − 2^(k+2−h) inside a (k+2)-dimensional subcube (the complement of the kernel of a parity-check matrix whose columns are all nonzero h-bit vectors).

Let k, n, d be natural numbers with k + 2 ≤ n. If the Čech face family cube_cech_faces n (2k+1) of the binary n-cube at scale 2k+1 is d-collapsible, that is, reduces to the empty family by finitely many elementary d-collapses, then 2^(k+2) − 2^(k+2−h) − 1 ≤ d, where h = Nat.log2 (k+3) is the floor of the base-2 logarithm of k+3 and the subtractions are natural-number subtractions. Here cube_cech_faces n (2k+1) is the finite family of all sets F of binary words Fin n → Fin 2 contained in the union of two closed Hamming balls of radius k whose centers are equal or adjacent (Hamming distance at most 1), the empty set included; finite_face_elementary_collapse d is one elementary d-collapse (remove all members containing a member σ of cardinality at most d whose cofaces have a greatest member), and d-collapsible means that the family is related to the empty family ∅ by the reflexive-transitive closure of that relation. 
-/

namespace OddCechLower
open Finset

theorem minimal_nonface_bound {Vt : Type*} [DecidableEq Vt] (d : ℕ) (Kfam : Finset (Finset Vt))
    (hdown : ∀ σ ∈ Kfam, ∀ τ, τ ⊆ σ → τ ∈ Kfam) (Mset : Finset Vt) (hM : Mset ∉ Kfam)
    (hmin : ∀ x ∈ Mset, Mset.erase x ∈ Kfam)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) Kfam ∅) : Mset.card ≤ d + 1 := by
  classical
  have hr := finite_face_collapse_restrict_to_vertices d Kfam Mset hdown hc
  have hL : ∀ σ, σ ∈ Kfam.filter (fun σ => σ ⊆ Mset) ↔ σ ∈ Kfam ∧ σ ⊆ Mset := by
    intro σ; simp only [mem_filter]
  rcases Mset.eq_empty_or_nonempty with hMe | ⟨x0, hx0⟩
  · simp [hMe]
  have hne : Kfam.filter (fun σ => σ ⊆ Mset) ≠ ∅ := by
    intro h
    have h1 : Mset.erase x0 ∈ Kfam.filter (fun σ => σ ⊆ Mset) :=
      (hL _).mpr ⟨hmin x0 hx0, Finset.erase_subset _ _⟩
    rw [h] at h1
    exact Finset.notMem_empty _ h1
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨L', hstep, -⟩
  · exact absurd h hne
  obtain ⟨σ, hσL, hσd, ⟨τ, hτL, hστ, hmax⟩, -⟩ := hstep
  have hτ := (hL τ).mp hτL
  have hτM : ∃ x ∈ Mset, x ∉ τ := by
    by_contra hcon
    push_neg at hcon
    have e : τ = Mset := Finset.Subset.antisymm hτ.2 hcon
    exact hM (e ▸ hτ.1)
  obtain ⟨x, hxM, hxτ⟩ := hτM
  have hsub : Mset.erase x ⊆ σ := by
    intro y hy
    rw [Finset.mem_erase] at hy
    by_contra hyσ
    have hη : Mset.erase y ∈ Kfam.filter (fun σ => σ ⊆ Mset) :=
      (hL _).mpr ⟨hmin y hy.2, Finset.erase_subset _ _⟩
    have hση : σ ⊆ Mset.erase y := by
      intro z hz
      rw [Finset.mem_erase]
      exact ⟨fun e => hyσ (e ▸ hz), ((hL σ).mp hσL).2 hz⟩
    have h3 := hmax _ hη hση
    exact hxτ (h3 (Finset.mem_erase.mpr ⟨fun e => hy.1 e.symm, hxM⟩))
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hxM] at h4
  omega

variable {r n : ℕ}

def emb (hmn : r ≤ n) (a : Fin r → Fin 2) : Fin n → Fin 2 :=
  fun i => if h : i.val < r then a ⟨i.val, h⟩ else 0
def proj (hmn : r ≤ n) (u : Fin n → Fin 2) : Fin r → Fin 2 := fun j => u (Fin.castLE hmn j)
def opp (a : Fin r → Fin 2) : Fin r → Fin 2 := fun j => a j + 1
def flp (i : Fin r) (a : Fin r → Fin 2) : Fin r → Fin 2 := fun j => if j = i then a i + 1 else a j

theorem castLE_inj' (hmn : r ≤ n) : Function.Injective (Fin.castLE hmn) := by
  intro a b h
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)

theorem emb_castLE (hmn : r ≤ n) (a : Fin r → Fin 2) (j : Fin r) : emb hmn a (Fin.castLE hmn j) = a j := by
  have h : (Fin.castLE hmn j).val < r := by simp
  unfold emb
  rw [dif_pos h]
  exact congrArg a (Fin.ext rfl)

theorem proj_emb (hmn : r ≤ n) (a : Fin r → Fin 2) : proj hmn (emb hmn a) = a := by
  funext j
  exact emb_castLE hmn a j

theorem emb_injective (hmn : r ≤ n) : Function.Injective (emb hmn) := by
  intro a b h
  rw [← proj_emb hmn a, ← proj_emb hmn b, h]

theorem emb_dist_le (hmn : r ≤ n) (a b : Fin r → Fin 2) :
    hammingDist (emb hmn a) (emb hmn b) ≤ hammingDist a b := by
  unfold hammingDist
  calc (univ.filter fun i => emb hmn a i ≠ emb hmn b i).card
      ≤ ((univ.filter fun j => a j ≠ b j).image (Fin.castLE hmn)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        unfold emb at hi
        by_cases h : i.val < r
        · rw [dif_pos h, dif_pos h] at hi
          exact mem_image.mpr ⟨⟨i.val, h⟩, by simpa using hi, Fin.ext rfl⟩
        · rw [dif_neg h, dif_neg h] at hi
          exact absurd rfl hi
    _ ≤ _ := card_image_le

theorem proj_dist_le (hmn : r ≤ n) (u : Fin n → Fin 2) (a : Fin r → Fin 2) :
    hammingDist (proj hmn u) a ≤ hammingDist u (emb hmn a) := by
  unfold hammingDist
  rw [← card_image_of_injective _ (castLE_inj' hmn)]
  apply card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  rw [emb_castLE]
  exact hj

theorem proj_proj_dist_le (hmn : r ≤ n) (u v : Fin n → Fin 2) :
    hammingDist (proj hmn u) (proj hmn v) ≤ hammingDist u v := by
  unfold hammingDist
  rw [← card_image_of_injective _ (castLE_inj' hmn)]
  apply card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj

theorem opp_dist (x w : Fin r → Fin 2) : hammingDist (opp x) w + hammingDist x w = r := by
  unfold hammingDist
  have key : (univ.filter fun j => opp x j ≠ w j) = univ.filter (fun j => ¬ (x j ≠ w j)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    have h2 : ∀ s t : Fin 2, (s + 1 ≠ t ↔ ¬ (s ≠ t)) := by decide
    exact h2 _ _
  rw [key, add_comm, Finset.card_filter_add_card_filter_not]
  simp

theorem opp_opp_dist (x y : Fin r → Fin 2) : hammingDist (opp x) (opp y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  have h2 : ∀ s t : Fin 2, (s + 1 ≠ t + 1 ↔ s ≠ t) := by decide
  exact h2 _ _

theorem flp_dist (i : Fin r) (x : Fin r → Fin 2) : hammingDist x (flp i x) = 1 := by
  unfold hammingDist
  have key : (univ.filter fun j => x j ≠ flp i x j) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    unfold flp
    by_cases h : j = i
    · rw [if_pos h, h]
      have h2 : ∀ s : Fin 2, s ≠ s + 1 := by decide
      exact ⟨fun _ => rfl, fun _ => h2 _⟩
    · rw [if_neg h]
      exact ⟨fun e => absurd rfl e, fun e => absurd e h⟩
  rw [key, card_singleton]

theorem eq_flp_of_dist_one (x w : Fin r → Fin 2) (h : hammingDist x w = 1) : ∃ i, w = flp i x := by
  unfold hammingDist at h
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  have hj : j ∈ (univ.filter fun j => x j ≠ w j) ↔ j = i := by rw [hi]; exact mem_singleton
  simp only [mem_filter, mem_univ, true_and] at hj
  unfold flp
  by_cases hji : j = i
  · rw [if_pos hji]
    have h2 : ∀ s t : Fin 2, s ≠ t → t = s + 1 := by decide
    have h3 := hj.mpr hji
    rw [hji] at h3 ⊢
    exact h2 _ _ h3
  · rw [if_neg hji]
    by_contra hne
    exact hji (hj.mp (fun e => hne e.symm))

def syn {Grp : Type*} [AddCommGroup Grp] (cols : Fin r → Grp) (w : Fin r → Fin 2) : Grp :=
  ∑ j, if w j = 1 then cols j else 0

theorem syn_flp {Grp : Type*} [AddCommGroup Grp] (h2 : ∀ x : Grp, x + x = 0) (cols : Fin r → Grp) (i : Fin r)
    (w : Fin r → Fin 2) : syn cols (flp i w) = syn cols w + cols i := by
  unfold syn
  have e1 := Finset.add_sum_erase univ (fun j => if flp i w j = 1 then cols j else 0) (mem_univ i)
  have e2 := Finset.add_sum_erase univ (fun j => if w j = 1 then cols j else 0) (mem_univ i)
  have hrest : ∑ j ∈ univ.erase i, (if flp i w j = 1 then cols j else 0)
      = ∑ j ∈ univ.erase i, (if w j = 1 then cols j else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp only [flp, if_neg hji]
  have hi : flp i w i = w i + 1 := by simp only [flp, if_pos]
  rw [← e1, ← e2, hrest]
  simp only [hi]
  have h01 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  rcases h01 (w i) with h | h
  · have a1 : w i + 1 = 1 := by rw [h]; decide
    have a2 : ¬ (w i = 1) := by rw [h]; decide
    rw [if_pos a1, if_neg a2]
    abel
  · have a1 : ¬ (w i + 1 = 1) := by rw [h]; decide
    rw [if_neg a1, if_pos h]
    have h5 := h2 (cols i)
    calc (0 : Grp) + ∑ j ∈ univ.erase i, (if w j = 1 then cols j else 0)
        = (cols i + cols i) + ∑ j ∈ univ.erase i, (if w j = 1 then cols j else 0) := by rw [h5]
      _ = cols i + ∑ j ∈ univ.erase i, (if w j = 1 then cols j else 0) + cols i := by abel

theorem flp_flp (i : Fin r) (w : Fin r → Fin 2) : flp i (flp i w) = w := by
  funext j
  unfold flp
  by_cases h : j = i
  · rw [if_pos h, if_pos rfl, h]
    have h2 : ∀ s : Fin 2, s + 1 + 1 = s := by decide
    exact h2 _
  · rw [if_neg h, if_neg h]

theorem zmod_two_fun_add_self {h : ℕ} (x : Fin h → ZMod 2) : x + x = 0 := by
  funext j
  have h2 : ∀ s : ZMod 2, s + s = 0 := by decide
  exact h2 _

theorem exists_cols (r h : ℕ) (hh : 1 ≤ h) (hm : 2 ^ h ≤ r + 1) :
    ∃ cols : Fin r → (Fin h → ZMod 2), (∀ i, cols i ≠ 0) ∧ ∀ x, x ≠ 0 → ∃ i, cols i = x := by
  have e : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp [ZMod.card]
  have hcard : Fintype.card {x : Fin h → ZMod 2 // x ≠ 0} ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, e, Fintype.card_fin]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hx0 : ∃ x0 : Fin h → ZMod 2, x0 ≠ 0 := ⟨fun _ => 1, fun e0 => by
    have e1 : (1 : ZMod 2) = 0 := congrFun e0 ⟨0, hh⟩
    exact absurd e1 (by decide)⟩
  obtain ⟨x0, hx0⟩ := hx0
  classical
  refine ⟨fun i => if hex : ∃ y, ι y = i then (Classical.choose hex).1 else x0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hex
    · exact (Classical.choose hex).2
    · exact hx0
  · intro x hx
    refine ⟨ι ⟨x, hx⟩, ?_⟩
    have hex : ∃ y, ι y = ι ⟨x, hx⟩ := ⟨_, rfl⟩
    dsimp only
    rw [dif_pos hex]
    have e2 := ι.injective (Classical.choose_spec hex)
    rw [e2]

theorem card_nonzero_syn (r h : ℕ) (hhm : h ≤ r) (cols : Fin r → (Fin h → ZMod 2))
    (hsurj : ∀ x, x ≠ 0 → ∃ i, cols i = x) :
    (univ.filter fun w : Fin r → Fin 2 => syn cols w ≠ 0).card = 2 ^ r - 2 ^ (r - h) := by
  have hfib : ∀ x : Fin h → ZMod 2, (univ.filter fun w : Fin r → Fin 2 => syn cols w = x).card
      = (univ.filter fun w : Fin r → Fin 2 => syn cols w = 0).card := by
    intro x
    by_cases hx : x = 0
    · rw [hx]
    obtain ⟨i, hi⟩ := hsurj x hx
    symm
    refine Finset.card_bij' (fun w _ => flp i w) (fun w _ => flp i w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [syn_flp zmod_two_fun_add_self, hw, hi, zero_add]
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [syn_flp zmod_two_fun_add_self, hw, hi]
      exact zmod_two_fun_add_self x
    · intro w _
      exact flp_flp i w
    · intro w _
      exact flp_flp i w
  have htot := Finset.card_eq_sum_card_fiberwise (f := syn cols) (s := (univ : Finset (Fin r → Fin 2)))
    (t := (univ : Finset (Fin h → ZMod 2))) (fun w _ => mem_univ _)
  have e : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp [ZMod.card]
  have eA : (univ : Finset (Fin r → Fin 2)).card = 2 ^ r := by simp
  have eG : (univ : Finset (Fin h → ZMod 2)).card = 2 ^ h := by rw [Finset.card_univ]; exact e
  rw [Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_const, smul_eq_mul, eA, eG] at htot
  have hpow : 2 ^ r = 2 ^ h * 2 ^ (r - h) := by rw [← pow_add, Nat.add_sub_cancel' hhm]
  have hz : (univ.filter fun w : Fin r → Fin 2 => syn cols w = 0).card = 2 ^ (r - h) := by
    have h6 : 2 ^ h * 2 ^ (r - h) = 2 ^ h * (univ.filter fun w : Fin r → Fin 2 => syn cols w = 0).card := by
      rw [← hpow, htot]
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h6).symm
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r → Fin 2)))
    (fun w => syn cols w = 0)
  rw [hz, eA] at hsplit
  have : (univ.filter fun w : Fin r → Fin 2 => syn cols w ≠ 0).card
      = (univ.filter fun w : Fin r → Fin 2 => ¬ syn cols w = 0).card := rfl
  omega


theorem main (k n d : ℕ) (hmn : k + 2 ≤ n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_cech_faces n (2 * k + 1)) ∅) :
    2 ^ (k + 2) - 2 ^ (k + 2 - Nat.log 2 (k + 3)) - 1 ≤ d := by
  classical
  have hh : 1 ≤ Nat.log 2 (k + 3) := Nat.log_pos (by norm_num) (by omega)
  have hm : 2 ^ Nat.log 2 (k + 3) ≤ (k + 2) + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhm : Nat.log 2 (k + 3) ≤ k + 2 := by
    have := Nat.log_lt_self 2 (x := k + 3) (by omega)
    omega
  obtain ⟨cols, hc0, hcs⟩ := exists_cols (k + 2) (Nat.log 2 (k + 3)) hh hm
  have h2 := @zmod_two_fun_add_self (Nat.log 2 (k + 3))
  have hK : ∀ Fs : Finset (Fin n → Fin 2), Fs ∈ cube_cech_faces n (2 * k + 1) ↔
      ∃ u v : Fin n → Fin 2, hammingDist u v ≤ 1 ∧ Fs ⊆ hamming_ball k u ∪ hamming_ball k v := by
    intro Fs
    have e1 : (2 * k + 1) % 2 = 1 := by omega
    have e2 : (2 * k + 1) / 2 = k := by omega
    simp only [cube_cech_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, e1, e2]
  have hball : ∀ (u y : Fin n → Fin 2), y ∈ hamming_ball k u ↔ hammingDist u y ≤ k := by
    intro u y
    simp only [hamming_ball, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdown : ∀ σ ∈ cube_cech_faces n (2 * k + 1), ∀ τ, τ ⊆ σ → τ ∈ cube_cech_faces n (2 * k + 1) := by
    intro σ hσ τ hτ
    obtain ⟨u, v, huv, hsub⟩ := (hK σ).mp hσ
    exact (hK τ).mpr ⟨u, v, huv, hτ.trans hsub⟩
  let Mcode : Finset (Fin (k + 2) → Fin 2) := univ.filter fun w => syn cols w ≠ 0
  have hMA : ∀ w, w ∈ Mcode ↔ syn cols w ≠ 0 := by
    intro w
    simp only [Mcode, Finset.mem_filter, Finset.mem_univ, true_and]
  let Mset : Finset (Fin n → Fin 2) := Mcode.image (emb hmn)
  have hMcard : Mset.card = 2 ^ (k + 2) - 2 ^ (k + 2 - Nat.log 2 (k + 3)) := by
    rw [Finset.card_image_of_injective _ (emb_injective hmn)]
    exact card_nonzero_syn (k + 2) _ hhm cols hcs
  -- Mset is not a face
  have hM : Mset ∉ cube_cech_faces n (2 * k + 1) := by
    intro hface
    obtain ⟨u, v, huv, hsub⟩ := (hK Mset).mp hface
    have hout : ∀ p : Fin (k + 2) → Fin 2, syn cols p ≠ 0 → k < hammingDist u (emb hmn p) →
        k < hammingDist v (emb hmn p) → False := by
      intro p hp h1 h3
      have hmem : emb hmn p ∈ Mset := Finset.mem_image.mpr ⟨p, (hMA p).mpr hp, rfl⟩
      rcases Finset.mem_union.mp (hsub hmem) with h4 | h4
      · have := (hball u _).mp h4
        omega
      · have := (hball v _).mp h4
        omega
    have hfar : ∀ z : Fin n → Fin 2, k + 2 ≤ hammingDist z (emb hmn (opp (proj hmn z))) := by
      intro z
      have h1 := proj_dist_le hmn z (opp (proj hmn z))
      have h3 := opp_dist (proj hmn z) (proj hmn z)
      rw [hammingDist_self, add_zero, hammingDist_comm] at h3
      omega
    have hau := hfar u
    have hbv := hfar v
    have hab : hammingDist (opp (proj hmn u)) (opp (proj hmn v)) ≤ 1 := by
      rw [opp_opp_dist]
      exact (proj_proj_dist_le hmn u v).trans huv
    have hE := emb_dist_le hmn (opp (proj hmn u)) (opp (proj hmn v))
    -- distances of the two candidate points from both centers
    have t1 := hammingDist_triangle u v (emb hmn (opp (proj hmn u)))
    have t2 := hammingDist_triangle v u (emb hmn (opp (proj hmn v)))
    have huv' : hammingDist v u ≤ 1 := by rw [hammingDist_comm]; exact huv
    by_cases ha : syn cols (opp (proj hmn u)) ≠ 0
    · exact hout _ ha (by omega) (by omega)
    · have ha0 : syn cols (opp (proj hmn u)) = 0 := not_not.mp ha
      by_cases hEq : opp (proj hmn u) = opp (proj hmn v)
      · -- flip the first coordinate
        have hpos : 0 < k + 2 := by omega
        have hs : syn cols (flp ⟨0, hpos⟩ (opp (proj hmn u))) ≠ 0 := by
          rw [syn_flp h2, ha0, zero_add]
          exact hc0 _
        have hd1 := flp_dist ⟨0, hpos⟩ (opp (proj hmn u))
        have hE1 := emb_dist_le hmn (opp (proj hmn u)) (flp ⟨0, hpos⟩ (opp (proj hmn u)))
        have t3 := hammingDist_triangle u (emb hmn (flp ⟨0, hpos⟩ (opp (proj hmn u))))
          (emb hmn (opp (proj hmn u)))
        have t4 := hammingDist_triangle v (emb hmn (flp ⟨0, hpos⟩ (opp (proj hmn u))))
          (emb hmn (opp (proj hmn u)))
        have hc1 := hammingDist_comm (emb hmn (flp ⟨0, hpos⟩ (opp (proj hmn u))))
          (emb hmn (opp (proj hmn u)))
        rw [← hEq] at hbv
        exact hout _ hs (by omega) (by omega)
      · have hd : hammingDist (opp (proj hmn u)) (opp (proj hmn v)) = 1 := by
          have hne : hammingDist (opp (proj hmn u)) (opp (proj hmn v)) ≠ 0 := by
            intro h0
            exact hEq (hammingDist_eq_zero.mp h0)
          omega
        obtain ⟨i, hi⟩ := eq_flp_of_dist_one _ _ hd
        have hs : syn cols (opp (proj hmn v)) ≠ 0 := by
          rw [hi, syn_flp h2, ha0, zero_add]
          exact hc0 _
        exact hout _ hs (by omega) (by omega)
  -- removing any vertex gives a face
  have hmin : ∀ x ∈ Mset, Mset.erase x ∈ cube_cech_faces n (2 * k + 1) := by
    intro x hx
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp hx
    have hxs := (hMA xa).mp hxa
    obtain ⟨i, hi⟩ := hcs _ hxs
    have hcs0 : syn cols (flp i xa) = 0 := by
      rw [syn_flp h2, hi]
      exact h2 _
    refine (hK _).mpr ⟨emb hmn (opp xa), emb hmn (opp (flp i xa)), ?_, ?_⟩
    · have h1 := emb_dist_le hmn (opp xa) (opp (flp i xa))
      rw [opp_opp_dist, flp_dist] at h1
      exact h1
    · intro y hy
      obtain ⟨hyx, hyM⟩ := Finset.mem_erase.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyM
      have hws := (hMA w).mp hw
      have hwx : w ≠ xa := fun e => hyx (by rw [e])
      have o1 := opp_dist xa w
      have o2 := opp_dist (flp i xa) w
      have E1 := emb_dist_le hmn (opp xa) w
      have E2 := emb_dist_le hmn (opp (flp i xa)) w
      rw [Finset.mem_union, hball, hball]
      by_contra hcon
      push_neg at hcon
      have d1 : hammingDist xa w = 1 := by
        have hne : hammingDist xa w ≠ 0 := fun h0 => hwx (hammingDist_eq_zero.mp h0).symm
        omega
      have d2 : hammingDist (flp i xa) w = 1 := by
        have hne : hammingDist (flp i xa) w ≠ 0 := by
          intro h0
          have e := hammingDist_eq_zero.mp h0
          rw [← e] at hws
          exact hws hcs0
        omega
      obtain ⟨j, hj⟩ := eq_flp_of_dist_one _ _ d1
      obtain ⟨l, hl⟩ := eq_flp_of_dist_one _ _ d2
      have hz2 : ∀ t : ZMod 2, t + t = 0 := by decide
      have p1 := syn_flp hz2 (fun _ : Fin (k + 2) => (1 : ZMod 2)) j xa
      have p2 := syn_flp hz2 (fun _ : Fin (k + 2) => (1 : ZMod 2)) l (flp i xa)
      have p3 := syn_flp hz2 (fun _ : Fin (k + 2) => (1 : ZMod 2)) i xa
      rw [← hj] at p1
      rw [← hl, p3, p1] at p2
      have hfin : ∀ t : ZMod 2, t + 1 ≠ t + 1 + 1 := by decide
      exact hfin _ p2
  have hfinal := minimal_nonface_bound d _ hdown Mset hM hmin hc
  rw [hMcard] at hfinal
  omega

end OddCechLower

theorem cube_odd_cech_collapse_lower_bound (k n d : ℕ) (hn : k + 2 ≤ n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_cech_faces n (2 * k + 1)) ∅) :
    2 ^ (k + 2) - 2 ^ (k + 2 - Nat.log2 (k + 3)) - 1 ≤ d := by
  rw [Nat.log2_eq_log_two]
  exact OddCechLower.main k n d hn hc
