import AFTD.Prelude

/-!
# kneser_overlap_pivot_schedule

Topic: combinatorics   Node: 10624643b9e6

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Extension of the rank exchange to a shared point with comparable pivots. See the signed component construction in the campaign overlap note.

Let a finite poset have an order-reversing involution D. Let m,s be natural with s≥2. Give each i an integer rank J(i) such that J(i)+J(Di)+s=m+1 and a Boolean sign opposite to that of Di and the same on comparable elements. For i≤k assume J(i) clipped to [0,m] is at most J(k)+s−1 clipped to [0,m]. There are promotion sets E(i) in {0,...,2m−1}, nested along the order and complementary under D. They contain the first twice the clipped J(i) positions from the left for false or from the right for true. Write g(r,j,a) for binomial(r,j), binomial(r−1,j) or zero as the status a is 0, 1 or 2. For every pair of positive ranks j=J(i), k=J(Di), and any two statuses a,b with either 2 forcing the other 0, the sum of (2m−|E(i)|)g(m+1,j,a) and (2m−|E(Di)|)g(m+1,k,b) is strictly less than 2m times the sum of g(m,j,a) and g(m,k,b).
-/

open Finset in
theorem kneser_overlap_pivot_schedule {ι : Type*} [Fintype ι] [PartialOrder ι]
    {m s : ℕ} (hs : 2 ≤ s) (D : ι → ι) (hd : Function.Involutive D)
    (rev : ∀ i k, i ≤ k → D k ≤ D i) (J : ι → ℤ)
    (pair : ∀ i, J i + J (D i) + s = (m : ℤ)+1)
    (room : ∀ i k, i ≤ k → min m (J i).toNat ≤ min m (J k + s - 1).toNat)
    (side : ι → Bool) (opp : ∀ i, side (D i) ≠ side i)
    (same : ∀ i k, i ≤ k → side i = side k) :
    let g (r j : ℕ) (a : Fin 3) := if a = 0 then r.choose j else
      if a = 1 then (r-1).choose j else 0
    ∃ E : ι → Finset ℕ, (∀ i, E i ⊆ range (2*m)) ∧
      (∀ i, E (D i) = range (2*m) \ E i) ∧
      (∀ i k, i ≤ k → E i ⊆ E k) ∧
      (∀ i t, t < 2*m → (if side i then 2*m-1-t else t) < 2*(J i).toNat → t ∈ E i) ∧
      ∀ i (j k : ℕ), J i = j → J (D i) = k → 0 < j → 0 < k →
        ∀ a b : Fin 3, (a = 2 → b = 0) → (b = 2 → a = 0) →
          (2*m - (E i).card) * g (m+1) j a + (2*m - (E (D i)).card) * g (m+1) k b <
            2*m * (g m j a + g m k b) := by
  classical
  intro g
  let clip (i : ι) := min m (J i).toNat
  let down (i : ι) := univ.filter (fun v => v ≤ i)
  let L (i : ι) := (down i).sup clip
  have self (i : ι) : clip i ≤ L i := by
    exact Finset.le_sup (f := clip) (s := down i)
      (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
  have monoL (i k : ι) (h : i ≤ k) : L i ≤ L k := by
    unfold L
    refine Finset.sup_mono ?_
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hv).2).trans h⟩
  have upper (i k : ι) (h : i ≤ k) :
      L i ≤ min m (J k + s - 1).toNat := by
    unfold L
    refine Finset.sup_le fun v hv => ?_
    exact room v k (((mem_filter.mp hv).2).trans h)
  have fit (i : ι) : L i + L (D i) ≤ m := by
    have lim : L i ≤ m := (upper i i le_rfl).trans (min_le_left _ _)
    have other : L (D i) ≤ m - L i := by
      unfold L
      refine Finset.sup_le fun v hv => ?_
      have h := rev v (D i) (mem_filter.mp hv).2
      rw [hd i] at h
      have bound := upper i (D v) h
      have dual := pair v
      change min m (J v).toNat ≤ m - L i
      omega
    omega
  let len (i : ι) := m + L i - L (D i)
  have wide (i : ι) : 2 * min m (J i).toNat ≤ len i := by
    have lo := self i
    have hi := fit i
    unfold clip at lo
    unfold len
    omega
  have total (i : ι) : len i + len (D i) = 2*m := by
    have h := fit i
    unfold len
    rw [hd i]
    omega
  have monoLen (i k : ι) (h : i ≤ k) : len i ≤ len k := by
    have h1 := monoL i k h
    have h2 := monoL (D k) (D i) (rev i k h)
    unfold len
    omega
  let z (i : ι) (t : ℕ) := if side i then 2*m-1-t else t
  let E (i : ι) := (range (2*m)).filter (fun t => z i t < len i)
  have size (i : ι) : (E i).card = len i := by
    have h := total i
    cases e : side i
    · have eq : E i = range (len i) := by
        ext t
        simp [E,z,e]
        omega
      rw [eq, card_range]
    · have eq : E i = Ico (2*m-len i) (2*m) := by
        ext t
        simp [E,z,e]
        omega
      rw [eq, Nat.card_Ico]
      omega
  have single (r u : ℕ) (hr : 0 < r) (hm : r < m) (hu : 2*r ≤ u)
      (q : Fin 3) :
      (2*m-u) * g (m+1) r q ≤ 2*m * g m r q ∧
      ((q = 0 ∨ q = 1 ∧ 2*r < u) →
        (2*m-u) * g (m+1) r q < 2*m * g m r q) := by
    have lo : 2*m-u ≤ 2*(m-r) := by omega
    by_cases h0 : q = 0
    · have e := Nat.choose_mul_succ_eq m r
      rw [Nat.mul_comm (m.choose r), Nat.mul_comm ((m+1).choose r),
        show m+1-r = m-r+1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul,
        Nat.one_mul] at e
      have more : m.choose r < (m+1).choose r := by
        rw [Nat.choose_succ_left m r hr]
        have hp := Nat.choose_pos (show r-1 ≤ m by omega)
        omega
      have w := Nat.mul_le_mul_right ((m+1).choose r) lo
      rw [Nat.mul_assoc 2 (m-r)] at w
      have lt : (2*m-u) * (m+1).choose r < 2*m * m.choose r := by
        rw [Nat.mul_assoc 2 m]
        omega
      simp only [g, if_pos h0]
      exact ⟨lt.le, fun _ => lt⟩
    by_cases h1 : q = 1
    · have e := Nat.choose_mul_succ_eq (m-1) r
      rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mul_comm ((m-1).choose r),
        Nat.mul_comm (m.choose r)] at e
      have eq : 2*(m-r)*m.choose r = 2*m*(m-1).choose r := by
        rw [Nat.mul_assoc, ← e, Nat.mul_assoc 2 m]
      simp only [g, if_neg h0, if_pos h1, Nat.add_sub_cancel]
      refine ⟨(Nat.mul_le_mul_right _ lo).trans_eq eq, fun h => ?_⟩
      have v : 2*m-u < 2*(m-r) := by omega
      exact (Nat.mul_lt_mul_of_pos_right v (Nat.choose_pos hm.le)).trans_eq eq
    simp only [g, if_neg h0, if_neg h1, Nat.mul_zero]
    omega
  refine ⟨E, fun _ => filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    ext t
    have h := total i
    have op := opp i
    cases e : side i <;> cases f : side (D i) <;>
      simp [E,z,e,f] at op ⊢ <;> omega
  · intro i k hik t ht
    obtain ⟨ht,small⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht, ?_⟩
    have eq : z i t = z k t := by unfold z; rw [same i k hik]
    rw [← eq]
    exact small.trans_le (monoLen i k hik)
  · intro i t ht small
    refine mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    have w := wide i
    change z i t < 2*(J i).toNat at small
    have zlt : z i t < 2*m := by unfold z; split <;> omega
    omega
  · intro i j k ij ik hj hk a b ha hb
    have sum := pair i
    rw [ij, ik] at sum
    have wi := wide i
    have wd := wide (D i)
    rw [ij] at wi
    rw [ik] at wd
    have wj : 2*j ≤ len i := by omega
    have wk : 2*k ≤ len (D i) := by omega
    have all := total i
    obtain ⟨la,sa⟩ := single j (len i) hj (by omega) wj a
    obtain ⟨lb,sb⟩ := single k (len (D i)) hk (by omega) wk b
    rw [size, size, Nat.mul_add (2*m)]
    have one : (a = 0 ∨ a = 1 ∧ 2*j < len i) ∨
        (b = 0 ∨ b = 1 ∧ 2*k < len (D i)) := by omega
    rcases one with h | h
    · have strict := sa h
      omega
    · have strict := sb h
      omega
