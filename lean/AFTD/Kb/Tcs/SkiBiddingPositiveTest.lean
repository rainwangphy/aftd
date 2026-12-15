import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode

/-!
# ski_bidding_positive_test

Topic: online_algorithms   Node: ce5cd25eb391

Provenance: helper lemma. Helper for OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A positive-vector comparison specialized to the two recurrences.

For either Boolean model and any valid complex mode with eigenvalue z, let the real test vectors D,H be strictly positive on the active coordinates. Let a be any real sequence with a₀≥0 and aⱼ≥a_{p(j)}+Hⱼ in ski or aⱼ≥a_{p(j)}+Dⱼ in bidding for 1≤j<n. If aᵢ+D_{q(i)}≤r D_{i+1} for 0≤i<n and, in ski, a_{p(j)}+Dⱼ≤r Hⱼ for 1≤j<n, then ‖z‖≤r.
-/

theorem ski_bidding_positive_test {ski : Bool} {n : ℕ} {p q : ℕ → ℕ}
    {z : ℂ} {d h A : ℕ → ℂ} (m : ski_bidding_mode ski n p q z d h A)
    {r : ℝ} (D H a : ℕ → ℝ) (dp : ∀ j, 1 ≤ j → j ≤ n → 0 < D j)
    (hp : ski = true → ∀ j, 1 ≤ j → j < n → 0 < H j) (az : 0 ≤ a 0)
    (ap : ∀ j, 1 ≤ j → j < n → a (p j) + (if ski then H j else D j) ≤ a j)
    (dd : ∀ i, i < n → a i + D (q i) ≤ r * D (i+1))
    (hh : ski = true → ∀ j, 1 ≤ j → j < n → a (p j) + D j ≤ r * H j) :
    ‖z‖ ≤ r := by
  classical
  obtain ⟨pn,_,_,back,_,dual,z0,e,f,g,non⟩ := m
  let X := (Finset.Icc 1 n).image (fun j => ‖d j‖/D j)
  let Y := ((Finset.Ico 1 n).filter fun _ => ski = true).image (fun j => ‖h j‖/H j)
  have dx (j) (l : 1 ≤ j) (u : j ≤ n) : ‖d j‖/D j ∈ X ∪ Y :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨l,u⟩))
  have hx (s : ski = true) (j) (l : 1 ≤ j) (u : j < n) : ‖h j‖/H j ∈ X ∪ Y :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,u⟩,s⟩))
  have ne : (X ∪ Y).Nonempty := ⟨_,dx 1 le_rfl pn⟩
  let C := (X ∪ Y).max' ne
  have high : ∀ b ∈ X ∪ Y, b ≤ C := fun _ hb => Finset.le_max' _ _ hb
  have pc : 0 < C := by
    rcases non with ⟨j,l,u,v⟩ | ⟨s,j,l,u,v⟩
    · exact (div_pos (norm_pos_iff.mpr v) (dp _ l u)).trans_le (high _ (dx _ l u))
    · exact (div_pos (norm_pos_iff.mpr v) (hp s _ l u)).trans_le (high _ (hx s _ l u))
  have lo (j) (l : 1 ≤ j) (u : j ≤ n) : ‖d j‖ ≤ C * D j :=
    (div_le_iff₀ (dp _ l u)).mp (high _ (dx _ l u))
  have lh (s : ski = true) (j) (l : 1 ≤ j) (u : j < n) : ‖h j‖ ≤ C * H j :=
    (div_le_iff₀ (hp s _ l u)).mp (high _ (hx s _ l u))
  have la (j : ℕ) (u : j < n) : ‖A j‖ ≤ C*a j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases z : j=0
      · rw [z,z0,norm_zero];exact mul_nonneg pc.le az
      have l : 1 ≤ j := by omega
      have b := back j l u
      rw [e j l u]
      apply (norm_add_le _ _).trans
      have w : ‖if ski then h j else d j‖ ≤ C*(if ski then H j else D j) := by
        split
        · next s => exact lh s _ l u
        · exact lo _ l u.le
      exact (add_le_add (ih _ b (b.trans u)) w).trans
        (by rw [←mul_add];exact mul_le_mul_of_nonneg_left (ap j l u) pc.le)
  have t : C ∈ X ∪ Y := Finset.max'_mem _ ne
  rcases Finset.mem_union.mp t with t|t
  · obtain ⟨j,hj,b⟩ := Finset.mem_image.mp t
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
    have eq : ‖d j‖ = C*D j := (div_eq_iff (dp _ l u).ne').mp b
    let i := j-1
    have r1 : i+1=j := Nat.sub_add_cancel l
    have v : i < n := by omega
    obtain ⟨a1,a2,_⟩ := dual i v
    have z1 := f i v
    have z2 := dd i v
    rw [r1] at z1 z2
    have w := norm_add_le (A i) (d (q i))
    rw [←z1,norm_mul,eq] at w
    apply le_of_mul_le_mul_right _ (mul_pos pc (dp _ l u))
    linarith only [w,la i v,lo _ a1 a2,mul_le_mul_of_nonneg_left z2 pc.le]
  · obtain ⟨j,hj,b⟩ := Finset.mem_image.mp t
    obtain ⟨jj,s⟩ := Finset.mem_filter.mp hj
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp jj
    have eq : ‖h j‖ = C*H j := (div_eq_iff (hp s _ l u).ne').mp b
    have w := norm_add_le (A (p j)) (d j)
    rw [←g s j l u,norm_mul,eq] at w
    apply le_of_mul_le_mul_right _ (mul_pos pc (hp s _ l u))
    linarith only [w,la _ ((back j l u).trans u),lo j l u.le,
      mul_le_mul_of_nonneg_left (hh s j l u) pc.le]
