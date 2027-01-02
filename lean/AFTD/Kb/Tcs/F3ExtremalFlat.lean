import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3MaximalChart
import AFTD.Kb.Tcs.F3OuterStrict
import AFTD.Kb.Tcs.F3InnerFull
import AFTD.Kb.Tcs.F3HyperplaneMomentBound

/-!
# f3_extremal_flat

Topic: combinatorics   Node: 0f6761ad8426

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

For d<n and 2y≤3^d, every set of 3^d+y points in ternary dimension n reaching the optimal weight of dimension d+1 contains a translate of a subgroup of order 3^d.
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriPull

theorem recover {n q : ℕ} (S : Finset (V (n+1))) (v : V (n+1)) (i : ZMod 3)
    (j : Fin (n+1)) (hj : v j ≠ 0) (B : Finset (V n))
    (hb : B ⊆ (fiber S v i).image (TriChart.proj j)) (size : B.card = q)
    (wtb : wt B = q^2) :
    ∃ A ⊆ S, A.card = q ∧ wt A = q^2 := by
  let p := TriChart.proj j
  let A := (fiber S v i).filter (fun x => p x ∈ B)
  have ss : A ⊆ fiber S v i := filter_subset _ _
  have im : A.image p = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hb hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have sz : (A.image p).card = A.card :=
    card_image_of_injOn ((TriChart.inj hj S i).mono (coe_subset.mpr ss))
  have w : wt (A.image p) = wt A := TriChart.triples hj (zz3 i) A A A ss ss ss
  rw [im] at sz w
  exact ⟨A,ss.trans (filter_subset _ _),sz.symm.trans size,w.symm.trans wtb⟩

theorem plane {n : ℕ} (S : Finset (V (n+1))) (v : V (n+1)) (i : ZMod 3)
    (hv : v ≠ 0) (h : (fiber S v i).card = 3^n) :
    wt (fiber S v i) = (3^n)^2 := by
  obtain ⟨A,a,w⟩ := flatten S hv i
  have full : A = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [cap,a,h])
  rw [← w,full]
  unfold TriF.wt
  rw [tr_full,cap,pow_two]

theorem recurse {d n y : ℕ} (hn : d < n) (hy : 2*y ≤ 3^d) (S : Finset (V n))
    (hs : S.card = 3^d+y)
    (opt : ∀ R : Finset (V (d+1)), R.card = S.card → wt R ≤ wt S) :
    ∃ A ⊆ S, A.card = 3^d ∧ wt A = (3^d)^2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases (show d ≤ k by omega).eq_or_lt with e|hd
    · subst k
      obtain ⟨v,i,hv,h⟩ := f3_inner_full hy S hs opt
      exact ⟨_,filter_subset _ _,h,plane S v i hv h⟩
    obtain ⟨v,i,hv,h|⟨a,w⟩⟩ := f3_outer_strict hd hy S hs opt
    · have full : fiber S v i = S :=
        eq_of_subset_of_card_le (filter_subset _ _) h.ge
      obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! H
        exact hv (funext H)
      let U := (fiber S v i).image (TriChart.proj j)
      have us : U.card = S.card := (card_image_of_injOn (TriChart.inj hj S i)).trans h
      have uw : wt U = wt S := (TriChart.wt_proj hj S i).trans (congrArg wt full)
      obtain ⟨B,hb,bs,bw⟩ := ih hd U (us.trans hs)
        (fun R hr => (opt R (hr.trans us)).trans_eq uw.symm)
      exact recover S v i j hj B hb bs bw
    exact ⟨_,filter_subset _ _,a,w⟩
end TriPull

theorem f3_extremal_flat {d n y : ℕ} (hn : d < n) (hy : 2*y ≤ 3^d)
    (S : Finset (V n)) (hs : S.card = 3^d+y)
    (opt : ∀ R : Finset (V (d+1)), R.card = S.card → wt R ≤ wt S) :
    ∃ H : AddSubgroup (V n), ∃ a : V n, Nat.card H = 3^d ∧ ∀ z ∈ H, z + a ∈ S := by
  obtain ⟨A,sub,s,w⟩ := TriPull.recurse hn hy S hs opt
  obtain ⟨H,a,k,h⟩ := TriSmall.coset A s (by positivity) w
  exact ⟨H,a,k,fun z hz => sub (h z hz)⟩
