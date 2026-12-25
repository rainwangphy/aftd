import AFTD.Prelude

/-!
# involution_principle_termination

Topic: combinatorics   Node: 52e632e61e59

Provenance: helper lemma. arXiv:2612.39290 Lemma 2.1 (Explicit bijections of Ramanujan congruences based on rank and crank)

Let X be a finite set. Let U : X -> X be a fixed-point-free involution, and let V : X -> X be a fixed-point-free involution on a subset dom(V) of X. For every x outside dom(V), there exists an index k such that the iterate (U ∘ V)^k (U x) lies outside dom(V), while all earlier iterates (U ∘ V)^j (U x) for j < k lie in dom(V).
-/

/-- Termination of the alternating walk on a finite set. -/
theorem involution_principle_termination
    {α : Type*} [Fintype α]
    (U : α → α) (hU_inv : Function.Involutive U) (hU_fpf : ∀ x, U x ≠ x)
    (domV : Set α)
    (V : α → α) (hV_maps : ∀ x ∈ domV, V x ∈ domV)
    (hV_inv : ∀ x ∈ domV, V (V x) = x) (hV_fpf : ∀ x ∈ domV, V x ≠ x)
    (x : α) (hx : x ∉ domV) :
    ∃ k : ℕ, (∀ j < k, (U ∘ V)^[j] (U x) ∈ domV) ∧ (U ∘ V)^[k] (U x) ∉ domV := by
  classical
  let f : α → α := U ∘ V
  let y : α := U x
  have hU_inj : Function.Injective U := hU_inv.injective
  have hV_inj_dom : Set.InjOn V domV := by
    intro a ha b hb hab
    calc
      a = V (V a) := (hV_inv a ha).symm
      _ = V (V b) := by rw [hab]
      _ = b := hV_inv b hb
  have hf_inj_dom : Set.InjOn f domV := by
    intro a ha b hb hab
    apply hV_inj_dom ha hb
    apply hU_inj
    simpa [f] using hab
  have h_exit : ∃ n, f^[n] y ∉ domV := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨i, j, hij, hEq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] y)
    have hlt_contra : ∀ {i j : ℕ}, i < j → f^[i] y = f^[j] y → False := by
      intro i j hlt hE
      let s : Set α := Set.range (fun n : ℕ => f^[n] y)
      have hs_sub : s ⊆ domV := by
        intro z hz
        rcases hz with ⟨n, rfl⟩
        exact hnot n
      have hs_map : Set.MapsTo f s s := by
        intro z hz
        rcases hz with ⟨n, rfl⟩
        refine ⟨n + 1, ?_⟩
        change f^[n + 1] y = f (f^[n] y)
        exact Function.iterate_succ_apply' f n y
      have hf_inj_s : Set.InjOn f s := Set.InjOn.mono hs_sub hf_inj_dom
      have hiter_inj : ∀ n, Set.InjOn f^[n] s :=
        fun n => Set.InjOn.iterate hf_inj_s hs_map n
      have hdpos : 0 < j - i := Nat.sub_pos_of_lt hlt
      have hdecomp : j = i + (j - i) := by omega
      have hE' : f^[i] y = f^[i] (f^[j - i] y) := by
        calc
          f^[i] y = f^[j] y := hE
          _ = f^[i + (j - i)] y := congrArg (fun n : ℕ => f^[n] y) hdecomp
          _ = f^[i] (f^[j - i] y) := Function.iterate_add_apply f i (j - i) y
      have hy_s : y ∈ s := ⟨0, by simp⟩
      have hfd_s : f^[j - i] y ∈ s := ⟨j - i, rfl⟩
      have hfix : y = f^[j - i] y := (hiter_inj i) hy_s hfd_s hE'
      have hdne : j - i ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdne
      have hfz : f (f^[m] y) = U x := by
        have hfix' : f^[j - i] y = y := hfix.symm
        rw [hm, Function.iterate_succ_apply'] at hfix'
        simpa [y] using hfix'
      have hUVz : U (V (f^[m] y)) = U x := by
        simpa [f] using hfz
      have hVz : V (f^[m] y) = x := hU_inj hUVz
      have hzdom : f^[m] y ∈ domV := hnot m
      have hVzdom : V (f^[m] y) ∈ domV := hV_maps _ hzdom
      exact hx (by simpa [hVz] using hVzdom)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_contra hlt hEq
    · exact hlt_contra hgt hEq.symm
  let k := Nat.find h_exit
  refine ⟨k, ?_, ?_⟩
  · intro j hj
    by_contra hmem
    exact Nat.find_min h_exit hj hmem
  · exact Nat.find_spec h_exit
