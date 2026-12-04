import AFTD.Prelude

/-!
# fin_ordered_interval_pair_count

Topic: graphs   Node: 8b4a6c1c5628

Provenance: helper lemma. Path block count toward arXiv:2612.00029, Conjecture 1.

The number of ordered pairs of indices 0 ≤ i ≤ j < n is n(n+1)/2.
-/

theorem fin_ordered_interval_pair_count (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1≤p.2)).card = n*(n+1)/2 := by
  classical
  let s : Finset (Fin n) := Finset.univ
  let pairs := s ×ˢ s
  let lt := pairs.filter (fun p => p.1<p.2)
  let diag := s.diag
  let le := pairs.filter (fun p => p.1≤p.2)
  have hunion : le = lt ∪ diag := by
    ext ⟨a,b⟩
    simp only [le,lt,diag,pairs,s,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_diag]
    omega
  have hdis : Disjoint lt diag := by
    apply Finset.disjoint_left.mpr
    intro ⟨a,b⟩ ha hb
    simp only [lt,diag,pairs,s,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,true_and,Finset.mem_diag] at ha hb
    omega
  have hlt : lt.card = n.choose 2 := by
    simpa only [lt,pairs,s,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_product_filter_lt (s:=s))
  have hdiag : diag.card=n := by simp [diag,s,Finset.diag_card]
  have hsum : le.card = n.choose 2+n := by rw [hunion,Finset.card_union_of_disjoint hdis,hlt,hdiag]
  have hchoose : (n+1).choose 2 = n+n.choose 2 := by
    simpa using Nat.choose_succ_succ n 1
  rw [Nat.choose_two_right] at hchoose
  simp only [Nat.add_sub_cancel] at hchoose
  have hfinal : n.choose 2+n=n*(n+1)/2 := by
    rw [Nat.mul_comm n (n+1)]
    omega
  change le.card = _
  exact hsum.trans hfinal
