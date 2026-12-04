import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutCycleConnectedIntervalComplementPartition
import AFTD.Kb.Tcs.FinOrderedIntervalPairCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# cycle_graph_connected_vertex_subset_count

Topic: graphs   Node: 48c33d2b9ac9

Provenance: helper lemma. Path and cycle connected-set counts for the bead decomposition toward arXiv:2612.00029, Conjecture 1.

A cycle of order n≥2 has n(n−1)+1 nonempty connected induced vertex sets.
-/

section
namespace CycleCut1491
variable {n : ℕ}

def window (n k m : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => k ≤ p.1.val ∧ p.1.val ≤ p.2.val ∧ p.2.val < k+m)

@[simp] theorem mem_window (k m : ℕ) (p : Fin n × Fin n) :
    p ∈ window n k m ↔ k ≤ p.1.val ∧ p.1.val ≤ p.2.val ∧ p.2.val < k+m := by
  simp [window]

theorem window_card (n k m : ℕ) (h : k+m ≤ n) :
    (window n k m).card = m*(m+1)/2 := by
  let Q := Finset.univ.filter (fun p : Fin m × Fin m => p.1≤p.2)
  let shift (v : Fin m) : Fin n := ⟨k+v.val,by have := v.isLt; omega⟩
  have hc : Q.card = (window n k m).card := by
    apply Finset.card_bij (fun p _ => (shift p.1,shift p.2))
    · intro p hp
      have hp' : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      apply (mem_window _ _ _).2
      change k ≤ k+p.1.val ∧ k+p.1.val ≤ k+p.2.val ∧ k+p.2.val < k+m
      have := p.2.isLt
      omega
    · intro p hp q hq he
      have h1 := congrArg (fun t : Fin n × Fin n => t.1.val) he
      have h2 := congrArg (fun t : Fin n × Fin n => t.2.val) he
      change k+p.1.val=k+q.1.val at h1
      change k+p.2.val=k+q.2.val at h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := (mem_window _ _ _).1 hp
      let a : Fin m := ⟨p.1.val-k,by omega⟩
      let b : Fin m := ⟨p.2.val-k,by omega⟩
      refine ⟨(a,b),?_,?_⟩
      · simp only [Q,Finset.mem_filter,Finset.mem_univ,true_and]
        change p.1.val-k≤p.2.val-k
        omega
      · apply Prod.ext <;> apply Fin.ext
        · change k+(p.1.val-k)=p.1.val; omega
        · change k+(p.2.val-k)=p.2.val; omega
  exact hc.symm.trans (fin_ordered_interval_pair_count m)

theorem pairs_card (hn : 2 ≤ n) : (pairs n).card = n*(n-1)/2 := by
  have he : pairs n = window n 1 (n-1) := by
    ext p
    rw [mem_pairs,mem_window]
    have := p.2.isLt
    omega
  rw [he,window_card n 1 (n-1) (by omega),show n-1+1=n by omega,Nat.mul_comm]

theorem avoiding_card (hn : 2 ≤ n) (d : Fin n) (hd : 0<d.val) :
    ((pairs n).filter (fun p => d ∉ band p)).card =
      (d.val-1)*d.val/2 + (n-d.val-1)*(n-d.val)/2 := by
  classical
  let A := window n 1 (d.val-1)
  let B := window n (d.val+1) (n-d.val-1)
  have hdn := d.isLt
  have he : (pairs n).filter (fun p => d ∉ band p) = A ∪ B := by
    ext p
    simp only [Finset.mem_filter,mem_pairs,mem_band,Finset.mem_union,A,B,mem_window]
    have := p.2.isLt
    omega
  have hdj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hA hB
    have h1 := (mem_window _ _ _).1 hA
    have h2 := (mem_window _ _ _).1 hB
    omega
  rw [he,Finset.card_union_of_disjoint hdj]
  dsimp only [A,B]
  rw [window_card n 1 (d.val-1) (by omega),window_card n (d.val+1) (n-d.val-1) (by omega),
    show d.val-1+1=d.val by omega,show n-d.val-1+1=n-d.val by omega]

theorem band_inj {p q : Fin n × Fin n} (hp : p∈pairs n) (hq : q∈pairs n)
    (he : band p = band q) : p=q := by
  have ends (x : Fin n × Fin n) (hx : x∈pairs n) : x.1∈band x ∧ x.2∈band x := by
    have h := ((mem_pairs x).1 hx).2
    exact ⟨(mem_band _ _).2 ⟨le_rfl,h⟩,(mem_band _ _).2 ⟨h,le_rfl⟩⟩
  have pends := ends p hp
  have qends := ends q hq
  rw [he] at pends
  rw [←he] at qends
  have h1 := ((mem_band _ _).1 pends.1).1
  have h2 := ((mem_band _ _).1 pends.2).2
  have h3 := ((mem_band _ _).1 qends.1).1
  have h4 := ((mem_band _ _).1 qends.2).2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem zero_out (hn : 2 ≤ n) {p : Fin n × Fin n} (hp : p∈pairs n) :
    (⟨0,by omega⟩ : Fin n) ∉ band p := by
  have h := ((mem_pairs _).1 hp).1
  simp [show ¬p.1.val≤0 by omega]

theorem mixed_ne (hn : 2 ≤ n) {p q : Fin n × Fin n} (hp : p∈pairs n) (hq : q∈pairs n) :
    band p ≠ (band q)ᶜ := by
  intro he
  have hz := Finset.mem_compl.mpr (zero_out hn hq)
  rw [←he] at hz
  exact zero_out hn hp hz

theorem band_proper (hn : 2 ≤ n) {p : Fin n × Fin n} (hp : p∈pairs n) :
    band p ≠ Finset.univ ∧ (band p)ᶜ ≠ Finset.univ := by
  constructor
  · intro he
    exact zero_out hn hp (by rw [he]; exact Finset.mem_univ _)
  · intro he
    have hmem : p.1 ∈ (band p)ᶜ := by rw [he]; exact Finset.mem_univ _
    exact Finset.mem_compl.mp hmem ((mem_band _ _).2 ⟨le_rfl,((mem_pairs _).1 hp).2⟩)
end CycleCut1491
end

section
namespace CycleCut1491
variable {n : ℕ}

theorem complement_inj {p q : Fin n × Fin n} (hp : p∈pairs n) (hq : q∈pairs n)
    (he : (band p)ᶜ = (band q)ᶜ) : p=q :=
  band_inj hp hq (by simpa using congrArg (fun S : Finset (Fin n) => Sᶜ) he)

theorem total (n : ℕ) (hn : 2 ≤ n) :
    connected_vertex_subset_count (SimpleGraph.cycleGraph n) = n*(n-1)+1 := by
  classical
  let A := (pairs n).image band
  let B := (pairs n).image (fun p => (band p)ᶜ)
  let C := Finset.univ.filter (fun S : Finset (Fin n) =>
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Connected)
  have he : C = insert Finset.univ (A ∪ B) := by
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_union,A,B,Finset.mem_image,characterize hn]
    constructor
    · rintro (hu | ⟨p,hp,h | h⟩)
      · exact Or.inl hu
      · exact Or.inr (Or.inl ⟨p,hp,h.symm⟩)
      · exact Or.inr (Or.inr ⟨p,hp,h.symm⟩)
    · rintro (hu | ⟨p,hp,h⟩ | ⟨p,hp,h⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨p,hp,Or.inl h.symm⟩
      · exact Or.inr ⟨p,hp,Or.inr h.symm⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro S hA hB
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hB
    exact mixed_ne hn hp hq he.symm
  have hu : Finset.univ ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      exact (band_proper hn hp).1 he
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      exact (band_proper hn hp).2 he
  have ca : A.card = (pairs n).card := Finset.card_image_iff.mpr (fun _ hp _ hq => band_inj hp hq)
  have cb : B.card = (pairs n).card := Finset.card_image_iff.mpr (fun _ hp _ hq => complement_inj hp hq)
  trans C.card
  · unfold connected_vertex_subset_count
    apply congrArg Finset.card
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he,Finset.card_insert_of_notMem hu,Finset.card_union_of_disjoint hdis,ca,cb,pairs_card hn]
  have hE := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)
  omega

def picked (v : Fin n) (p : Fin n × Fin n) : Finset (Fin n) :=
  if v∈band p then band p else (band p)ᶜ

theorem rooted (n : ℕ) (hn : 2≤n) (v : Fin n) :
    connected_vertex_subset_count_through (SimpleGraph.cycleGraph n) v = 1+n*(n-1)/2 := by
  classical
  let A := (pairs n).image (picked v)
  let C := Finset.univ.filter (fun S : Finset (Fin n) => v∈S ∧
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Connected)
  have he : C = insert Finset.univ A := by
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,A,Finset.mem_image,
      characterize hn]
    constructor
    · rintro ⟨hv,hu | ⟨p,hp,rfl | rfl⟩⟩
      · exact Or.inl hu
      · exact Or.inr ⟨p,hp,by simp [picked,hv]⟩
      · exact Or.inr ⟨p,hp,by simp [picked,Finset.mem_compl.mp hv]⟩
    · rintro (rfl | ⟨p,hp,rfl⟩)
      · exact ⟨Finset.mem_univ _,Or.inl rfl⟩
      · by_cases hv : v∈band p
        · exact ⟨by simpa [picked,hv] using hv,Or.inr ⟨p,hp,Or.inl (by simp [picked,hv])⟩⟩
        · exact ⟨by simp [picked,hv],Or.inr ⟨p,hp,Or.inr (by simp [picked,hv])⟩⟩
  have hu : Finset.univ ∉ A := by
    intro h
    obtain ⟨p,hp,hh⟩ := Finset.mem_image.mp h
    by_cases hv : v∈band p
    · exact (band_proper hn hp).1 (by simpa [picked,hv] using hh)
    · exact (band_proper hn hp).2 (by simpa [picked,hv] using hh)
  have ca : A.card = (pairs n).card := by
    apply Finset.card_image_iff.mpr
    intro p hp q hq hh
    by_cases h1 : v∈band p <;> by_cases h2 : v∈band q
    · exact band_inj hp hq (by simpa [picked,h1,h2] using hh)
    · exact False.elim (mixed_ne hn hp hq (by simpa [picked,h1,h2] using hh))
    · exact False.elim (mixed_ne hn hq hp (by simpa [picked,h1,h2] using hh.symm))
    · exact complement_inj hp hq (by simpa [picked,h1,h2] using hh)
  trans C.card
  · unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he,Finset.card_insert_of_notMem hu,ca,pairs_card hn,Nat.add_comm]

theorem two (n : ℕ) (hn : 2≤n) (d : Fin n) (hd : 0<d.val) :
    connected_vertex_subset_count_through_two (SimpleGraph.cycleGraph n) ⟨0,by omega⟩ d =
      1 + ((d.val-1)*d.val/2 + (n-d.val-1)*(n-d.val)/2) := by
  classical
  let z : Fin n := ⟨0,by omega⟩
  let P := (pairs n).filter (fun p => d ∉ band p)
  let A := P.image (fun p => (band p)ᶜ)
  let C := Finset.univ.filter (fun S : Finset (Fin n) => z∈S ∧ d∈S ∧
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Connected)
  have he : C = insert Finset.univ A := by
    ext S
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,A,Finset.mem_image,
      P,characterize hn]
    constructor
    · rintro ⟨hz,hd',hu | ⟨p,hp,rfl | rfl⟩⟩
      · exact Or.inl hu
      · exact False.elim (zero_out hn hp hz)
      · exact Or.inr ⟨p,⟨hp,Finset.mem_compl.mp hd'⟩,rfl⟩
    · rintro (rfl | ⟨p,⟨hp,havoid⟩,rfl⟩)
      · exact ⟨Finset.mem_univ _,Finset.mem_univ _,Or.inl rfl⟩
      · exact ⟨Finset.mem_compl.mpr (zero_out hn hp),Finset.mem_compl.mpr havoid,
          Or.inr ⟨p,hp,Or.inr rfl⟩⟩
  have hu : Finset.univ ∉ A := by
    intro h
    obtain ⟨p,hp,hh⟩ := Finset.mem_image.mp h
    exact (band_proper hn (Finset.mem_filter.mp hp).1).2 hh
  have ca : A.card = P.card := by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    exact complement_inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  trans C.card
  · unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp only [C,z,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he,Finset.card_insert_of_notMem hu,ca,show P.card=_ from avoiding_card hn d hd,Nat.add_comm]
end CycleCut1491
end

theorem cycle_graph_connected_vertex_subset_count (n : ℕ) (hn : 2 ≤ n) :
    connected_vertex_subset_count (SimpleGraph.cycleGraph n) = n*(n-1)+1 := by exact CycleCut1491.total n hn
