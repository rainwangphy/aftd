import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportEqualExtremalMultisetsInFour
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# davenport_boundary_gap_of_classification

Topic: elementary_number_theory   Node: 2bdf8908e5b7

Provenance: helper lemma.

If all primitive boundary vectors have length at most B and the extremal ones have classified three-point supports, then distinct boundary vectors cannot both have length B.
-/

theorem davenport_boundary_gap_of_classification
    (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q < 2*m)
    (a b : Fin 4 → ℤ) (B : ℤ) (E : Multiset (ℤ × ℤ))
    (hE : E.toFinset = {(m,m),(-m,m-1),(m-q,-m)})
    (Boundary : (Fin 4 → ℤ) → Prop)
    (hnonneg : ∀ z, Boundary z → ∀ i, 0 ≤ z i)
    (hbound : ∀ z, Boundary z → (∑ i, z i) ≤ B)
    (hclass : ∀ z, Boundary z → (∑ i, z i) = B →
      (∑ i, Multiset.replicate (z i).toNat (a i,b i)).toFinset.card = 3 ∧
      ∃ e₁ e₂ : ℤˣ, ∃ sw : Bool,
        (∑ i, Multiset.replicate (z i).toNat (a i,b i)) =
          E.map (int_square_symmetry e₁ e₂ sw))
    (hsubset : ∀ z, Boundary z →
      (∑ i, Multiset.replicate (z i).toNat (a i,b i)).toFinset ⊆
        Finset.univ.image (fun i : Fin 4 => (a i,b i)))
    (hcounts : ∀ u v : Fin 4 → ℕ,
      (∑ i, Multiset.replicate (u i) (a i,b i)) =
        (∑ i, Multiset.replicate (v i) (a i,b i)) → u = v) :
    ∀ u v, Boundary u → Boundary v → u ≠ v →
      (∑ i, u i) < B ∨ (∑ i, v i) < B := by
  intro u v hu hv huv
  by_contra hgap
  have heu : (∑ i, u i) = B := by have := hbound u hu; omega
  have hev : (∑ i, v i) = B := by have := hbound v hv; omega
  obtain ⟨huc,e₁,e₂,sw,hue⟩ := hclass u hu heu
  obtain ⟨hvc,f₁,f₂,tw,hve⟩ := hclass v hv hev
  let U := Finset.univ.image (fun i : Fin 4 => (a i,b i))
  have hU : U.card ≤ 4 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by decide
  have hsame := davenport_equal_extremal_multisets_in_four m q hm hq hqm U hU E
    (∑ i, Multiset.replicate (u i).toNat (a i,b i))
    (∑ i, Multiset.replicate (v i).toNat (a i,b i))
    hE huc hvc (hsubset u hu) (hsubset v hv) e₁ e₂ f₁ f₂ sw tw hue hve
  have hcounts' := hcounts (fun i => (u i).toNat) (fun i => (v i).toNat) hsame
  apply huv
  funext i
  have h := congrFun hcounts' i
  have hu0 := hnonneg u hu i
  have hv0 := hnonneg v hv i
  omega
