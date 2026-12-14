import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainBandEdgeConcentration
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.G
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound

/-!
# perfect_cradle_long_chain_dispersion

Topic: classical_mechanics   Node: 7c22aac47485

Provenance: original. Related work: AFTD partial result for OP-3551, proposed here on arXiv:2008.01685, Sections III–V. The paper reconstructs positive mirror chains with prescribed odd gaps. AFTD had a two-frequency obstruction at selected lengths. Here all sufficiently long chains with the given cap have a nonzero minimum average dispersion even after arbitrary separate choices of mass and compliance scales. This is compatible with a length-independent O(1/D) bound on the largest ratios.

Let n and D be natural numbers with D ≥ 3 and n ≥ 10⁷D. Consider any reflection-symmetric free chain of n+1 positive masses m and n positive spring constants k whose frequencies start at zero and have odd integer gaps at most D. For every pair of positive real numbers A and B one has n+1 ≤ 10²³ D⁴ · (∑ᵢ (√(mᵢ/A)−1)² + ∑ᵢ (√((1/kᵢ)/B)−1)²), where the sums run over all masses and all springs respectively.
-/

namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H D : ℕ} {x m : Vec n} {k : Fin n → ℝ}
theorem clipped (ω : Vec n) (ω0 : ω 0 = 0)
    (gap : ∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ ω i.succ - ω i.castSucc = r) :
    StrictMono ω ∧ (∀ i j, i ≤ j → (j.val:ℝ)-i.val ≤ ω j - ω i) ∧
    ∀ j, 0 ≤ ω j ∧ ω j ≤ ((n:ℝ)+1)*D := by
  have b (i : Fin n) : 1 ≤ ω i.succ-ω i.castSucc ∧ ω i.succ-ω i.castSucc ≤ D := by
    obtain ⟨r,p,l,e⟩ := gap i
    rw [e]
    exact ⟨by exact_mod_cast p.pos,by exact_mod_cast l⟩
  have hx : StrictMono ω := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i; linarith [(b i).1]
  have l : Monotone (fun j => ω j - j.val) := by
    rw [Fin.monotone_iff_le_succ]
    intro i; simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]; linarith [(b i).1]
  have u : Monotone (fun j => j.val * (D:ℝ) - ω j) := by
    rw [Fin.monotone_iff_le_succ]
    intro i; simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]; linarith [(b i).2]
  refine ⟨hx,fun i j h => ?_,fun j => ⟨ω0 ▸ hx.monotone (Fin.zero_le j),?_⟩⟩
  · have e := l h
    linarith
  · have e := u (Fin.zero_le j)
    simp only [Fin.val_zero,ω0,Nat.cast_zero,zero_mul,sub_zero] at e
    have q : (j.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast j.isLt.le
    exact (sub_nonneg.mp e).trans (mul_le_mul_of_nonneg_right q (by positivity))

theorem count {ω : Vec n} {s : ℝ} (ps : 0 < s) (ph : 1000 ≤ H)
    (xw : ∀ j, x j = s * (ω j)^2)
    (lo : ∀ i j, i ≤ j → (j.val:ℝ)-i.val ≤ ω j-ω i)
    (hi : ∀ j, 0 ≤ ω j ∧ ω j ≤ ((n:ℝ)+1)*D) :
    ((band x H).card:ℝ)*H^2 ≤ (H:ℝ)^2 + 1000*((n:ℝ)+1)*D := by
  have p : (1000:ℝ) ≤ H := by exact_mod_cast ph
  let I := band x H
  by_cases h : I.Nonempty
  · let a := I.min' h
    let b := I.max' h
    have ha : a ∈ I := min'_mem I h
    have hb : b ∈ I := max'_mem I h
    have ab : a ≤ b := min'_le _ _ hb
    have t (j) (hj : j ∈ I) :
        -1000 ≤ (x j-4)*H^2 ∧ (x j-4)*H^2 ≤ 1000 := by
      have e := (mem_filter.mp hj).2
      rwa [←abs_of_nonneg (sq_nonneg (H:ℝ)),←abs_mul,abs_le] at e
    let T := ((n:ℝ)+1)*D
    have v : 3 ≤ x a := by
      by_contra! l
      nlinarith only [(t a ha).1,sq_nonneg ((H:ℝ)-1000),p,
        mul_nonneg (sub_nonneg.mpr l.le) (sq_nonneg (H:ℝ))]
    have q := lo a b ab
    have w : (a.val:ℝ) ≤ b.val := by exact_mod_cast ab
    have c : x a ≤ T * (s*(ω b+ω a)) := by
      rw [xw]
      have i := hi a
      have j := hi b
      change _ ∧ _ ≤ T at i
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul i.2 (le_add_of_nonneg_left j.1 : ω a ≤ ω b+ω a) i.1
          (i.1.trans i.2)) ps.le]
    have delta : 3*((b.val:ℝ)-a.val) ≤ T*(x b-x a) := by
      rw [xw,xw]
      linarith only [mul_le_mul (v.trans c) q (sub_nonneg.mpr w) (by linarith : 0 ≤ T*(s*(ω b+ω a)))]
    have g : (I.card:ℝ) ≤ (b.val:ℝ)-a.val+1 := by
      have e : I.image (fun j => j.val) ⊆ Icc a.val b.val := by
        intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        exact mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
      have d := card_le_card e
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at d
      have q : (I.card:ℝ)+a.val ≤ b.val+1 := by exact_mod_cast (show I.card+a.val ≤ b.val+1 by omega)
      linarith
    have pt : 0 ≤ T := by unfold T; positivity
    have u : (x b - x a)*H^2 ≤ 2000 := by linarith only [(t a ha).1,(t b hb).2]
    rw [mul_assoc (1000:ℝ)]
    change (I.card:ℝ)*H^2 ≤ (H:ℝ)^2 + 1000*T
    linarith only [pt,mul_le_mul_of_nonneg_left u pt,
      mul_le_mul_of_nonneg_right g (sq_nonneg (H:ℝ)),mul_le_mul_of_nonneg_right delta (sq_nonneg (H:ℝ))]
  · change (I.card:ℝ)*_ ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    positivity
end
end CradleBand


namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H D : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem many (V : Spectral x m k) (hd : 3 ≤ D) (big : 10^7*D ≤ n)
    (cnt : ((band x (100000*D)).card:ℝ)*(↑(100000*D:ℕ):ℝ)^2 ≤
      (↑(100000*D:ℕ):ℝ)^2 + 1000*((n:ℝ)+1)*D) :
    ((n:ℝ)+1) ≤ 10^23*(D:ℝ)^4*((∑ i, dev (m i)) + ∑ i, dev ((k i)⁻¹)) := by
  let H := 100000*D
  have ph : 1 ≤ H := by unfold H;omega
  have b : 100*H ≤ n := by unfold H;norm_num at big;omega
  have h := spring_chain_band_edge_concentration V ph b
  have d : (10:ℝ)^7*D ≤ n := by exact_mod_cast big
  have p : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  let C := ((band x H).card:ℝ)
  change C*(↑H:ℝ)^2 ≤ (↑H:ℝ)^2+1000*((n:ℝ)+1)*D at cnt
  change ((n:ℝ)+1)/12 ≤ 12*(↑H:ℝ)^4*((∑ i, dev (m i)) + ∑ i, dev ((k i)⁻¹))+2*H*C at h
  have eq : (H:ℝ) = 100000*(D:ℝ) := by unfold H;push_cast;rfl
  rw [eq] at h cnt
  have y : 2*(100000*D)*C ≤ ((n:ℝ)+1)/25 := by
    apply le_of_mul_le_mul_right _ p
    linarith only [cnt,mul_le_mul_of_nonneg_right d p.le,p]
  have e : 0 ≤ (D:ℝ)^4*((∑ i, dev (m i)) + ∑ i, dev ((k i)⁻¹)) :=
    mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun i _ => sq_nonneg _)
      (sum_nonneg fun i _ => sq_nonneg _))
  linarith only [h,y,e]

theorem rescale (V : Spectral x m k) (A B : ℝ) (pa : 0 < A) (pb : 0 < B) :
    Nonempty (Spectral (fun i => A*B*x i) (fun i => m i/A) (fun i => B*k i)) := by
  refine ⟨⟨V.v,fun j => A*V.p j,(fun i => div_pos (V.hm i) pa),
    (fun i => mul_pos pb (V.hk i)),(fun j => mul_pos pa (V.pp j)),?_,
    V.init,V.dc,V.last,?_,?_⟩⟩
  · intro j i
    have eq (l : Fin (n+1)) :
        spring_chain_stiffness (fun d => B*k d) i l = B*spring_chain_stiffness k i l := by
      simp only [spring_chain_stiffness,Matrix.of_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [eq,mul_assoc B,←mul_sum,V.col j i]
    field_simp
  · intro i j
    simp only [mul_assoc,←mul_sum]
    have h := V.orth i j
    simp only [mul_assoc] at h
    rw [h]
    split
    · have p := V.hm i; field_simp
    · ring
  · intro i j
    have h := V.complete i j
    have e : (∑ l, V.v l i*(m l/A)*V.v l j) =
        (∑ l, V.v l i*m l*V.v l j) / A := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [e,←h]
    field_simp
end
end CradleBand

theorem perfect_cradle_long_chain_dispersion(n D : ℕ) (hd : 3 ≤ D) (big : 10^7*D ≤ n)
    (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (law : is_odd_gap_symmetric_spring_chain n D m k)
    (A B : ℝ) (pa : 0 < A) (pb : 0 < B) :
    ((n:ℝ)+1) ≤ 10^23*(D:ℝ)^4*
      ((∑ i, (Real.sqrt (m i/A)-1)^2) + ∑ i, (Real.sqrt ((k i)⁻¹/B)-1)^2) := by
  obtain ⟨hm,hk,sm,sk,ω,w0,det,gap⟩ := law
  obtain ⟨hw,lo,hi⟩ := CradleBand.clipped ω w0 gap
  let x := fun j => (ω j)^2
  have h0 : x 0 = 0 := by simp [x,w0]
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (hi i).1 (hi j).1).mpr (hw h)
  obtain ⟨V⟩ := CradleCuts.makeSpectral h0 hx.injective hm hk sm sk det
  obtain ⟨W⟩ := CradleBand.rescale V A B pa pb
  have t := CradleBand.count (x := fun i => A*B*x i) (mul_pos pa pb)
    (show 1000 ≤ 100000*D by omega) (fun _ => rfl) lo hi
  have v := CradleBand.many W hd big t
  simp only [CradleBand.dev,mul_inv_rev,←div_eq_mul_inv] at v
  exact v
