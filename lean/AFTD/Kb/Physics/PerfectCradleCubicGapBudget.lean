import AFTD.Prelude
import AFTD.Kb.Physics.CradleRoundedUniformFrequencies
import AFTD.Kb.Physics.CradleInverseSinePerturbation
import AFTD.Kb.Physics.SpringChainDirichletEmbedding
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# perfect_cradle_cubic_gap_budget

Topic: classical_mechanics   Node: 941ac4f498ee

Provenance: original. Related work: AFTD construction for OP-3551, proposed here from arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. That paper recovers perfect free chains from prescribed odd frequency gaps. OP-3551 asks for control of both mass and spring contrast in terms of the maximum permitted gap. Upper direction in the regime D≥10¹⁰N³, with a length-independent contrast constant. The regime of arbitrary length at fixed gap budget remains open.

For natural numbers n≥1 and D satisfying 10¹⁰(n+1)³ ≤ D, there exist masses m : Fin (n+1) → ℝ and spring constants k : Fin n → ℝ such that is_odd_gap_symmetric_spring_chain n D m k holds and spring_chain_contrast m k ≤ 1+20000/D. Here n+1 is the number of masses. D itself need not be odd.
-/

theorem perfect_cradle_cubic_gap_budget (n D : ℕ) (hn : 1 ≤ n)
    (hd : 10^10 * ((n:ℝ)+1)^3 ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1 + 20000 / (D:ℝ) := by
  let N := (n:ℝ)+1
  let L := (D:ℝ)*N/8
  let H := 8/(D:ℝ)
  have pn : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have p3 := le_self_pow₀ pn (by decide : 3 ≠ 0)
  change 10^10*N^3 ≤ (D:ℝ) at hd
  have pd : 0 < (D:ℝ) := by linarith
  have pl : 0 < L := by unfold L; positivity
  have ph : 0 < H := by unfold H; positivity
  have hs : 10^9*H*(((n+1:ℕ):ℝ))^3 ≤ 1 := by
    push_cast
    change 10^9*(8/(D:ℝ))*N^3 ≤ 1
    field_simp
    linarith
  obtain ⟨d,h1,h2,h3⟩ := cradle_rounded_uniform_frequencies n D (by change 40*N ≤ D; linarith)
  obtain ⟨b,hb,hr,hx⟩ := cradle_inverse_sine_perturbation (by omega) ph hs d h1 h2
  have δ : 514*H ≤ 1/2 := by
    unfold H
    field_simp
    linarith
  have pb (r : ℕ) (h : r < 2*(n+1)) : 0 < b r := by
    linarith [(abs_le.mp (hb r h)).1]
  have cmp (r s : ℕ) (h : r < 2*(n+1)) (h' : s < 2*(n+1)) :
      b r ≤ (1 + 20000/(D:ℝ))*b s := by
    have bs : 1/2 ≤ b s := by linarith [(abs_le.mp (hb s h')).1]
    have diff : b r - b s ≤ 2*(514*H) := by
      linarith [(abs_le.mp (hb s h')).1,(abs_le.mp (hb r h)).2]
    have e : 2*(514*H) ≤ (20000/(D:ℝ))*(1/2) := by
      unfold H
      field_simp
      norm_num
    linarith [mul_le_mul_of_nonneg_left bs (by positivity : 0 ≤ 20000/(D:ℝ))]
  let m := fun i : Fin (n+1) => b (2*i.val+1)
  let k := fun i : Fin n => L^2 / b (2*i.val+2)
  have hm (i) : 0 < m i := pb _ (by omega)
  have hk (i) : 0 < k i := div_pos (by positivity) (pb _ (by omega))
  let v := fun j : Fin (n+1) => 2*Real.sin (j.val*Real.pi/(2*N))*(1+d j)
  refine ⟨m,k,⟨hm,hk,?_,?_,fun j => L * v j,?_,?_,?_⟩,?_⟩
  · intro i
    exact hr _ _ (by rw [Fin.val_rev]; omega)
  · intro i
    unfold k
    rw [hr (2*i.rev.val+2) (2*i.val+2) (by rw [Fin.val_rev]; omega)]
  · simp [v]
  · intro j
    obtain ⟨x,h0,hp,he,rec'⟩ := hx j
    push_cast at rec'
    exact spring_chain_dirichlet_embedding n b pb L pl (v j) x h0 hp he rec'
  · intro i
    obtain ⟨g,hg,hg',e⟩ := h3 i
    refine ⟨g,hg,hg',?_⟩
    change L*v i.succ - L*v i.castSucc = (g:ℝ)
    unfold v
    rw [← mul_assoc L _ (1+d i.succ), ← mul_assoc L _ (1+d i.castSucc)]
    exact e
  · rw [spring_chain_contrast_le_iff m k hm hk]
    constructor
    · intro i j
      exact cmp _ _ (by omega) (by omega)
    · intro i j
      have p := pb (2*i.val+2) (by omega)
      have q := pb (2*j.val+2) (by omega)
      have t := cmp (2*j.val+2) (2*i.val+2) (by omega) (by omega)
      unfold k
      rw [← mul_div_assoc,div_le_div_iff₀ p q]
      exact (mul_le_mul_of_nonneg_left t (sq_nonneg L)).trans_eq (by ring)
