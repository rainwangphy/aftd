import AFTD.Prelude

/-!
# pendant_final_increment_inversion

Topic: graphs   Node: 53044f861555

Provenance: helper lemma. Last-increment analysis of the general one-extra rank route for OP-2803.

For positive arm lengths, encode an interior site by its length f and its positive remaining distance r<f to its terminal, and an interior core site by (0,0). Assume f is bounded. Any rational linear weighting of sites that annihilates the total weight and every indicated final-increment test annihilates each positive length class and every joint positive (length, distance-to-terminal) class.
-/

open Finset

def pendantDelta (a b : ℕ) : ℚ := if b=a then 1 else 0

def pendantProbe {I : Type*} [Fintype I] (L : I → ℕ) (T : ℕ → ℚ) : ℚ := ∑ i, T (L i)

/- The last mandatory terminal is missing by e edges and T tests the preceding
growth. A site is encoded by its limb length f and its distance r to that terminal;
the surviving interior has code (0,0). -/
def pendantFinalColumn {I V : Type*} [Fintype I] (L : I → ℕ) (f r : V → ℕ)
    (e : ℕ) (T : ℕ → ℚ) (x : V) : ℚ :=
  pendantDelta e (r x) * (T (f x-e) + pendantProbe L T - T (f x)) +
    (pendantProbe L (pendantDelta e) - pendantDelta e (f x)) *
      (T 0 + pendantProbe L T - T e + T (r x) - T (f x))

open Finset SimpleGraph in
theorem pendant_final_increment_inversion {I V : Type*} [Fintype I] [Nonempty I]
    (L : I → ℕ) (hL : ∀ i,0<L i) (f r : V → ℕ) (B : ℕ) (hb : ∀ x, f x ≤ B)
    (hs : ∀ x, f x=0 ∧ r x=0 ∨ 0<r x ∧ r x<f x)
    (W : (V → ℚ) →ₗ[ℚ] ℚ) (htot : W 1=0)
    (hobs : ∀ e, 0<e → ∀ T, W (pendantFinalColumn L f r e T)=0) :
    (∀ a, 0<a → W (fun x => pendantDelta a (f x))=0) ∧
      ∀ a e, 0<e → e<a → W (fun x => pendantDelta a (f x) * pendantDelta e (r x))=0 := by
  classical
  let F (a : ℕ) : V → ℚ := fun x => pendantDelta a (f x)
  let R (a : ℕ) : V → ℚ := fun x => pendantDelta a (r x)
  let M (a e : ℕ) : V → ℚ := fun x => pendantDelta a (f x)*pendantDelta e (r x)
  let N := fun d => pendantProbe L (pendantDelta d)
  have h0 : N 0=0 := by
    apply sum_eq_zero; intro i _
    exact if_neg (Nat.ne_of_gt (hL i))
  have h1 : pendantProbe L (fun _ => 1) = (Fintype.card I : ℚ) := by simp [pendantProbe]
  have hF (e) (hp : 0<e) : W (F e)=0 := by
    have he : pendantFinalColumn L f r e (pendantDelta 0) = N e • (1:V→ℚ) - F e := by
      funext x
      have hz : pendantDelta 0 (r x) = pendantDelta 0 (f x) := by
        rcases hs x with ⟨hf,hr⟩|⟨hr,hf⟩
        · rw [hf,hr]
        · simp [pendantDelta,show r x≠0 by omega,show f x≠0 by omega]
      have hx : pendantDelta e (r x) * pendantDelta 0 (f x-e) = 0 := by
        by_cases hx : r x=e
        · have hh := hs x
          simp [pendantDelta,show f x-e≠0 by omega]
        · simp [pendantDelta,hx]
      change _ = N e * 1 - pendantDelta e (f x)
      unfold pendantFinalColumn
      change pendantDelta e (r x) * (pendantDelta 0 (f x-e) + N 0 - pendantDelta 0 (f x)) +
        (N e-pendantDelta e (f x)) * (pendantDelta 0 0 + N 0-pendantDelta 0 e+
          pendantDelta 0 (r x)-pendantDelta 0 (f x)) = _
      have hkill : pendantDelta e (r x)*pendantDelta 0 (f x)=0 := by
        rcases hs x with ⟨hf,hr⟩|⟨hr,hf⟩
        · simp [pendantDelta,hr,show 0≠e by omega]
        · simp [pendantDelta,show f x≠0 by omega]
      rw [h0,hz]
      rw [show pendantDelta 0 0=1 from rfl,show pendantDelta 0 e=0 from if_neg (Nat.ne_of_gt hp)]
      linear_combination hx - hkill
    have h := hobs e hp (pendantDelta 0)
    rw [he,map_sub,map_smul,htot,smul_zero,zero_sub,neg_eq_zero] at h
    exact h
  have hR (e) (hp : 0<e) : W (R e)=0 := by
    have he : pendantFinalColumn L f r e (fun _ => 1) =
        (Fintype.card I : ℚ) • (R e + N e • (1:V→ℚ) - F e) := by
      funext x
      change _ = (Fintype.card I : ℚ) * (pendantDelta e (r x)+N e*1-pendantDelta e (f x))
      simp only [pendantFinalColumn,h1,←show N e=pendantProbe L (pendantDelta e) from rfl]
      ring
    have h := hobs e hp (fun _ => 1)
    rw [he,map_smul,map_sub,map_add,map_smul,htot,smul_zero,hF e hp,add_zero,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have rec_ (e d) (hp : 0<e) (hd : e<d) : W (M d e)=W (M (d+e) e) := by
    have hh : pendantFinalColumn L f r e (pendantDelta d) =
        M (d+e) e - M d e + N d • R e + (N e*N d) • (1:V→ℚ) -
          N d • F e + N e • (R d-F d) := by
      funext x
      have hsub : pendantDelta d (f x-e) = pendantDelta (d+e) (f x) := by
        unfold pendantDelta; split_ifs <;> first | rfl | omega
      have hz : pendantDelta e (f x)*pendantDelta d (r x)=0 := by
        have hr := hs x
        unfold pendantDelta; split_ifs <;> norm_num <;> omega
      have hz' : pendantDelta e (f x)*pendantDelta d (f x)=0 := by
        unfold pendantDelta; split_ifs <;> norm_num <;> omega
      change _ = pendantDelta (d+e) (f x)*pendantDelta e (r x)-pendantDelta d (f x)*pendantDelta e (r x)+
        N d*pendantDelta e (r x)+(N e*N d)*1-N d*pendantDelta e (f x)+N e*(pendantDelta d (r x)-pendantDelta d (f x))
      change pendantDelta e (r x)*(pendantDelta d (f x-e)+N d-pendantDelta d (f x))+
        (N e-pendantDelta e (f x))*(pendantDelta d 0+N d-pendantDelta d e+pendantDelta d (r x)-pendantDelta d (f x)) = _
      rw [hsub,show pendantDelta d 0=0 from if_neg (by omega),show pendantDelta d e=0 from if_neg (by omega)]
      linear_combination hz' - hz
    have h := hobs e hp (pendantDelta d)
    rw [hh] at h
    simp only [map_add,map_sub,map_smul,hR e hp,hR d (by omega),hF e hp,hF d (by omega),htot,
      smul_zero,add_zero,sub_zero] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨hF,?_⟩
  intro a e hp hae
  have tail_ (k : ℕ) : ∀ d, e<d → B<d+k → W (M d e)=0 := by
    induction k with
    | zero =>
      intro d _ hk
      have he : M d e=0 := by
        funext x; have := hb x
        simp [M,pendantDelta,show f x ≠ d by omega]
      rw [he,map_zero]
    | succ k ih =>
      intro d hd hk
      rw [rec_ e d hp hd]
      exact ih (d+e) (by omega) (by omega)
  exact tail_ (B+1) a hae (by omega)
