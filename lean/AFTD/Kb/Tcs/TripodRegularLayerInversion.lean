import AFTD.Prelude

/-!
# tripod_regular_layer_inversion

Topic: graphs   Node: 9d62ba1f4323

Provenance: helper lemma. Single-extra ordered subtree-span rank on three-arm trees for OP-2803.

In a tripod record conditioned on a positive regular deficit e, a test of the three reduced limb lengths replaces the true length f by f-e and keeps the other two. If all of these linear tests vanish for a signed weighting of candidates with f at least e, every rational test of the original limb length vanishes at this layer.
-/

open Finset

def tripodAntidifference (e : ℕ) (he : 0<e) (T : ℕ → ℚ) (d : ℕ) : ℚ :=
  if h : e ≤ d then T d + tripodAntidifference e he T (d-e) else T d
termination_by d
decreasing_by omega

/- From the three reduced limb lengths at a regular missing-length layer one
recovers every original length mass, without a dimension or size bound. -/

open Finset SimpleGraph in
theorem tripod_regular_layer_inversion {V : Type*} (A B C e : ℕ) (he : 0<e)
    (f : V → ℕ) (hf : ∀ x, e ≤ f x) (W : (V → ℚ) →ₗ[ℚ] ℚ)
    (obs : ∀ T : ℕ → ℚ, W (fun x => T A+T B+T C + T (f x-e)-T (f x))=0) :
    ∀ T : ℕ → ℚ, W (fun x => T (f x))=0 := by
  have norm := obs (fun _ => 1)
  have h3 : (fun _ : V => (1:ℚ)+1+1+1-1) = (3:ℚ) • (1:V→ℚ) := by ext; norm_num
  rw [h3,map_smul] at norm
  have h1 : W 1=0 := by simpa using norm
  intro T
  let U := tripodAntidifference e he T
  have step (x : V) : U (f x)=T (f x)+U (f x-e) := by
    change tripodAntidifference e he T (f x)=_
    rw [tripodAntidifference,dif_pos (hf x)]
  have eq_ : (fun x => U A+U B+U C+U (f x-e)-U (f x)) =
      (U A+U B+U C) • (1:V→ℚ) - fun x => T (f x) := by
    funext x
    change _ = (U A+U B+U C)*1 - T (f x)
    rw [step]; ring
  have h := obs U
  simpa only [eq_,map_sub,map_smul,h1,smul_zero,zero_sub,neg_eq_zero] using h
