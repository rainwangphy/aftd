import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRobustCentralMasses
import AFTD.Kb.Tcs.UlamAffineSlotSelection
import AFTD.Kb.Tcs.UlamCentralSlotLayout
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_uniform_central_masses

Topic: combinatorics   Node: 358c9a651fe8

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cells-3959.md

For two anchor orders sharing no triple, an integer padding h and rational E≥0, the common layout, shifted compositions, retention count and perturbed margins of ulam_robust_central_masses can be attained with the additional condition that for each pair of compositions the slot weights come from a fixed affine formula in the two lists of perturbations.
-/

set_option maxHeartbeats 1200000
open Finset
open scoped Classical

theorem ulam_uniform_central_masses {n : ℕ} (a b : UBound.Word n)
    (short : ulam_lcs n a b ≤ 2) (h : ℕ) (E : ℚ) (he : 0 ≤ E) :
    ∃ (r : Fin n → ℕ) (m : ℕ) (s e : Fin n → ℕ) (u : Fin n → ℚ)
      (P : UCentral.Slot n m → UGap.Gap n × UGap.Gap n) (B : ℕ),
      UGap.Ranked a b 2 r ∧ UCentral.Layout a b r h s e u P ∧
      ∀ K M : ℕ, K*B*n ≤ M →
      (K-1) * Fintype.card (Sym (UGap.Gap n) (M+B)) ≤ K * Fintype.card (Sym (UGap.Gap n) M) ∧
      ∃ X Y : Sym (UGap.Gap n) M → UGap.Gap n → ℕ,
        Function.Injective X ∧ Function.Injective Y ∧
        (∀ v, ∑ i, X v i = M+B) ∧ (∀ v, ∑ j, Y v j = M+B) ∧
        ∀ v, ∃ A D : UGap.Gap n → UGap.Gap n → UCentral.Slot n m → ℚ,
        ∀ F G : UGap.Gap n → ℚ, (∑ i, F i) = (∑ j, G j) →
        (∀ i, |F i - X v i| ≤ E) → (∀ j, |G j - Y v j| ≤ E) →
        let W := UAffineSlots.table (Fintype.card (UGap.Gap n)*(3*E+1)) A D
          (fun i => F i - X v i) (fun j => G j - Y v j)
        (∀ z, 1 ≤ W z) ∧ (∀ i, (∑ z, if (P z).1 = i then W z else 0) = F i) ∧
          ∀ j, (∑ z, if (P z).2 = j then W z else 0) = G j := by
  let R : ℚ := Fintype.card (UGap.Gap n)*(3*E+1)
  obtain ⟨r,m,s,e,u,P,B,hr,lay,base⟩ := ulam_robust_central_masses a b short h R
  refine ⟨r,m,s,e,u,P,B,hr,lay,?_⟩
  intro K M high
  obtain ⟨cnt,X,Y,xi,yi,xt,yt,fill⟩ := base K M high
  refine ⟨cnt,X,Y,xi,yi,xt,yt,?_⟩
  intro v
  let x (i) : ℚ := X v i
  let y (j) : ℚ := Y v j
  have eq : (∑ i, x i) = ∑ j, y j := by
    simp only [x,y,← Nat.cast_sum,xt,yt]
  have ray (f g : UGap.Gap n → ℚ) (bal : (∑ i, f i) = ∑ j, g j)
      (lf : ∀ i, |f i| ≤ R) (rg : ∀ j, |g j| ≤ R) :=
    fill v (fun i => x i + f i) (fun j => y j + g j)
      (by rw [sum_add_distrib,sum_add_distrib,bal,eq])
      (fun i => by simpa [x] using lf i) (fun j => by simpa [y] using rg j)
  obtain ⟨A,D,work⟩ := ulam_affine_slot_selection
    (fun z => (P z).1) (fun z => (P z).2) x y E he ray
  refine ⟨A,D,?_⟩
  intro F G bal lf rg
  have hw := work (fun i => F i-x i) (fun j => G j-y j)
    (by rw [sum_sub_distrib,sum_sub_distrib,bal,eq]) lf rg
  simpa only [UAffineSlots.load,x,y,add_sub_cancel] using hw
