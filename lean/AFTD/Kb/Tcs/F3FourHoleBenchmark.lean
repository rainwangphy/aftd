import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_four_hole_benchmark

Topic: combinatorics   Node: 42695ef03fb8

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

If Q=3^d with d at least two and Q/4 ≤ y ≤ Q/2, some set of Q+y points in ternary dimension d+1 has ordered zero-sum weight T satisfying 36T+24Qy+36 ≥ 40Q²+99y².
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriBench

theorem two (n h : ℕ) (hh : h ≤ 2*3^n) :
    ∃ H : Finset (V (n+1)), H.card = h ∧ wt H ≤ (h/2)^2 + (h-h/2)^2 := by
  obtain ⟨A,ha⟩ := take_size n (h/2) (by omega)
  obtain ⟨B,hb⟩ := take_size n (h-h/2) (by omega)
  have hp (C : Finset (V n)) (i : ZMod 3) : ∀ x ∈ C.image (push i), x 0 = i := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := mem_image.mp hx
    simp [push]
  have pa := hp A 0
  have pb := hp B 1
  have dis := level_disjoint pa pb (by decide)
  have add : ∀ x y : V (n+1), (x+y) 0 = x 0 + y 0 := fun _ _ => rfl
  refine ⟨A.image (push 0) ∪ B.image (push 1),?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ (push_inj 0),
      card_image_of_injective _ (push_inj 1),ha,hb]
    omega
  · rw [wt_split dis,level_zero add pa pb (by decide),level_zero add pb pa (by decide),
      wt_push,wt_push,← hb,← ha]
    have := wt_sq A
    have := wt_sq B
    omega

theorem four (n t : ℕ) (ht : t ≤ 4*3^n) :
    ∃ H K : Finset (V (n+1)), H.card + K.card = t ∧ 4*(wt H + wt K) ≤ t^2 + 4 := by
  obtain ⟨H,s,h⟩ := two n (t/2) (by omega)
  obtain ⟨K,u,k⟩ := two n (t-t/2) (by omega)
  refine ⟨H,K,by omega,?_⟩
  let x := t/4
  have cases : t = 4*x ∨ t = 4*x+1 ∨ t = 4*x+2 ∨ t = 4*x+3 := by omega
  have e : t/2/2 = x := by omega
  rw [e] at h
  rcases cases with h0|h1|h2|h3
  · rw [show t/2 - x = x by omega] at h
    rw [show (t-t/2)/2 = x by omega, show t-t/2-x = x by omega] at k
    rw [h0]
    nlinarith only [h,k]
  · rw [show t/2 - x = x by omega] at h
    rw [show (t-t/2)/2 = x by omega, show t-t/2-x = x+1 by omega] at k
    rw [h1]
    nlinarith only [h,k]
  · rw [show t/2 - x = x+1 by omega] at h
    rw [show (t-t/2)/2 = x by omega, show t-t/2-x = x+1 by omega] at k
    rw [h2]
    nlinarith only [h,k]
  · rw [show t/2 - x = x+1 by omega] at h
    rw [show (t-t/2)/2 = x+1 by omega, show t-t/2-(x+1) = x+1 by omega] at k
    rw [h3]
    nlinarith only [h,k]

theorem side {n : ℕ} (H : Finset (V n)) :
    ∃ B : Finset (V (n+1)), B.card + H.card = 3^n ∧
      wt B + wt H + 3*B.card*H.card = (3^n)^2 := by
  have card : (univ \ H).card = 3^n - H.card := by
    rw [card_sdiff_of_subset (subset_univ H),cap]
  refine ⟨(univ \ H).image (push 0),?_,?_⟩
  · rw [card_image_of_injective _ (push_inj 0),card]
    have := card_cap H
    omega
  · rw [card_image_of_injective _ (push_inj 0), wt_push,card]
    nlinarith only [wt_compl H]

theorem arith (q y b c h k T U W : ℕ) (bh : b+h=q) (ck : c+k=q) (yy : b+c=y)
    (e : T + 3*b*h + 3*c*k + U = 2*q^2)
    (f : 4*U ≤ (h+k)^2+4)
    (g : W = (3*q)^2 + T + 6*b*c) :
    40*(3*q)^2 + 99*y^2 ≤ 36*W + 24*(3*q)*y + 36 := by
  zify at *
  have eh : h = (q : ℤ) - b := by linarith
  have ek : k = (q : ℤ) - c := by linarith
  rw [eh,ek] at e f
  rw [← yy]
  nlinarith only [e,f,g]

end TriBench
open TriBench

theorem f3_four_hole_benchmark {d y : ℕ} (hd : 2 ≤ d) (lo : 3^d ≤ 4*y) (hi : 2*y ≤ 3^d) :
    ∃ S : Finset (V (d+1)), S.card = 3^d+y ∧
      40*(3^d)^2 + 99*y^2 ≤ 36*wt S + 24*3^d*y + 36 := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1+1 := ⟨d-2,by omega⟩
  have step : 3^(n+1+1) = 3*3^(n+1) := by ring
  rw [step] at lo hi ⊢
  have small : 3^(n+1) = 3*3^n := by ring
  obtain ⟨H,K,hk,pay⟩ := four n (2*3^(n+1)-y) (by omega)
  obtain ⟨B,b,bw⟩ := side H
  obtain ⟨C,c,cw⟩ := side K
  obtain ⟨S,s,w⟩ := stack B C
  rw [step] at s w
  exact ⟨S,by omega, arith _ _ _ _ _ _ (wt B+wt C) (wt H+wt K) _ b c (by omega)
    (by omega) (by rw [hk]; exact pay) (by rw [w]; ring)⟩
