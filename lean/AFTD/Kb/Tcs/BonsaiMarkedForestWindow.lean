import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiOmissionIntegralRay
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt

/-!
# bonsai_marked_forest_window

Topic: combinatorics   Node: 0a0de212fccc

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2257. A step toward recovering all small descendant trees across a gap in subtree sizes, extending bonsai_bounded_branch_window. Experiment 66751.

For every natural D there is K such that the following holds for any two rooted ancestor orders on Fin n. Take induced forests U,V whose inclusive descendant sets within each forest have size at most D and natural mark counts s,t with s+|U|=t+|V| at least K. Integrate the forest omission polynomials multiplied by (1+X)^s and (1+X)^t respectively at parameter s+|U|+1. Agreement in all coefficients through K implies s=t and a bijection between U and V preserving and reflecting ancestry.
-/

namespace BonsaiMenu
open Polynomial Finset BonsaiWindow BonsaiMark
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
local notation "P" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
local notation "w" => BonsaiJet.weight
local notation "bl" => BonsaiJet.block
variable {r : ℕ} {F : Fin r → P} {d : Fin r → ℕ}

def extF (F : Fin r → P) : Fin (r+1) → P := Fin.cons (C (1+X)) F
def extN (s : ℕ) (a : Fin r → ℕ) : Fin (r+1) → ℕ := Fin.cons s a

lemma extend (F : Fin r → P) (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) :
    (∀ i, 0 < extN 1 d i) ∧ (∀ i, (extF F i).map (evalRingHom (0:ℚ)) = 1) ∧
    (∀ i, (extF F i).natDegree ≤ extN 1 d i) ∧
    (∀ i j, ((σ (extF F i)).coeff j).natDegree ≤ j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => simp [extN]
    | succ i => simpa [extN] using hd i
  · intro i; cases i using Fin.cases with
    | zero => simp [extF]
    | succ i => simpa [extF] using hF i
  · intro i; cases i using Fin.cases with
    | zero => simp [extF,extN]
    | succ i => simpa [extF,extN] using de i
  intro i j
  cases i using Fin.cases with
  | zero =>
    simp only [extF,Fin.cons_zero,Bivariate.swap_C,coeff_map]
    simp
  | succ i => simpa [extF] using tri i j

lemma step (F : Fin r → P) (a c : Fin r → ℕ) (s u m : ℕ) :
    (∏ l, (extF F l)^(extN s a l + m*(extN u c l-extN s a l))) =
      addMarked s (bl F a) * addMarked (u-s) (bl F (c-a))^m := by
  rw [Fin.prod_univ_succ]
  simp only [extF,extN,Fin.cons_zero,Fin.cons_succ]
  rw [←show bl F (fun i => a i + m*(c i-a i)) =
      ∏ i, (F i)^(a i + m*(c i-a i)) from rfl,block_step]
  simp only [addMarked,map_pow,pow_add,mul_pow,←pow_mul]
  rw [Nat.mul_comm m (u-s)]
  ring

lemma monotone (d : Fin r → ℕ) {a c : Fin r → ℕ} (ac : a ≤ c) : w d a ≤ w d c :=
  sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (ac i))

lemma compare {a b c e : Fin r → ℕ} {s t u v : ℕ} (avail : available F d c e)
    (ac : extN s a ≤ extN u c) (be : extN t b ≤ extN v e)
    (eq : s+w d a = t+w d b) (eq' : u+w d c = v+w d e) (l : s+w d a < u+w d c)
    (p : ∀ m : ℕ, let N := s+w d a+1 + m*(u+w d c-(s+w d a))
      ∀ j < N, (bonsai_omission_integral N
        (∏ i, (extF F i)^(extN s a i+m*(extN u c i-extN s a i)))).coeff j =
        (bonsai_omission_integral N
        (∏ i, (extF F i)^(extN t b i+m*(extN v e i-extN t b i)))).coeff j) :
    s=t ∧ ∀ z : ℝ, 0 < z → tr F d a z = tr F d b z := by
  have su : s ≤ u := by simpa [extN] using ac 0
  have tv : t ≤ v := by simpa [extN] using be 0
  have aa : a ≤ c := fun i => by simpa [extN] using ac i.succ
  have bb : b ≤ e := fun i => by simpa [extN] using be i.succ
  obtain ⟨n,A,B,hA,hB,f,g⟩ := avail
  obtain ⟨U,hU⟩ := f (c-a) (fun i => Nat.sub_le _ _)
  obtain ⟨V,hV⟩ := f a aa
  obtain ⟨Y,hY⟩ := g (e-b) (fun i => Nat.sub_le _ _)
  obtain ⟨Z,hZ⟩ := g b bb
  have du : u-s+U.card = u+w d c-(s+w d a) := by
    rw [hU.1,wt_diff _ _ _ aa]
    have := monotone d aa
    omega
  have dy : v-t+Y.card = u+w d c-(s+w d a) := by
    rw [hY.1,wt_diff _ _ _ bb]
    have := monotone d bb
    omega
  have dv : s+V.card = t+Z.card := by rw [hV.1,hZ.1,eq]
  have result : s=t ∧ ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
    refine recoverEq hA hB _ _ _ _ (du.trans dy.symm) dv (by omega) ?_
    intro m j hj
    have lhs := p m
    dsimp only at lhs
    simp_rw [step] at lhs
    have N : s+V.card + m*(u-s+U.card)+1 = s+w d a+1 + m*(u+w d c-(s+w d a)) := by
      rw [hV.1,du]; omega
    change (bonsai_omission_integral _ (addMarked s (form A V) * addMarked (u-s) (form A U)^m)).coeff j =
      (bonsai_omission_integral _ (addMarked t (form B Z) * addMarked (v-t) (form B Y)^m)).coeff j
    rw [N] at hj
    rw [←dv,←(du.trans dy.symm),N,hV.2,hU.2,hZ.2,hY.2]
    exact lhs _ hj
  refine ⟨result.1,fun z hz => ?_⟩
  have e : V.card = Z.card := by have := result.1; omega
  rw [tr_eq hV z hz,tr_eq hZ z hz,result.2 z,e]

def failAt (F : Fin r → P) (d : Fin r → ℕ) (s t : ℕ) (a b : Fin r → ℕ) (k : ℕ) :=
  k ≤ s+w d a ∧ s+w d a = t+w d b ∧ available F d a b ∧
  (∀ j ≤ k, (bonsai_omission_integral (s+w d a+1) (addMarked s (bl F a))).coeff j =
    (bonsai_omission_integral (s+w d a+1) (addMarked t (bl F b))).coeff j) ∧
  ¬ (s=t ∧ ∀ z : ℝ, 0 < z → tr F d a z = tr F d b z)

lemma cut (F : Fin r → P) (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) :
    ∃ k, ∀ s t a b, ¬ failAt F d s t a b k := by
  by_contra! fails
  choose s t a b h using fails
  let wt := fun k => s k+w d (a k)
  obtain ⟨g,hg,hw⟩ := Filter.strictMono_subseq_of_id_le (u:=wt) (fun i => (h i).1)
  let N := fun i => s (g i)+w d (a (g i))+1
  have hs : StrictMono N := fun i j l => Nat.succ_lt_succ (hw l)
  obtain ⟨hd',hF',de',tri'⟩ := extend F d hd hF de tri
  have sz (z : ℕ) (x : Fin r → ℕ) :
      (∑ l, extN z x l * extN 1 d l) = z+w d x := by
    rw [Fin.sum_univ_succ]; simp [extN,BonsaiJet.weight]
  have pr (z : ℕ) (x : Fin r → ℕ) :
      (∏ l, (extF F l)^(extN z x l)) = addMarked z (bl F x) := by
    rw [Fin.prod_univ_succ]; simp [extN,extF,addMarked,BonsaiJet.block]
  obtain ⟨u,v,uv,ac,be,ray⟩ := bonsai_omission_integral_ray (extF F) (extN 1 d) hd' hF' de' tri' N hs
    (fun i => extN (s (g i)) (a (g i))) (fun i => extN (t (g i)) (b (g i)))
    (fun i => ⟨Nat.lt_succ_of_le ((hg.id_le i).trans (h (g i)).1),by rw [sz],
      by rw [sz,←(h (g i)).2.1]⟩)
    (fun i j hj => by
      rw [pr,pr]
      exact (h (g i)).2.2.2.1 j (hj.trans (hg.id_le i)))
  apply (h (g u)).2.2.2.2
  apply BonsaiMenu.compare (h (g v)).2.2.1 ac be (h (g u)).2.1 (h (g v)).2.1 (hw uv)
  intro m
  simpa only [N,Nat.add_sub_add_right] using ray m
end
end BonsaiMenu

theorem bonsai_marked_forest_window (D : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ (U V : Finset (Fin n)) (s t : ℕ), s+U.card = t+V.card → K ≤ s+U.card →
      (∀ x ∈ U, {y | y ∈ U ∧ A x y}.ncard ≤ D) →
      (∀ x ∈ V, {y | y ∈ V ∧ B x y}.ncard ≤ D) →
      (∀ j ≤ K, (bonsai_omission_integral (s+U.card+1)
          (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^s) * bonsai_forest_omissions A U)).coeff j =
        (bonsai_omission_integral (s+U.card+1)
          (Polynomial.C ((1+Polynomial.X : Polynomial ℚ)^t) * bonsai_forest_omissions B V)).coeff j) →
      s=t ∧ ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  classical
  obtain ⟨r,F,d,hd,hF,de,tri,all⟩ := BonsaiWindow.arrays D
  obtain ⟨k,pass⟩ := BonsaiMenu.cut F d hd hF de tri
  refine ⟨k,?_⟩
  intro n A B hA hB U V s t eq h l o hold
  obtain ⟨a,p,q⟩ := BonsaiWindow.realize (U:=U) (all hA) hA (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using l x hx)
  obtain ⟨b,v,w⟩ := BonsaiWindow.realize (U:=V) (all hB) hB (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using o x hx)
  have test : s=t ∧ ∀ z : ℝ, 0 < z → BonsaiWindow.tr F d a z = BonsaiWindow.tr F d b z := by
    by_contra ne
    apply pass s t a b
    refine ⟨by rwa [←p.1],by rw [←p.1,←v.1,eq],⟨n,A,B,hA,hB,?_,?_⟩,?_,ne⟩
    · intro c g; obtain ⟨W,_,f⟩ := q c g; exact ⟨_,f⟩
    · intro c g; obtain ⟨W,_,f⟩ := w c g; exact ⟨_,f⟩
    rw [←p.1,←p.2,←v.2]
    exact hold
  have e : U.card = V.card := by have := test.1; omega
  refine ⟨test.1,bonsai_forest_transform_injective hA hB e ?_⟩
  intro z hz
  have g := test.2 z hz
  rw [BonsaiWindow.tr_eq p z hz,BonsaiWindow.tr_eq v z hz,e] at g
  exact mul_left_cancel₀ (by simp [hz.ne']) g
