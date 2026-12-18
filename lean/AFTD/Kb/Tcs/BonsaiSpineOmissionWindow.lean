import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineOmissionRay
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiMarkedForestWindow
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiOmissionIntegralRay
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiSpinePowerRigidity
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFiniteTransportPrefixes
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt

/-!
# bonsai_spine_omission_window

Topic: combinatorics   Node: 13eeccf47f11

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For any D, some K works for every pair of exterior weights from the finite set for D, each with a regular reflecting list, and for marked induced forests of component size at most D. Assume equal total sizes at least K including exterior, marks and forest. If the weighted omission integrals at total size plus one agree through K, the marks and ordered lists agree and there is a bijection of the induced forests preserving and reflecting ancestry.
-/

namespace BonsaiScope
open Polynomial Finset BonsaiCrown BonsaiWindow BonsaiMenu BonsaiMark BonsaiSpine
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
local notation "P" => Polynomial (Polynomial ℚ)
local notation "S" => Polynomial (Polynomial ℝ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
local notation "w" => BonsaiJet.weight
local notation "bl" => BonsaiJet.block
variable {r : ℕ} {F : Fin r → P} {d : Fin r → ℕ}
    {g h : P} {u v : ℕ}

lemma fixedRay (sg : specs g u) (sh : specs h v)
    (hd : ∀ i, 0 < d i) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j)
    (n : ℕ → ℕ) (inc : StrictMono n) (a b : ℕ → Fin r → ℕ)
    (size : ∀ i, i < n i ∧ u+w d (a i)+1=n i ∧ v+w d (b i)+1=n i)
    (matchesAt : ∀ i j, j ≤ i →
        (bonsai_omission_integral (n i) (g * bl F (a i))).coeff j =
        (bonsai_omission_integral (n i) (h * bl F (b i))).coeff j) :
    ∃ i j : ℕ, i < j ∧ a i ≤ a j ∧ b i ≤ b j ∧ ∀ m : ℕ,
      let N := n i + m*(n j-n i)
      ∀ k < N, (bonsai_omission_integral N (g * (bl F (a i) * bl F (a j-a i)^m))).coeff k =
        (bonsai_omission_integral N (h * (bl F (b i) * bl F (b j-b i)^m))).coeff k := by
  let H : Fin (r+2) → P := Fin.cons g (Fin.cons h F)
  let D := extN u (extN v d)
  let A := fun i => extN 1 (extN 0 (a i))
  let B := fun i => extN 0 (extN 1 (b i))
  have info (t : Fin (r+2)) : (H t).map (evalRingHom (0:ℚ)) = 1 ∧
      (H t).natDegree ≤ D t ∧ ∀ j, ((σ (H t)).coeff j).natDegree ≤ j := by
    cases t using Fin.cases with
    | zero => simpa [H,D,extN] using And.intro sg.1 (And.intro sg.2.1 sg.2.2.2)
    | succ t =>
      cases t using Fin.cases with
      | zero => simpa [H,D,extN] using And.intro sh.1 (And.intro sh.2.1 sh.2.2.2)
      | succ t => simpa [H,D,extN] using And.intro (hF t) (And.intro (de t) (tri t))
  have sa (i) : w D (A i) + 1 = n i := by
    simpa [BonsaiJet.weight,D,A,extN,Fin.sum_univ_succ] using (size i).2.1
  have sb (i) : w D (B i) + 1 = n i := by
    simpa [BonsaiJet.weight,D,B,extN,Fin.sum_univ_succ] using (size i).2.2
  have va (i) : bl H (A i) = g * bl F (a i) := by
    simp [BonsaiJet.block,H,A,extN,Fin.prod_univ_succ]
  have vb (i) : bl H (B i) = h * bl F (b i) := by
    simp [BonsaiJet.block,H,B,extN,Fin.prod_univ_succ]
  have vc (i j) : bl H (A j-A i) = bl F (a j-a i) := by
    simp [BonsaiJet.block,H,A,extN,Fin.prod_univ_succ]
  have vd (i j) : bl H (B j-B i) = bl F (b j-b i) := by
    simp [BonsaiJet.block,H,B,extN,Fin.prod_univ_succ]
  have bounded (a : Fin r → ℕ) (x y : ℕ) (p : x ≤ 1) (q : y ≤ 1) (N : ℕ) (ln : 1 ≤ N)
      (s : w d a < N) : ∀ t, extN x (extN y a) t ≤ N := by
    intro t
    cases t using Fin.cases with
    | zero => simpa [extN] using p.trans ln
    | succ t =>
      cases t using Fin.cases with
      | zero => simpa [extN] using q.trans ln
      | succ t => simpa [extN] using BonsaiJet.vector_limit d a hd s t
  have hf := fun i => (info i).1
  have bd := fun i => (info i).2.1
  have t := bonsai_transport_extract_ray H hf n inc A B (fun i => by
    obtain ⟨l,r,s⟩ := size i
    exact ⟨l,bounded _ 1 0 le_rfl (by decide) _ (by omega) (by omega),
      bounded _ 0 1 (by decide) le_rfl _ (by omega) (by omega)⟩)
  obtain ⟨i,j,ij,ac,be,z⟩ := t (fun i k ki =>
    (BonsaiJet.read H D hf bd (fun l j _ => (info l).2.2 j) (A i) (B i)
      (sa i).le (sb i).le (ki.trans_lt (size i).1)).mp (by
        rw [va,vb]
        exact fun j hj => matchesAt i j (hj.trans ki)))
  refine ⟨i,j,ij,fun l => by simpa [A,extN] using ac l.succ.succ,
    fun l => by simpa [B,extN] using be l.succ.succ,?_⟩
  intro m N k hk
  obtain ⟨W,ok,all⟩ := z k
  have va' := BonsaiJet.weight_line D (A i) (A j) ac m
  have vb' := BonsaiJet.weight_line D (B i) (B j) be m
  have left : w D (fun l => A i l + m*(A j l-A i l)) < N := by
    rw [va']; unfold N; rw [←sa i,←sa j,Nat.add_sub_add_right]; omega
  have right : w D (fun l => B i l + m*(B j l-B i l)) < N := by
    rw [vb']; unfold N; rw [←sb i,←sb j,Nat.add_sub_add_right]; omega
  have t' := (BonsaiJet.read H D hf bd (fun l j _ => (info l).2.2 j) _ _
    left right hk).mpr ⟨W,ok,all m⟩ k le_rfl
  rwa [block_step,block_step,va,vb,vc,vd,mul_assoc g,mul_assoc h] at t'

lemma extWeight (d a : Fin r → ℕ) (s : ℕ) : w (extN 1 d) (extN s a) = s+w d a := by
  simp [BonsaiJet.weight,extN,Fin.sum_univ_succ]
lemma extBlock (F : Fin r → P) (a : Fin r → ℕ) (s : ℕ) : bl (extF F) (extN s a) =
    addMarked s (bl F a) := by
  simp [extF,extN,BonsaiJet.block,Fin.prod_univ_succ,addMarked]
lemma extSub (F : Fin r → P) (a b : Fin r → ℕ) (s t : ℕ) :
    bl (extF F) (extN t b - extN s a) = addMarked (t-s) (bl F (b-a)) := by
  simp [extF,extN,BonsaiJet.block,Fin.prod_univ_succ,addMarked]


def goodAt (g h : P) (u v : ℕ) (F : Fin r → P) (d : Fin r → ℕ)
    (s t : ℕ) (a b : Fin r → ℕ) : Prop :=
  ∀ (L M : List S), reg L → reg M → reflects g u L → reflects h v M →
    s=t ∧ L=M ∧ w d a=w d b ∧ ∀ z : ℝ, 0 < z → tr F d a z = tr F d b z

lemma compare {a b c e : Fin r → ℕ} {s t x y : ℕ} (sg : specs g u) (sh : specs h v)
    (avail : available F d c e) (ac : extN s a ≤ extN x c) (be : extN t b ≤ extN y e)
    (eq : u+(s+w d a) = v+(t+w d b)) (eq' : u+(x+w d c) = v+(y+w d e))
    (l : u+(s+w d a) < u+(x+w d c))
    (p : ∀ m : ℕ, let N := u+(s+w d a)+1 + m*(u+(x+w d c)+1-(u+(s+w d a)+1))
      ∀ j < N, (bonsai_omission_integral N
        (g * (bl (extF F) (extN s a) * bl (extF F) (extN x c-extN s a)^m))).coeff j =
        (bonsai_omission_integral N
        (h * (bl (extF F) (extN t b) * bl (extF F) (extN y e-extN t b)^m))).coeff j) :
    goodAt g h u v F d s t a b := by
  intro L M rl rm rg rh
  have su : s ≤ x := by simpa [extN] using ac 0
  have tv : t ≤ y := by simpa [extN] using be 0
  have aa : a ≤ c := fun i => by simpa [extN] using ac i.succ
  have bb : b ≤ e := fun i => by simpa [extN] using be i.succ
  obtain ⟨n,A,B,hA,hB,f,k⟩ := avail
  obtain ⟨U,hU⟩ := f (c-a) (fun i => Nat.sub_le _ _)
  obtain ⟨V,hV⟩ := f a aa
  obtain ⟨Y,hY⟩ := k (e-b) (fun i => Nat.sub_le _ _)
  obtain ⟨Z,hZ⟩ := k b bb
  let diff := u+(x+w d c)+1-(u+(s+w d a)+1)
  have du : x-s+U.card = diff := by
    rw [hU.1,wt_diff _ _ _ aa]
    have := BonsaiMenu.monotone d aa
    unfold diff; omega
  have dy : y-t+Y.card = diff := by
    rw [hY.1,wt_diff _ _ _ bb]
    have := BonsaiMenu.monotone d bb
    unfold diff; omega
  have dv : u+(s+V.card) = v+(t+Z.card) := by rw [hV.1,hZ.1,eq]
  have result : s=t ∧ L=M ∧ V.card=Z.card ∧
      ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
    have pos : 0 < x-s+U.card := by rw [du]; unfold diff; omega
    refine BonsaiFlow.readSpine hA hB sg sh rg rh rl rm _ _ _ _ (du.trans dy.symm) dv pos ?_
    intro m j hj
    have lhs := p m
    dsimp only at lhs
    simp_rw [extSub,extBlock] at lhs
    have N : u+(s+V.card) + m*(x-s+U.card)+1 = u+(s+w d a)+1 + m*diff := by
      rw [hV.1,du]; omega
    change (bonsai_omission_integral _ (g * (addMarked s (form A V) * addMarked (x-s) (form A U)^m))).coeff j =
      (bonsai_omission_integral _ (h * (addMarked t (form B Z) * addMarked (y-t) (form B Y)^m))).coeff j
    rw [N] at hj
    rw [←dv,←(du.trans dy.symm),N,hV.2,hU.2,hZ.2,hY.2]
    exact lhs _ hj
  obtain ⟨i,j,bz,test⟩ := result
  refine ⟨i,j,by rw [←hV.1,←hZ.1,bz],fun z hz => ?_⟩
  rw [tr_eq hV z hz,tr_eq hZ z hz,test z,bz]

def counter (g h : P) (u v : ℕ) (F : Fin r → P) (d : Fin r → ℕ)
    (s t : ℕ) (a b : Fin r → ℕ) (k : ℕ) :=
  k ≤ u+(s+w d a) ∧ u+(s+w d a) = v+(t+w d b) ∧ available F d a b ∧
  (∀ j ≤ k, (bonsai_omission_integral (u+(s+w d a)+1) (g * addMarked s (bl F a))).coeff j =
    (bonsai_omission_integral (u+(s+w d a)+1) (h * addMarked t (bl F b))).coeff j) ∧
  ¬ goodAt g h u v F d s t a b

lemma cut (sg : specs g u) (sh : specs h v)
    (hd : ∀ i, 0 < d i) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) :
    ∃ k, ∀ s t a b, ¬ counter g h u v F d s t a b k := by
  by_contra! fails
  choose s t a b c using fails
  let wt := fun k => u+(s k+w d (a k))
  obtain ⟨p,hp,hw⟩ := Filter.strictMono_subseq_of_id_le (u:=wt) (fun i => (c i).1)
  let N := fun i => u+(s (p i)+w d (a (p i)))+1
  have hs : StrictMono N := fun i j l => Nat.succ_lt_succ (hw l)
  obtain ⟨hd',hF',de',tri'⟩ := extend F d hd hF de tri
  obtain ⟨i,j,ij,ac,be,ray⟩ := fixedRay sg sh hd' hF' de' tri' N hs
    (fun i => extN (s (p i)) (a (p i))) (fun i => extN (t (p i)) (b (p i)))
    (fun i => ⟨Nat.lt_succ_of_le ((hp.id_le i).trans (c (p i)).1),by rw [extWeight],
      by rw [extWeight,←(c (p i)).2.1]⟩)
    (fun i j hj => by
      rw [extBlock,extBlock]
      exact (c (p i)).2.2.2.1 j (hj.trans (hp.id_le i)))
  apply (c (p i)).2.2.2.2
  exact BonsaiScope.compare sg sh (c (p j)).2.2.1 ac be (c (p i)).2.1 (c (p j)).2.1 (hw ij) ray

lemma allCut (D : ℕ) (hd : ∀ i, 0 < d i) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tri : ∀ i j, ((σ (F i)).coeff j).natDegree ≤ j) :
    ∃ K : ℕ, ∀ z ∈ (palette D) ×ˢ (palette D), ∀ s t a b,
      ¬ counter z.1.2 z.2.2 z.1.1 z.2.1 F d s t a b K := by
  let R := (palette D) ×ˢ (palette D)
  have fin : R.Finite := (palette_fin D).prod (palette_fin D)
  have parts (w' : ℕ × P) (l : w' ∈ palette D) : specs w'.2 w'.1 := by
    obtain ⟨n,A,ha,v,_,rfl⟩ := l
    exact spec ha v
  have sep (z) (hz : z ∈ R) := BonsaiScope.cut (parts _ hz.1) (parts _ hz.2) hd hF de tri
  letI : Fintype ↥R := fin.fintype
  choose k hk using fun z : R => sep z.val z.property
  refine ⟨∑ z, k z,?_⟩
  intro z hz s t a b bad
  let i : R := ⟨z,hz⟩
  have le : k i ≤ ∑ z, k z := single_le_sum (f:=k) (fun j _ => Nat.zero_le _) (mem_univ i)
  exact hk i s t a b ⟨le.trans bad.1,bad.2.1,bad.2.2.1,fun j l => bad.2.2.2.1 j (l.trans le),bad.2.2.2.2⟩
end
end BonsaiScope

theorem bonsai_spine_omission_window (D : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ (U V : Finset (Fin n)) (s t u v : ℕ) (g h : Polynomial (Polynomial ℚ))
        (L M : List (Polynomial (Polynomial ℝ))),
      (u,g) ∈ BonsaiCrown.palette D → (v,h) ∈ BonsaiCrown.palette D →
      BonsaiSpine.reg L → BonsaiSpine.reg M →
      BonsaiCrown.reflects g u L → BonsaiCrown.reflects h v M →
      u+(s+U.card) = v+(t+V.card) → K ≤ u+(s+U.card) →
      (∀ x ∈ U, {y | y ∈ U ∧ A x y}.ncard ≤ D) →
      (∀ x ∈ V, {y | y ∈ V ∧ B x y}.ncard ≤ D) →
      (∀ j ≤ K, (bonsai_omission_integral (u+(s+U.card)+1)
          (g * BonsaiMark.addMarked s (bonsai_forest_omissions A U))).coeff j =
        (bonsai_omission_integral (u+(s+U.card)+1)
          (h * BonsaiMark.addMarked t (bonsai_forest_omissions B V))).coeff j) →
      s=t ∧ L=M ∧ ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  classical
  obtain ⟨r,F,d,hd,hF,de,tri,all⟩ := BonsaiWindow.arrays D
  obtain ⟨k,pass⟩ := BonsaiScope.allCut D hd hF de tri
  refine ⟨k,?_⟩
  intro n A B hA hB U V s t u v g h L M gp hp rl rm rg rh eq lo l o hold
  obtain ⟨a,p,q⟩ := BonsaiWindow.realize (U:=U) (all hA) hA (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using l x hx)
  obtain ⟨b,y,w⟩ := BonsaiWindow.realize (U:=V) (all hB) hB (fun x hx => by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter] using o x hx)
  have test : BonsaiScope.goodAt g h u v F d s t a b := by
    by_contra ne
    apply pass ((u,g),(v,h)) ⟨gp,hp⟩ s t a b
    refine ⟨by rwa [←p.1],by rw [←p.1,←y.1,eq],⟨n,A,B,hA,hB,?_,?_⟩,?_,ne⟩
    · intro c j; obtain ⟨W,_,f⟩ := q c j; exact ⟨_,f⟩
    · intro c j; obtain ⟨W,_,f⟩ := w c j; exact ⟨_,f⟩
    rw [←p.1,←p.2,←y.2]
    exact hold
  obtain ⟨st,lm,sz,ok⟩ := test L M rl rm rg rh
  have e : U.card = V.card := p.1.trans (sz.trans y.1.symm)
  refine ⟨st,lm,bonsai_forest_transform_injective hA hB e ?_⟩
  intro z hz
  have m := ok z hz
  rw [BonsaiWindow.tr_eq p z hz,BonsaiWindow.tr_eq y z hz,e] at m
  exact mul_left_cancel₀ (by simp [hz.ne']) m
