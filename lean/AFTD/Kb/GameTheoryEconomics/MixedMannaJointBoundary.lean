import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo

/-!
# mixed_manna_joint_boundary

Topic: fair_division   Node: e9309ada7166

Provenance: original. Related work: OP-13, arXiv:1807.10684. Projects all failures toward each target onto the utilities of the other two agents. Uses the paired allocation theorem with each choice of the outsider.

Three agents have signed additive real utilities on m items. A failure from i toward j means i envies j even after any one deletion from the two bundles. A joint boundary is a vector q of three real thresholds such that for each target j some allocation witnessing a failure toward j meets both other agents’ own utility thresholds, but no allocation witnessing any failure toward j strictly beats both of those thresholds. For every such profile, either there exists a complete allocation that is EF1 and Pareto optimal or there is a joint boundary q with no complete allocation strictly beating all three thresholds.
-/

namespace MannaBoundary
open Finset
variable {A : Type} [Fintype A]

theorem chooseMax (P : A → Prop) (f : A → ℝ) (he : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  classical
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb,h⟩ := exists_max_image (univ.filter P) f
    ⟨a, mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => h c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

def touches (P : A → Prop) (x y : A → ℝ) (s t : ℝ) : Prop :=
  (∃ a, P a ∧ s ≤ x a ∧ t ≤ y a) ∧
    ∀ a, P a → s < x a → y a ≤ t

def linked (P Q : A → Prop) (x y : A → ℝ) : Prop :=
  ∀ a, (∃ b, P b ∧ x a ≤ x b) ∨ ∃ c, Q c ∧ y a ≤ y c

theorem sweep (P Q R : A → Prop) (x y z : A → ℝ)
    (hp : ∃ a, P a) (hq : ∃ a, Q a) (hr : ∃ a, R a)
    (yz : linked P Q y z) (xz : linked P R x z) (xy : linked Q R x y) :
    ∃ s t u, touches P x y s t ∧ touches Q x z s u ∧ touches R y z t u := by
  classical
  let G := fun c : A × A => P c.1 ∧ Q c.2 ∧ ∀ d, R d → y c.1 < y d → z d ≤ z c.2
  obtain ⟨p,hp,pm⟩ := chooseMax P y hp
  obtain ⟨r,hr',rm⟩ := chooseMax Q z hq
  have hpr : G (p,r) := by
    refine ⟨hp,hr',?_⟩
    intro d _ h
    rcases yz d with ⟨b,hb,le⟩|⟨b,hb,le⟩
    · exact (h.not_ge (le.trans (pm _ hb))).elim
    exact le.trans (rm _ hb)
  obtain ⟨⟨a,b⟩,⟨pa,qb,nr⟩,best⟩ := chooseMax G (fun c => min (x c.1) (x c.2)) ⟨_,hpr⟩
  let s := min (x a) (x b)
  have al : s ≤ x a := min_le_left _ _
  have bl : s ≤ x b := min_le_right _ _
  obtain ⟨a',⟨pa',al'⟩,amax⟩ :=
    chooseMax (fun d => P d ∧ s ≤ x d) y ⟨a,pa,al⟩
  obtain ⟨b',⟨qb',bl'⟩,bmax⟩ :=
    chooseMax (fun d => Q d ∧ s ≤ x d) z ⟨b,qb,bl⟩
  have stop (d : A) (hd : R d) (hy : y a' < y d) (hz : z b' < z d) : False :=
    hz.not_ge ((nr d hd ((amax a ⟨pa,al⟩).trans_lt hy)).trans (bmax b ⟨qb,bl⟩))
  let Y := fun d => P d ∧ s < x d
  let Z := fun d => Q d ∧ s < x d
  let T := fun e => R e ∧ (∀ d, Y d → y d ≤ y e) ∧ (∀ d, Z d → z d ≤ z e)
  have ht : ∃ e, T e := by
    by_cases hy : ∃ d, Y d
    · obtain ⟨f,hf,fm⟩ := chooseMax Y y hy
      by_cases hz : ∃ d, Z d
      · obtain ⟨g,hg,gm⟩ := chooseMax Z z hz
        have hfg : ¬ G (f,g) := fun h => (lt_min hf.2 hg.2).not_ge (best (f,g) h)
        have nd : ¬ ∀ d, R d → y f < y d → z d ≤ z g :=
          fun h => hfg ⟨hf.1,hg.1,h⟩
        push Not at nd
        obtain ⟨e,he,ey,ez⟩ := nd
        exact ⟨e,he,fun d hd => (fm d hd).trans ey.le,fun d hd => (gm d hd).trans ez.le⟩
      rcases xy f with ⟨e,he,le⟩|⟨e,he,le⟩
      · exact (hz ⟨e,he,hf.2.trans_le le⟩).elim
      exact ⟨e,he,fun d hd => (fm d hd).trans le,fun d hd => (hz ⟨d,hd⟩).elim⟩
    by_cases hz : ∃ d, Z d
    · obtain ⟨g,hg,gm⟩ := chooseMax Z z hz
      rcases xz g with ⟨e,he,le⟩|⟨e,he,le⟩
      · exact (hy ⟨e,he,hg.2.trans_le le⟩).elim
      exact ⟨e,he,fun d hd => (hy ⟨d,hd⟩).elim,fun d hd => (gm d hd).trans le⟩
    obtain ⟨e,he⟩ := hr
    exact ⟨e,he,fun d hd => (hy ⟨d,hd⟩).elim,fun d hd => (hz ⟨d,hd⟩).elim⟩
  obtain ⟨e,⟨he,fy,fz⟩,top⟩ :=
    chooseMax T (fun d => min (y a') (y d) + min (z b') (z d)) ht
  have hy (d) (hd : Y d) : y d ≤ min (y a') (y e) :=
    le_min (amax d ⟨hd.1,hd.2.le⟩) (fy d hd)
  have hz (d) (hd : Z d) : z d ≤ min (z b') (z e) :=
    le_min (bmax d ⟨hd.1,hd.2.le⟩) (fz d hd)
  refine ⟨s, min (y a') (y e), min (z b') (z e), ⟨⟨a',pa',al',min_le_left _ _⟩,?_⟩,
    ⟨⟨b',qb',bl',min_le_left _ _⟩,?_⟩, ⟨e,he,min_le_right _ _,min_le_right _ _⟩,?_⟩
  · exact fun d hd h => hy d ⟨hd,h⟩
  · exact fun d hd h => hz d ⟨hd,h⟩
  intro d hd dy
  by_contra! dz
  have htop := top d ⟨hd,fun g hg => (hy g hg).trans dy.le,fun g hg => (hz g hg).trans dz.le⟩
  rcases le_or_gt (y a') (y e) with u|u
  · have hy' : y a' < y d := by simpa only [min_eq_left u] using dy
    have hz' := le_of_not_gt (fun q => stop d hd hy' q)
    rw [min_eq_left u, min_eq_left hy'.le, min_eq_right hz'] at htop
    exact (add_lt_add_of_le_of_lt le_rfl dz).not_ge htop
  have hlt : min (y a') (y e) < min (y a') (y d) :=
    lt_min ((min_le_right _ _).trans_lt u) dy
  exact (add_lt_add_of_lt_of_le hlt (le_min (min_le_left _ _) dz.le)).not_ge htop

end MannaBoundary

namespace MannaBoundary
open Finset MixedManna MannaSplit
variable {m : ℕ}
abbrev Agent := Fin 3
abbrev Profile (m : ℕ) := Agent → Fin m → ℝ
noncomputable abbrev own (v : Profile m) (i : Agent) (A : Assignment m) := value v A i i
def receives (v : Profile m) (j : Agent) (A : Assignment m) := ∃ i, fails v A i j

theorem bundle_relabel (e : Equiv.Perm Agent) (A : Assignment m) (i : Agent) :
    allocation_bundle (e ∘ A) (e i) = allocation_bundle A i := by
  ext x
  simp [allocation_bundle]

theorem utility_relabel (v : Profile m) (e : Equiv.Perm Agent) (A : Assignment m) (i : Agent) :
    own v (e i) (e ∘ A) = own (v ∘ e) i A := by
  simp only [own,value,bundle_relabel,Function.comp_apply]

theorem rename_back (v : Profile m) (e : Equiv.Perm Agent) (A : Assignment m) (i : Agent) :
    own (v ∘ e) i (e.symm ∘ A) = own v (e i) A := by
  rw [← utility_relabel v e]
  simp [Function.comp_def]

theorem hit (v : Profile m) (hn : ¬ ∃ a, fair v a ∧ efficient v a) (k : Agent) :
    ∃ A, receives v k A := by
  let e := Equiv.swap k 2
  let w := v ∘ e
  have ek : e 2 = k := Equiv.swap_apply_right _ _
  obtain ⟨A,_,top⟩ := chooseMax (fun _ : Assignment m => True) (own w 2) ⟨fun _ => 0,trivial⟩
  obtain ⟨B,hz,po,_,ab⟩ := mixed_manna_ef1_pair_at_every_floor m w (own w 2 A) ⟨A,le_rfl⟩
  have hb : efficient v (e ∘ B) := by
    rintro ⟨D,hd,i,hi⟩
    apply po
    refine ⟨e.symm ∘ D,?_,e.symm i,?_⟩
    · change ∀ j, own (v ∘ e) j B ≤ own (v ∘ e) j (e.symm ∘ D)
      intro j
      rw [rename_back,← utility_relabel v e]
      exact hd _
    change own (v ∘ e) (e.symm i) B < own (v ∘ e) (e.symm i) (e.symm ∘ D)
    rw [rename_back,← utility_relabel v e,e.apply_symm_apply]
    exact hi
  have nf : ¬ fair v (e ∘ B) := fun h => hn ⟨_,h,hb⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨s,t,h⟩ := nf
  obtain ⟨i,rfl⟩ := e.surjective s
  obtain ⟨j,rfl⟩ := e.surjective t
  have fail : fails w B i j := by
    change fails v (e ∘ B) (e i) (e j) at h
    simpa only [fails,value,bundle_relabel,w,Function.comp_apply] using h
  by_cases i2 : i = 2
  · subst i
    have high := (top (Equiv.swap 2 j ∘ B) trivial).trans hz
    have eq : allocation_bundle (Equiv.swap 2 j ∘ B) 2 = allocation_bundle B j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap 2 j) B j
    change value w (Equiv.swap 2 j ∘ B) 2 2 ≤ value w B 2 2 at high
    unfold value at high
    rw [eq] at high
    exact (fail.1.not_ge high).elim
  by_cases j2 : j = 2
  · subst j
    rw [← ek]
    exact ⟨e ∘ B,e i,h⟩
  have good := ab i j i2 j2
  rcases good with g|⟨x,hx,g⟩
  · exact (fail.1.not_ge g).elim
  exact ((fail.2 x hx).not_ge g).elim

theorem raise_own (v : Profile m) (B : Assignment m) (i j k : Agent)
    (hi : i ≠ k) (hj : j ≠ k) (f : fails v B i j) :
    ∃ C, own v i B < own v i C ∧ own v k B = own v k C := by
  refine ⟨Equiv.swap i j ∘ B,?_,?_⟩
  · have eq : allocation_bundle (Equiv.swap i j ∘ B) i = allocation_bundle B j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) B j
    simp only [own,value,eq]
    exact f.1
  have eq : allocation_bundle (Equiv.swap i j ∘ B) k = allocation_bundle B k := by
    simpa only [Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm] using bundle_relabel (Equiv.swap i j) B k
  simp only [own,value,eq]

theorem link (v : Profile m) (hn : ¬ ∃ a, fair v a ∧ efficient v a)
    (i j : Agent) (ne : i ≠ j) :
    linked (receives v j) (receives v i) (own v i) (own v j) := by
  intro A
  let P := fun D => own v i A ≤ own v i D ∧ own v j A ≤ own v j D
  obtain ⟨B,hb,hmax⟩ := chooseMax P (fun D => own v i D + own v j D) ⟨A,le_rfl,le_rfl⟩
  obtain ⟨C,hp,le⟩ := improve v B
  have ic : own v i A ≤ own v i C := hb.1.trans (le i)
  have jc : own v j A ≤ own v j C := hb.2.trans (le j)
  have nf : ¬ fair v C := fun h => hn ⟨_,h,hp⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨s,t,h⟩ := nf
  change fails v C s t at h
  by_cases tj : t = j
  · subst t; exact Or.inl ⟨C,⟨s,h⟩,ic⟩
  by_cases ti : t = i
  · subst t; exact Or.inr ⟨C,⟨s,h⟩,jc⟩
  have st : s ≠ t := by rintro rfl; exact lt_irrefl _ h.1
  have ij : s = i ∨ s = j := by unfold Agent at *; omega

  have le'' : own v i B + own v j B ≤ own v i C + own v j C := add_le_add (le i) (le j)
  rcases ij with e|e
  · subst s
    obtain ⟨D,di,dj⟩ := raise_own v C i t j ne tj h
    exact ((add_lt_add_of_lt_of_le di dj.le).not_ge
      ((hmax D ⟨ic.trans di.le,jc.trans dj.le⟩).trans le'')).elim
  subst s
  obtain ⟨D,dj,di⟩ := raise_own v C j t i ne.symm ti h
  exact ((add_lt_add_of_le_of_lt di.le dj).not_ge
    ((hmax D ⟨ic.trans di.le,jc.trans dj.le⟩).trans le'')).elim

end MannaBoundary

namespace MannaBoundary
open MixedManna MannaSplit
variable {m : ℕ}
def rim (v : Profile m) (q : Agent → ℝ) (j : Agent) : Prop :=
  (∃ A i, fails v A i j ∧ ∀ k, k ≠ j → q k ≤ own v k A) ∧
  ∀ A i, fails v A i j → ¬ ∀ k, k ≠ j → q k < own v k A

theorem at_rim (v : Profile m) (q : Agent → ℝ) (i j k : Agent)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : touches (receives v j) (own v i) (own v k) (q i) (q k)) :
    rim v q j := by
  obtain ⟨⟨A,⟨s,hs⟩,hi,hk⟩,h⟩ := h
  refine ⟨⟨A,s,hs,?_⟩,?_⟩
  · intro l hl
    have h' : l = i ∨ l = k := by unfold Agent at *; omega
    rcases h' with rfl|rfl
    · exact hi
    exact hk
  intro B a hb g
  exact (g k jk.symm).not_ge (h B ⟨a,hb⟩ (g i ij))

end MannaBoundary
open MannaBoundary MixedManna MannaSplit

theorem mixed_manna_joint_boundary (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    (∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A) ∨
    ∃ q : Fin 3 → ℝ, (∀ j, MannaBoundary.rim v q j) ∧
      ¬ ∃ A, ∀ i, q i < MixedManna.value v A i i := by
  by_cases hn : ∃ a, fair v a ∧ efficient v a
  · exact Or.inl hn
  obtain ⟨s,t,u,h2,h1,h0⟩ :=
    sweep (receives v 2) (receives v 1) (receives v 0) (own v 0) (own v 1) (own v 2)
      (hit v hn 2) (hit v hn 1) (hit v hn 0)
      (link v hn 1 2 (by decide)) (link v hn 0 2 (by decide)) (link v hn 0 1 (by decide))
  let q : Fin 3 → ℝ := ![s,t,u]
  have all : ∀ j, rim v q j := by
    intro j
    change Fin 3 at j
    fin_cases j
    · exact at_rim v q 1 0 2 (by decide) (by decide) (by decide) h0
    · exact at_rim v q 0 1 2 (by decide) (by decide) (by decide) h1
    exact at_rim v q 0 2 1 (by decide) (by decide) (by decide) h2
  refine Or.inr ⟨q,all,?_⟩
  rintro ⟨A,ha⟩
  obtain ⟨B,hb,le⟩ := improve v A
  have nf : ¬ fair v B := fun h => hn ⟨B,h,hb⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨i,j,h⟩ := nf
  exact (all j).2 B i h (fun k _ => (ha k).trans_le (le k))
