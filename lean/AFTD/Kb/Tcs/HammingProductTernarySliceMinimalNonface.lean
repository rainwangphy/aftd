import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductOddCechFacesEqTubeDownclosure
import AFTD.Kb.Tcs.HammingProductCechFaces
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# hamming_product_ternary_slice_minimal_nonface

Topic: combinatorics   Node: 1edd217ec844

Provenance: helper lemma. AFTD follow-up OP-2958 on finite Hamming products, building on arXiv:2607.17261 Theorem 2.2 and arXiv:2212.05871 Lemma 2.2.

In the ternary product of k+1 coordinates at scale 2k+1 there is a minimal nonface on (k+1)2^k+2 vertices. Every one-point deletion admits an adjacent-center tube cover.
-/

open Finset
namespace HammingTernaryBoundary
abbrev W (k : ℕ) := Fin (k+1) → Fin 3
abbrev Label (k : ℕ) := (Fin (k+1) × (Fin k → Fin 2)) ⊕ Fin 2
def bit (a : Fin 2) : Fin 3 := a.castSucc
theorem bit_ne (a : Fin 2) : bit a ≠ 2 := by fin_cases a <;> decide
theorem bit_inj : Function.Injective bit := by intro a b h; exact Fin.ext (congrArg (fun z : Fin 3 => z.val) h)
theorem bit_exists (z : Fin 3) (hz : z ≠ 2) : ∃ b, bit b = z := by
  fin_cases z
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact (hz rfl).elim

def spike {k : ℕ} (j : Fin (k+1)) (b : Fin k → Fin 2) : W k :=
  j.insertNth (α := fun _ => Fin 3) 2 (fun i => bit (b i))
theorem spike_iff {k : ℕ} (j : Fin (k+1)) (b : Fin k → Fin 2) (i : Fin (k+1)) :
    spike j b i = 2 ↔ i=j := by
  induction i using Fin.succAboveCases j with
  | x => simp [spike]
  | p i => simp [spike,bit_ne,Fin.succAbove_ne]

def word {k : ℕ} : Label k → W k
  | .inl (j,b) => spike j b
  | .inr b => fun _ => bit b

theorem word_inj (k : ℕ) : Function.Injective (word (k:=k)) := by
  rintro (⟨j,b⟩|b) (⟨i,c⟩|c) he
  · change spike j b = spike i c at he
    have hji : j=i := (spike_iff i c j).mp ((congrFun he j).symm.trans ((spike_iff j b j).mpr rfl))
    subst i
    have hbc : b=c := by
      funext z
      apply bit_inj
      simpa [spike] using congrFun he (j.succAbove z)
    subst c; rfl
  · exact (bit_ne c ((congrFun he j).symm.trans ((spike_iff j b j).mpr rfl))).elim
  · exact (bit_ne b ((congrFun he i).trans ((spike_iff i c i).mpr rfl))).elim
  · have hbc : b=c := bit_inj (congrFun he 0)
    subst c; rfl

def support (k : ℕ) := (univ : Finset (Label k)).image word
theorem card_support (k : ℕ) : (support k).card = (k+1)*2^k+2 := by
  rw [support,card_image_of_injective _ (word_inj k)]
  simp [Label,Fintype.card_fun]

theorem mem_support {k : ℕ} (w : W k) : w ∈ support k ↔
    (∃ j, w j=2 ∧ ∀ i, i ≠ j → w i ≠ 2) ∨ (∃ b : Fin 2, ∀ i, w i=bit b) := by
  simp only [support,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨(⟨j,b⟩|b),rfl⟩
    · exact Or.inl ⟨j,(spike_iff j b j).mpr rfl,fun i hi => mt (spike_iff j b i).mp hi⟩
    · exact Or.inr ⟨b,fun _ => rfl⟩
  · rintro (⟨j,hj,hrest⟩|⟨b,hb⟩)
    · choose b hb using fun z : Fin k => bit_exists _ (hrest (j.succAbove z) (Fin.succAbove_ne j z))
      refine ⟨.inl (j,b),?_⟩
      funext i
      induction i using Fin.succAboveCases j with
      | x => simpa [word,spike] using hj.symm
      | p i => simpa [word,spike] using hb i
    · exact ⟨.inr b,funext fun i => (hb i).symm⟩

theorem close_iff {k : ℕ} (u w : W k) : hammingDist u w ≤ k ↔ ∃ i, w i=u i := by
  classical
  let S := univ.filter fun i => u i ≠ w i
  have hfin : (univ : Finset (Fin (k+1))).card=k+1 := by simp
  change S.card ≤ k ↔ _
  constructor
  · intro h
    by_contra! hne
    have he : S=univ := eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _, Ne.symm (hne i)⟩
    rw [he,hfin] at h; omega
  · rintro ⟨i,hi⟩
    have hs : S ⊆ univ.erase i := by
      intro j hj; refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl; exact (mem_filter.mp hj).2 hi.symm
    simpa [hfin] using card_le_card hs

theorem adjacent {k : ℕ} {u v : W k} (j : Fin (k+1)) (h : ∀ i, i ≠ j → u i=v i) : hammingDist u v ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi l hl
  have h' (a : Fin (k+1)) (ha : u a ≠ v a) : a=j := by by_contra hh; exact ha (h a hh)
  exact (h' i (mem_filter.mp hi).2).trans (h' l (mem_filter.mp hl).2).symm

theorem pivot {k : ℕ} (u v : W k) (ha : hammingDist u v ≤ 1) : ∃ j, ∀ i, i ≠ j → u i=v i := by
  by_cases h : ∃ j, u j ≠ v j
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,fun i hi => ?_⟩
    by_contra hne
    exact hi (Finset.card_le_one.mp ha i (mem_filter.mpr ⟨mem_univ _,hne⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  · push_neg at h
    exact ⟨0,fun i _ => h i⟩

def avoid (a : Fin 3) : Fin 3 := if a=0 then 1 else 0
theorem avoid_ne : ∀ a, avoid a ≠ a ∧ avoid a ≠ 2 := by decide
theorem other : ∀ a b : Fin 3, ∃ z, z ≠ a ∧ z ≠ b := by decide
theorem binary_unique : ∀ x y : Fin 3, x ≠ 2 → y ≠ 2 → x ≠ avoid y → x=y := by decide

theorem missed {k : ℕ} (u v : W k) (ha : hammingDist u v ≤ 1) :
    ∃ w ∈ support k, (∀ i,w i ≠ u i) ∧ (∀ i,w i ≠ v i) := by
  obtain ⟨j,hj⟩ := pivot u v ha
  obtain ⟨z,hzu,hzv⟩ := other (u j) (v j)
  have hv (w : W k) (hw : ∀ i,w i ≠ u i) (h : w j ≠ v j) : ∀ i,w i ≠ v i := by
    intro i; by_cases hi : i=j
    · simpa [hi] using h
    · rw [← hj i hi]; exact hw i
  by_cases h2 : z=2
  · subst z
    let w : W k := fun i => if i=j then 2 else avoid (u i)
    have hw (i) : w i ≠ u i := by
      by_cases hi : i=j
      · subst i; simpa [w] using hzu
      · simpa [w,hi] using (avoid_ne (u i)).1
    refine ⟨w,(mem_support w).mpr (Or.inl ⟨j,by simp [w],fun i hi => by simpa [w,hi] using (avoid_ne (u i)).2⟩),
      hw,hv w hw (by simpa [w] using hzv)⟩
  · obtain ⟨b,hb⟩ := bit_exists z h2
    by_cases h : ∃ a, z=u a
    · obtain ⟨a,ha⟩ := h
      have haj : a ≠ j := fun hh => hzu (hh ▸ ha)
      let w : W k := fun i => if i=a then 2 else if i=j then z else avoid (u i)
      have hw (i) : w i ≠ u i := by
        by_cases hi : i=a
        · subst i; simpa [w,← ha] using Ne.symm h2
        · by_cases hij : i=j
          · subst i; simpa [w,Ne.symm haj] using hzu
          · simpa [w,hi,hij] using (avoid_ne (u i)).1
      refine ⟨w,(mem_support w).mpr (Or.inl ⟨a,by simp [w],?_⟩),hw,hv w hw (by simpa [w,Ne.symm haj] using hzv)⟩
      intro i hi
      by_cases hij : i=j
      · simpa [w,hi,hij,Ne.symm haj] using h2
      · simpa [w,hi,hij] using (avoid_ne (u i)).2
    · push_neg at h
      exact ⟨fun _ => z,(mem_support _).mpr (Or.inr ⟨b,fun _ => hb.symm⟩),h,hv _ h hzv⟩

theorem private_centers {k : ℕ} (w : W k) (hw : w ∈ support k) :
    ∃ u v : W k, hammingDist u v ≤ 1 ∧ ∀ y ∈ support k, (∀ i,y i ≠ u i) → (∀ i,y i ≠ v i) → y=w := by
  rcases (mem_support w).mp hw with ⟨j,hj,hwb⟩|⟨b,hb⟩
  · let u : W k := fun i => if i=j then 0 else avoid (w i)
    let v : W k := fun i => if i=j then 1 else avoid (w i)
    refine ⟨u,v,adjacent j (by intro i hi; simp [u,v,hi]),?_⟩
    intro y hy hu hv
    have hyj : y j=2 := by
      have h0 : y j ≠ 0 := by simpa [u] using hu j
      have h1 : y j ≠ 1 := by simpa [v] using hv j
      apply (show ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a=2 by decide) _ h0 h1
    rcases (mem_support y).mp hy with ⟨a,ha,hs⟩|⟨c,hc⟩
    · have he : j=a := by by_contra hn; exact hs j hn hyj
      subst a
      funext i; by_cases hi : i=j
      · subst i; exact hyj.trans hj.symm
      · exact binary_unique _ _ (hs i hi) (hwb i hi) (by simpa [u,hi] using hu i)
    · exact (bit_ne c ((hc j).symm.trans hyj)).elim
  · let j : Fin (k+1) := 0
    let u : W k := fun i => if i=j then avoid (bit b) else 2
    let v : W k := fun _ => 2
    refine ⟨u,v,adjacent j (by intro i hi; simp [u,v,hi]),?_⟩
    intro y hy hu hv
    rcases (mem_support y).mp hy with ⟨a,ha,_⟩|⟨c,hc⟩
    · exact (hv a ha).elim
    · have he : y j = bit b := binary_unique _ _ (hv j) (bit_ne _) (by simpa [u] using hu j)
      exact funext fun i => (hc i).trans (((hc j).symm.trans he).trans (hb i).symm)

end HammingTernaryBoundary

open HammingTernaryBoundary HammingOddGenerators

theorem hamming_product_ternary_slice_minimal_nonface (k : ℕ) :
    ∃ M : Finset (Fin (k+1) → Fin 3), M.card = (k+1)*2^k+2 ∧
      M ∉ hamming_product_cech_faces (fun _ : Fin (k+1) => 3) (2*k+1) ∧
      ∀ w ∈ M, M.erase w ∈ hamming_product_cech_faces (fun _ : Fin (k+1) => 3) (2*k+1) := by
  refine ⟨support k,card_support k,?_,?_⟩
  · rw [face]
    rintro ⟨u,v,ha,hh⟩
    obtain ⟨w,hw,hu,hv⟩ := missed u v ha
    rcases (mem_tube k u v w).mp (hh hw) with h|h
    · obtain ⟨i,hi⟩ := (close_iff u w).mp h; exact hu i hi
    · obtain ⟨i,hi⟩ := (close_iff v w).mp h; exact hv i hi
  · intro w hw
    obtain ⟨u,v,ha,h⟩ := private_centers w hw
    apply (face _ _).mpr
    refine ⟨u,v,ha,?_⟩
    intro y hy
    rw [mem_tube,close_iff,close_iff]
    by_contra! hh
    exact (mem_erase.mp hy).1 (h y (mem_erase.mp hy).2 hh.1 hh.2)
