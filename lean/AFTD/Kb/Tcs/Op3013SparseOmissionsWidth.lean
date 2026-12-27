import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover

/-!
# op_3013_sparse_omissions_width

Topic: automata   Node: 672fe2889030

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Section 5 and Appendix D.1.2. Progress presentations include the chain examples where each letter omits a single step, with arbitrarily many distinct letters.

Let L over a finite alphabet be recognized by folding a natural counter f from zero and accepting in F, with f advancing by at least one on every letter. Suppose F has maximum n, d<n is rejecting, the index is n+2, every letter misses some unit step before n, and each letter misses at most k unit steps at states strictly below d. Then the width of L is at most n+1 plus 77(k+1)n times the cube of the binary digit count of n.
-/

namespace GateWidth
variable {α : Type}

lemma classifiers (f : ℕ → α → ℕ) (n d k : ℕ) (hd : d < n)
    (hskip : ∀ a, ∃ i < n, f i a ≠ i+1)
    (hs : ∀ a, ((Finset.range d).filter fun i => f i a ≠ i+1).card ≤ k) :
    ∃ t ret : ℕ → α → ℕ, (∀ j a, 1 ≤ t j a ∧ t j a ≤ n ∧
      f (t j a-1) a ≠ t j a ∧ ret j a ≤ d) ∧
      (∀ a, ret 0 a = 0) ∧ ∀ a i, i < d → f i a ≠ i+1 →
        ∃ j ≤ k, t j a = i+1 ∧ ret j a = i+1 := by
  classical
  choose m hm hbad using hskip
  let S := fun a => (Finset.range d).filter fun i => f i a ≠ i+1
  let e := fun a => Fintype.equivFin ↥(S a)
  let t (j : ℕ) (a : α) := if h : j ≠ 0 ∧ j-1 < Fintype.card ↥(S a)
    then ((e a).symm ⟨j-1,h.2⟩).val+1 else m a+1
  let ret (j : ℕ) (a : α) := if j = 0 then 0 else min d (t j a)
  refine ⟨t,ret,?_,fun a => by simp [ret],?_⟩
  · intro j a
    have hr : ret j a ≤ d := by unfold ret; split <;> omega
    refine ⟨?_,?_,?_,hr⟩
    · unfold t
      split <;> omega
    · unfold t
      split
      next h =>
        have he := Finset.mem_range.mp (Finset.mem_filter.mp
          (((e a).symm ⟨j-1,h.2⟩).property)).1
        omega
      · exact hm a
    · unfold t
      split
      next h =>
        simpa using (Finset.mem_filter.mp (((e a).symm ⟨j-1,h.2⟩).property)).2
      · simpa using hbad a
  · intro a i hi hb
    let u : ↥(S a) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hb⟩⟩
    let j := (e a u).val+1
    have hj : j ≤ Fintype.card ↥(S a) := (e a u).isLt
    have hj' : j ≠ 0 := Nat.succ_ne_zero _
    have hv : t j a = i+1 := by
      rw [show t j a = ((e a).symm ⟨j-1,by omega⟩).val+1 from dif_pos ⟨hj',by omega⟩]
      have he : (⟨j-1,by omega⟩ : Fin (Fintype.card ↥(S a))) = e a u := Fin.ext rfl
      rw [he,Equiv.symm_apply_apply]
    refine ⟨j,hj.trans (by rw [Fintype.card_coe]; exact hs a),hv,?_⟩
    rw [show ret j a = min d (t j a) from if_neg hj',hv]
    omega

lemma classify_word (f : ℕ → α → ℕ) (t ret : ℕ → α → ℕ) (n d k : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (ht : ∀ j a, 1 ≤ t j a ∧ t j a ≤ n ∧ f (t j a-1) a ≠ t j a ∧ ret j a ≤ d)
    (h0 : ∀ a, ret 0 a = 0)
    (cov : ∀ a i, i < d → f i a ≠ i+1 → ∃ j ≤ k, t j a = i+1 ∧ ret j a = i+1)
    (w : List α) (hl : n < w.length)
    (ok : ∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
      p+n ≤ w.length+i → f i w[p] = i+1) :
    ∃ j ≤ k, ∃ e r D, Trigger f (t j) (ret j) w n d e r D := by
  classical
  obtain ⟨e,hL⟩ : ∃ e, w.length = n+e+1 := ⟨w.length-n-1,by omega⟩
  let B (z : ℕ) := z = e ∨ z = d ∨
      ∃ hz : n+e-z < w.length, f (d-z-1) w[n+e-z] ≠ d-z
  have ex : ∃ z, B z := ⟨e,Or.inl rfl⟩
  let x := Nat.find ex
  have xe : x ≤ e := Nat.find_min' ex (Or.inl rfl)
  have xd : x ≤ d := Nat.find_min' ex (Or.inr (Or.inl rfl))
  let r := d-x
  let D := e-x
  have he : r+e = d+D := by unfold r D; omega
  have hw : n+D < w.length := by unfold D; omega
  obtain ⟨j,hj,H⟩ : ∃ j ≤ k, D=0 ∨
      r ≤ t j w[n+D] ∧ ret j w[n+D] = r ∧ (t j w[n+D] ≤ d ∨ r = 0) := by
    by_cases hz : r = 0
    · exact ⟨0,by omega,Or.inr ⟨by omega,(h0 _).trans hz.symm,Or.inr hz⟩⟩
    rcases (show B x from Nat.find_spec ex) with hx|hx|⟨hidx,hb⟩
    · exact ⟨0,by omega,Or.inl (by unfold D; omega)⟩
    · unfold r at hz
      omega
    · have pos : r ≤ d := by unfold r; omega
      have hb' : f (r-1) w[n+D] ≠ r-1+1 := by
        rw [show r-1+1=r by omega]
        simpa only [show n+e-x=n+D by unfold D; omega] using hb
      obtain ⟨j,hj,h1,h2⟩ := cov w[n+D] (r-1) (by omega) hb'
      exact ⟨j,hj,Or.inr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  refine ⟨j,hj,e,r,D,hd,hf,fun a => (ht j a).2.2.2,hL,by unfold r; omega,
    by omega,?_,?_,?_,H.imp_right (fun h => ⟨hw,h⟩)⟩
  · exact fun i hi hir => ok i i hi (by omega) le_rfl (by omega)
  · intro p hp
    obtain ⟨hm,hM,hb,_⟩ := ht j w[p]
    refine ⟨hM,?_⟩
    by_contra! h
    have := ok (t j w[p]-1) p hp (by omega) (by omega) (by omega)
    omega
  · intro i hi h
    unfold D at h
    by_contra fail
    have hix : n+e-(n+e-i) = i := by omega
    have xle : x ≤ n+e-i := Nat.find_min' ex (Or.inr (Or.inr ⟨by omega,by
      simpa only [hix,show d-(n+e-i)-1 = d+i-w.length by omega,
        show d-(n+e-i) = d+i-w.length+1 by omega,Nat.add_sub_cancel] using fail⟩))
    omega

end GateWidth

theorem op_3013_sparse_omissions_width {α : Type} [Finite α]
    (L : Language α) (f : ℕ → α → ℕ) (F : Set ℕ) (n d k : ℕ)
    (hL : ∀ w : List α, w ∈ L ↔ w.foldl f 0 ∈ F)
    (hf : ∀ q a, q+1 ≤ f q a)
    (hn : n ∈ F) (hF : ∀ q ∈ F, q ≤ n)
    (hd : d < n) (hr : d ∉ F)
    (hs : ∀ a, ∃ i < n, f i a ≠ i+1)
    (hc : ∀ a, ((Finset.range d).filter fun i => f i a ≠ i+1).card ≤ k)
    (hi : myhill_nerode_index L = n+2) :
    language_width L ≤ n+1+(k+1)*(77*n*(Nat.log 2 n+1)^3) := by
  classical
  obtain ⟨B,hB,hBc,hBs,hBr⟩ := op_3013_progress_base_cover f n F hf hn hF
  obtain ⟨t,ret,ht,h0,cov⟩ := GateWidth.classifiers f n d k hd hs hc
  choose G hGc hGs hGr using fun j : ℕ => op_3013_reflection_delay_cover f (t j) (ret j) n d hd
  let I := Finset.range (k+1)
  have hcard : (I.biUnion G).card ≤ (k+1)*(77*n*(Nat.log 2 n+1)^3) := by
    simpa only [I,Finset.card_range] using Finset.card_biUnion_le_card_mul I G _
      (fun j _ => hGc j)
  refine (GateWidth.union_width L n hi B (I.biUnion G) hB ?_ ?_ ?_).trans
    (Nat.add_le_add hBc hcard)
  · exact fun K hk => ⟨(hBs K hk).1,(hBs K hk).2.1,fun w hw => (hBs K hk).2.2 w ((hL w).mp hw)⟩
  · intro K hk
    obtain ⟨j,_,hkj⟩ := Finset.mem_biUnion.mp hk
    refine ⟨(hGs j K hkj).1,(hGs j K hkj).2.1,?_⟩
    intro w hw
    have hw' := (hL w).mp hw
    exact (hGs j K hkj).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
  · intro w hw hp
    obtain ⟨hl,ho⟩ := hBr w (mt (hL w).mpr hw) hp
    obtain ⟨j,hj,e,r,D,h⟩ := GateWidth.classify_word f t ret n d k hd hf ht h0 cov w hl ho
    obtain ⟨K,hK,ne⟩ := hGr j w e r D h
    exact ⟨K,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),hK⟩,ne⟩
