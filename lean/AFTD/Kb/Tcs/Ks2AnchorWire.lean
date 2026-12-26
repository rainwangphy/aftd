import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2AnchorCodeEquivalence
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.Ks2RealRowReduction

/-!
# ks2_anchor_wire

Topic: np_completeness   Node: 15adbf3b9b47

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

The numerical Boolean encoder ksaCode on an incidence predicate is exactly the native binary word of the two-sparse frame. Vertices precede edges in the coordinate order. Anchor and filler rows come before the two rows of each incidence.
-/

open Finset
open scoped Classical

def ksaSeq {n : ℕ} {A : Type} (f : Fin n → List A) : List A :=
  (List.ofFn f).flatten

theorem ksaSeqLength {n : ℕ} {A : Type} (f : Fin n → List A) :
    (ksaSeq f).length = ∑ i, (f i).length := by
  simp [ksaSeq,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem ksaSeqMem {n : ℕ} {A : Type} (f : Fin n → List A) (x : A) :
    x ∈ ksaSeq f ↔ ∃ i, x ∈ f i := by
  simp [ksaSeq,List.mem_flatten,List.mem_ofFn]

theorem ksaSeqFlat {n : ℕ} {A B : Type} (f : Fin n → List A) (h : A → List B)
    (g : ℕ → List B) (eq : ∀ i : Fin n, g i.val = (f i).flatMap h) :
    (List.range n).flatMap g = (ksaSeq f).flatMap h := by
  have hh : (List.range n).map g = List.ofFn (fun i => (f i).flatMap h) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < n := by simpa using h₁
      simpa using eq ⟨i,hi⟩
  rw [List.flatMap_def,hh]
  unfold ksaSeq
  rw [List.flatten_eq_flatMap (L := List.ofFn f), List.flatMap_assoc]
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def,id_eq]

def ksaRows {n m : ℕ} (H : Fin m → Finset (Fin n)) : List (KsaRow H) :=
  ksaSeq (fun v : Fin n => [(.inl v,true),(.inl v,false)]) ++
    ksaSeq (fun e : Fin m => ksaSeq (fun v : Fin n =>
      if h : v ∈ H e then [(.inr ⟨e,⟨v,h⟩⟩,true),(.inr ⟨e,⟨v,h⟩⟩,false)] else []))

theorem ksaRowsLength {n m : ℕ} (H : Fin m → Finset (Fin n)) :
    (ksaRows H).length = n*2 + ∑ e, (H e).card*2 := by
  simp only [ksaRows,List.length_append,ksaSeqLength]
  congr 1
  · simp
  · apply sum_congr rfl
    intro e _
    have hi (v : Fin n) : (if h : v∈H e then
        [((.inr ⟨e,⟨v,h⟩⟩,true) : KsaRow H),(.inr ⟨e,⟨v,h⟩⟩,false)] else []).length =
        if v∈H e then 2 else 0 := by split <;> simp_all
    simp only [hi,← sum_filter]
    simp

theorem ksaRowsMem {n m : ℕ} (H : Fin m → Finset (Fin n)) (i : KsaRow H) : i ∈ ksaRows H := by
  rw [ksaRows,List.mem_append,ksaSeqMem,ksaSeqMem]
  rcases i with ⟨v|⟨e,⟨v,h⟩⟩,b⟩
  · exact .inl ⟨v,by cases b <;> simp⟩
  · right; refine ⟨e,?_⟩
    rw [ksaSeqMem]
    exact ⟨v,by cases b <;> simp [h]⟩

theorem ksaRowsNodup {n m : ℕ} (H : Fin m → Finset (Fin n)) : (ksaRows H).Nodup := by
  have h : (ksaRows H).toFinset = univ := by ext i; simp [ksaRowsMem]
  change Multiset.Nodup (⟦ksaRows H⟧ : Multiset (KsaRow H))
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (ksaRows H).toFinset.card = (ksaRows H).length
  rw [h,card_univ,ksaRowsLength]
  simp [KsaRow,Fintype.card_sigma,Fintype.card_prod,Fintype.card_sum,add_mul,sum_mul]

noncomputable def ksaGraph (n m : ℕ) (p : ℕ → ℕ → Prop) (e : Fin m) : Finset (Fin n) :=
  univ.filter fun v => p e.val v.val

noncomputable def ksaSize (n : ℕ) (p : ℕ → ℕ → Prop) (e : ℕ) : ℕ :=
  ∑ v ∈ range n, if p e v then 1 else 0

noncomputable def ksaLoad (n m : ℕ) (p : ℕ → ℕ → Prop) (v : ℕ) : ℚ :=
  ∑ e ∈ range m, if p e v then 1/(ksaSize n p e:ℚ) else 0

theorem ksaSizeEq (n m : ℕ) (p : ℕ → ℕ → Prop) (e : Fin m) :
    ksaSize n p e.val = (ksaGraph n m p e).card := by
  rw [ksaSize,← Fin.sum_univ_eq_sum_range,← sum_filter]
  simp [ksaGraph]

theorem ksaLoadEq (n m : ℕ) (p : ℕ → ℕ → Prop) (v : Fin n) :
    ksaLoad n m p v.val = ksaW (ksaGraph n m p) v := by
  rw [ksaLoad,← Fin.sum_univ_eq_sum_range]
  simp [ksaW,ksaSizeEq n m p,ksaGraph]

def ksaRealBits (q : ℚ) := rat_self_delimiting_code q ++ rat_self_delimiting_code 0

def ksaEmit (d : ℕ) (w : ℚ) (f : ℕ → ℚ) :=
  rat_self_delimiting_code w ++ nat_self_delimiting_code d ++
    (List.range d).flatMap (fun j => ksaRealBits (f j))

theorem ksaEmitEq {n m : ℕ} (w : ℚ) (f : ℕ → ℚ) (x : (Fin n ⊕ Fin m) → ℚ)
    (h : ∀ i, f (finSumFinEquiv i).val = x i) :
    ksaEmit (n+m) w f = ks2_encoded_row (ks2_real_row finSumFinEquiv w x) := by
  have eq : (List.range (n+m)).map (fun j => (f j,(0:ℚ))) =
      List.ofFn (fun i => (x (finSumFinEquiv.symm i),0)) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hh : i < n+m := by simpa using hi
      simpa using h (finSumFinEquiv.symm ⟨i,hh⟩)
  simp only [ksaEmit,ks2_encoded_row,ks2_real_row,List.length_ofFn,← eq,List.flatMap_map,Function.comp_def,ksaRealBits,List.length_map,List.length_range]

def ksaAxis (v j : ℕ) : ℚ := if j=v then 1 else 0

def ksaPair (n v e : ℕ) (ρ : ℚ) (b : Bool) (j : ℕ) : ℚ :=
  if j=v then ρ else if j=n+e then (if b then 1 else -1) else 0

theorem ksaAxisEq {n m : ℕ} (H : Fin m → Finset (Fin n)) (ρ : ℚ) (v : Fin n) (b : Bool)
    (i : Fin n ⊕ Fin m) :
    ksaAxis v.val (finSumFinEquiv i).val = ksaVec H ρ (.inl v,b) i := by
  rcases i with j|j
  · by_cases h : j=v
    · subst j; simp [ksaAxis,ksaVec]
    · have hh : j.val ≠ v.val := fun hv => h (Fin.ext hv)
      simp [ksaAxis,ksaVec,h,hh]
  · simp [ksaAxis,ksaVec,show n+j.val≠v.val by omega]

theorem ksaPairEq {n m : ℕ} (H : Fin m → Finset (Fin n)) (ρ : ℚ) (e : Fin m) (v : ↥(H e)) (b : Bool)
    (i : Fin n ⊕ Fin m) :
    ksaPair n v.val.val e.val ρ b (finSumFinEquiv i).val = ksaVec H ρ (.inr ⟨e,v⟩,b) i := by
  rcases i with j|j
  · simp [ksaPair,ksaVec,Fin.ext_iff,show j.val≠n+e.val by omega]
  · simp [ksaPair,ksaVec,Fin.ext_iff,show n+j.val≠v.val.val by omega]

noncomputable def ksaCode (n m : ℕ) (p : ℕ → ℕ → Prop) (α ρ a : ℚ) :=
  nat_self_delimiting_code (n+m) ++ rat_self_delimiting_code α ++
  nat_self_delimiting_code (n*2+∑ e ∈ range m, ksaSize n p e*2) ++
  ((List.range n).flatMap (fun v => ksaEmit (n+m) a (ksaAxis v) ++
    ksaEmit (n+m) (1-a-ksaLoad n m p v*ρ^2) (ksaAxis v)) ++
  (List.range m).flatMap (fun e => (List.range n).flatMap fun v =>
    if p e v then ksaEmit (n+m) (1/(2*(ksaSize n p e:ℚ))) (ksaPair n v e ρ true) ++
      ksaEmit (n+m) (1/(2*(ksaSize n p e:ℚ))) (ksaPair n v e ρ false)
    else []))

theorem ks2_anchor_wire (n m : ℕ) (p : ℕ → ℕ → Prop) (α ρ a : ℚ) :
    let H := ksaGraph n m p
    ksaCode n m p α ρ a = ks2_instance_code α (n+m)
      ((ksaRows H).map (fun i => ks2_real_row finSumFinEquiv (ksaWeight H ρ a i) (ksaVec H ρ i))) := by
  let H := ksaGraph n m p
  have size : (∑ e ∈ range m, ksaSize n p e*2) = ∑ e, (H e).card*2 := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [H,ksaSizeEq]
  dsimp only
  unfold ksaCode ks2_instance_code
  rw [size,List.length_map,ksaRowsLength]
  congr 1
  change _ = List.flatMap ks2_encoded_row _
  rw [List.flatMap_map,ksaRows,List.flatMap_append]
  congr 1
  · apply ksaSeqFlat
    intro v
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil, Function.comp_apply,ksaLoadEq]
    exact congrArg₂ List.append (ksaEmitEq _ _ _ (ksaAxisEq H ρ v true))
      (ksaEmitEq _ _ _ (ksaAxisEq H ρ v false))
  · apply ksaSeqFlat
    intro e
    apply ksaSeqFlat
    intro v
    by_cases h : p e.val v.val
    · have hv : v ∈ H e := by simp [H,ksaGraph,h]
      rw [if_pos h,dif_pos hv,ksaSizeEq n m p e]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply]
      exact congrArg₂ List.append (ksaEmitEq _ _ _ (ksaPairEq H ρ e ⟨v,hv⟩ true))
        (ksaEmitEq _ _ _ (ksaPairEq H ρ e ⟨v,hv⟩ false))
    · have hv : v ∉ H e := by simp [H,ksaGraph,h]
      rw [if_neg h,dif_neg hv]; rfl
