import AFTD.Prelude

/-!
# op1056_coprime_systematic_code

Topic: combinatorics   Node: 88c8d7ffe68d

Provenance: formalization of a published result. Source: Systematic residue coding and the minimum-distance argument: https://people.csail.mit.edu/madhu/papers/1999/grons-journ.pdf §1. The information symbols may also be restricted to subalphabets.

For a mixed Hamming product of length t, fix information coordinates I and positive pairwise coprime moduli m. Suppose a positive integer b bounds every information modulus above and every check modulus below. Each information alphabet fits its modulus and each check modulus fits its alphabet. There is an encoding of every information word into the full product agreeing with it on I; distinct encoded words have distance greater than t−|I|.
-/

namespace WCPResidues
private theorem prod_min {T : Type*} [DecidableEq T] (m : T → ℕ) (I J : Finset T)
    (b : ℕ) (hb : 0<b) (hI : ∀ i∈I,m i≤b) (hJ : ∀ i∈J,i∉I → b≤ m i)
    (hs : I.card≤J.card) : (∏ i∈I,m i)≤∏ i∈J,m i := by
  have hcard : (I\J).card≤(J\I).card := by
    have h := Finset.card_sdiff_add_card_inter I J
    have h' := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h'; omega
  have h₁ := Finset.prod_le_pow_card (s:=I\J) (f:=m) (n:=b) (fun i hi => hI _ (Finset.mem_sdiff.mp hi).1)
  have h₂ := Finset.pow_card_le_prod (s:=J\I) (f:=m) (n:=b)
    (fun i hi => hJ _ (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  have h₃ := h₁.trans ((Nat.pow_le_pow_right hb hcard).trans h₂)
  have e (s t : Finset T) : (∏ i∈s\t,m i)*(∏ i∈s∩t,m i)=∏ i∈s,m i := by
    have hd : Disjoint (s\t) (s∩t) := Finset.disjoint_left.mpr (by intro i hi hi'; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hi').2)
    rw [←Finset.prod_union hd]; congr 1; ext i; simp; tauto
  rw [←e I J,←e J I,Finset.inter_comm J I]; exact Nat.mul_le_mul_right _ h₃

private theorem agree_prod {T : Type*} [DecidableEq T] (m : T → ℕ)
    (hc : Pairwise (fun i j => (m i).Coprime (m j))) {x y : ℕ} (S : Finset T)
    (h : ∀ i∈S, x ≡ y [MOD m i]) : x ≡ y [MOD ∏ i∈S,m i] := by
  induction S using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one (a:=x) (b:=y))
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hh : (m i).Coprime (∏ j∈S,m j) := Nat.Coprime.prod_right (fun j hj => hc (show i≠j from fun he => hi (he.symm ▸ hj)))
    apply (Nat.modEq_and_modEq_iff_modEq_mul hh).mp
    exact ⟨h i (Finset.mem_insert_self ..),ih (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩
end WCPResidues

theorem op1056_coprime_systematic_code (t : ℕ) (a m : Fin t → ℕ) (I : Finset (Fin t))
    (b : ℕ) (hb : 0<b) (hm : ∀ i,0< m i) (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (hin : ∀ i∈I,a i≤ m i ∧ m i≤b) (hout : ∀ i∉I,b≤ m i ∧ m i≤a i) :
    ∃ F : ((i : I) → Fin (a i.val)) → ((i : Fin t) → Fin (a i)),
      (∀ x (i : I),F x i.val=x i) ∧
      ∀ x y,x≠y → t-I.card < hammingDist (F x) (F y) := by
  classical
  let P := (i : I) → Fin (a i.val)
  let val (x : P) (i : Fin t) : ℕ := if hi : i∈I then (x ⟨i,hi⟩).val else 0
  have hne (i : Fin t) (_ : i∈I) : m i≠0 := (hm i).ne'
  have hpc : Set.Pairwise (I : Set (Fin t)) (fun i j => Nat.Coprime (m i) (m j)) := hc.set_pairwise _
  let num (x : P) := Nat.chineseRemainderOfFinset (val x) m I hne hpc
  have hlt (x : P) : (num x).val < ∏ i∈I,m i := Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  let F (x : P) (i : Fin t) : Fin (a i) :=
    if h : i∈I then x ⟨i,h⟩ else ⟨(num x).val % m i, (Nat.mod_lt _ (hm i)).trans_le (hout i h).2⟩
  have eq (x : P) (i : Fin t) : (F x i).val=(num x).val % m i := by
    by_cases h : i∈I
    · have hh := (num x).property i h
      change (num x).val % m i=val x i % m i at hh
      simp only [val,dif_pos h,Nat.mod_eq_of_lt ((x ⟨i,h⟩).isLt.trans_le (hin i h).1)] at hh
      simpa [F,h] using hh.symm
    · simp [F,h]
  have proj (x : P) (i : I) : F x i.val=x i := by simp [F,i.property]
  refine ⟨F,proj,?_⟩
  intro x y ne
  by_contra! h
  let J := Finset.univ.filter (fun i => F x i=F y i)
  have hj : I.card≤J.card := by
    have he : Jᶜ=Finset.univ.filter (fun i => F x i≠F y i) := by ext i; simp [J]
    have h' : Jᶜ.card≤t-I.card := by rw [he]; exact h
    rw [Finset.card_compl,Fintype.card_fin] at h'; have hi := Finset.card_le_univ I; simp at hi; omega
  have hp := WCPResidues.prod_min m I J b hb (fun i hi => (hin i hi).2) (fun i _ h => (hout i h).1) hj
  have he := WCPResidues.agree_prod m hc J (x:=(num x).val) (y:=(num y).val) (fun i hi => by
    change (num x).val % m i=(num y).val % m i
    rw [←eq,←eq,(Finset.mem_filter.mp hi).2])
  have he' : (num x).val=(num y).val := he.eq_of_lt_of_lt ((hlt x).trans_le hp) ((hlt y).trans_le hp)
  apply ne; funext i; apply Fin.ext
  rw [←proj x i,←proj y i,eq,eq,he']
