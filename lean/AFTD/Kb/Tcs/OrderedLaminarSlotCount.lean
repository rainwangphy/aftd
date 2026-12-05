import AFTD.Prelude

/-!
# ordered_laminar_slot_count

Topic: graphs   Node: 259140ec2850

Provenance: helper lemma. Auxiliary reconstruction argument for the fixed-core conjecture in arXiv:2612.02091v1, Section 4.

For n labelled time slots in order with finite permitted label sets, suppose each earlier slot is either entirely contained in the current slot set or disjoint from it as specified by a set of earlier slot indices. The number of injective fillings respecting all slot constraints equals the product, over slots, of the size of that slot minus the number of specified contained earlier slots, with natural subtraction.
-/

open Finset

noncomputable def ordered_slot_fillings {L : Type*} [Fintype L] {n : ℕ}
    (A : Fin n → Finset L) := {p : Fin n ↪ L // ∀ i, p i ∈ A i}

noncomputable instance ordered_slot_fillings_fintype {L : Type*} [Fintype L] {n : ℕ}
    (A : Fin n → Finset L) : Fintype (ordered_slot_fillings A) := by
  classical
  unfold ordered_slot_fillings
  infer_instance

noncomputable def ordered_slots_snoc_equiv {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (A : Fin (n+1) → Finset L) : ordered_slot_fillings A ≃
      (p : ordered_slot_fillings (fun i : Fin n => A i.castSucc)) ×
        {x : L // x ∈ A (Fin.last n) ∧ x ∉ Set.range p.val} where
  toFun p := ⟨⟨Fin.Embedding.init p.val, fun i => p.prop i.castSucc⟩,
    ⟨p.val (Fin.last n), p.prop _, by
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j (p.val.injective hj)⟩⟩
  invFun z := ⟨Fin.Embedding.snoc z.1.val z.2.prop.2, fun i =>
    Fin.lastCases (motive := fun i => Fin.Embedding.snoc z.1.val z.2.prop.2 i ∈ A i)
      (by rw [Fin.Embedding.snoc_last]; exact z.2.prop.1)
      (fun j => by rw [Fin.Embedding.snoc_castSucc]; exact z.1.prop j) i⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.Embedding.snoc,Fin.Embedding.init]
    · simp [Fin.Embedding.snoc,Fin.Embedding.init]; rfl
  right_inv z := by
    rcases z with ⟨⟨p,hp⟩,⟨x,hx,hxr⟩⟩
    dsimp
    apply Sigma.ext
    · exact Subtype.ext (Fin.Embedding.init_snoc p hxr)
    · apply (Subtype.heq_iff_coe_eq (fun y => by
        change (_ ∧ y ∉ Set.range ⇑(Fin.Embedding.init (Fin.Embedding.snoc p hxr))) ↔ (_ ∧ y ∉ Set.range ⇑p)
        rw [Fin.Embedding.init_snoc])).mpr
      simp [Fin.Embedding.snoc]

theorem ordered_laminar_slot_count {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (A : Fin n → Finset L) (past : (i : Fin n) → Finset (Fin n))
    (hpre : ∀ i j, j ∈ past i → j < i)
    (hslot : ∀ i j, j < i → ∀ x ∈ A j, (x ∈ A i ↔ j ∈ past i)) :
    Fintype.card (ordered_slot_fillings A) = ∏ i, ((A i).card - (past i).card) := by
  classical
  induction n with
  | zero =>
    have : Unique (ordered_slot_fillings A) :=
      ⟨⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩⟩,
        fun p => Subtype.ext (Function.Embedding.ext fun i => Fin.elim0 i)⟩
    simp
  | succ n ih =>
    let B := fun i : Fin n => A i.castSucc
    let P := fun i : Fin n => (past i.castSucc).preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hmem (i j : Fin n) : j ∈ P i ↔ j.castSucc ∈ past i.castSucc := by simp [P]
    have hc (i : Fin n) : (P i).card = (past i.castSucc).card := by
      apply card_bij (fun j _ => j.castSucc)
      · intro j hj; exact (hmem i j).mp hj
      · intro _ _ _ _ he; exact Fin.castSucc_injective _ he
      · intro j hj
        have hj' := hpre _ _ hj
        have hn : j.val < n := by change j.val < i.val at hj'; omega
        exact ⟨⟨j.val,hn⟩,(hmem _ _).mpr hj,rfl⟩
    have hi := ih B P (fun i j h => hpre _ _ ((hmem i j).mp h))
      (fun i j hj x hx => (hslot _ _ hj x hx).trans (hmem i j).symm)
    have hlast (p : ordered_slot_fillings B) :
        Fintype.card {x : L // x ∈ A (Fin.last n) ∧ x ∉ Set.range p.val} =
          (A (Fin.last n)).card - (past (Fin.last n)).card := by
      let M := (univ : Finset (Fin n)).map p.val
      have hset : ∀ x, x ∈ M ↔ x ∈ Set.range p.val := by
        intro x; simp [M,Set.mem_range]
      let E : {x : L // x ∈ A (Fin.last n) ∧ x ∉ Set.range p.val} ≃
          ↥(A (Fin.last n) \ M) := Equiv.subtypeEquivRight (fun x => by simp [hset])
      rw [Fintype.card_congr E,Fintype.card_coe,card_sdiff]
      congr 1
      apply card_bij (fun x hx => (p.val.invOfMemRange ⟨x,(hset _).mp (mem_inter.mp hx).1⟩).castSucc)
      · intro x hx
        let j := p.val.invOfMemRange ⟨x,(hset _).mp (mem_inter.mp hx).1⟩
        have hv : p.val j = x := by simp [j]
        exact (hslot _ _ (Fin.castSucc_lt_last j) _ (p.prop j)).mp (hv ▸ (mem_inter.mp hx).2)
      · intro x hx y hy he
        have hj := Fin.castSucc_injective _ he
        have hh := congrArg p.val hj
        simpa using hh
      · intro j hj
        have hlt := hpre _ _ hj
        let i : Fin n := ⟨j.val,hlt⟩
        have hA := (hslot _ _ (Fin.castSucc_lt_last i) _ (p.prop i)).mpr hj
        refine ⟨p.val i,mem_inter.mpr ⟨(hset _).mpr ⟨i,rfl⟩,hA⟩,?_⟩
        simp [i]
    rw [Fintype.card_congr (ordered_slots_snoc_equiv A),Fintype.card_sigma]
    change (∑ p : ordered_slot_fillings B, _) = _
    simp_rw [hlast]
    rw [Fin.prod_univ_castSucc]
    simp [hi,hc,B]
