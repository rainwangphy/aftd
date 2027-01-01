import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSecretiveTwoExtra

/-!
# efx_secretive_three_extra

Topic: fair_division   Node: eab2c88d0e8f

Provenance: original. Related work: OP-7, IN-3824. Sharpness of efx_secretive_two_extra for at least three agents. EFX analogue of the secretive EF1 question of arXiv:1811.10859. Experiments 99070, 99071, 99095 led to the compressed rows and the four partitions. Tests of ordinary EFX use every deletion, including zero goods.

Use the definitions in EfxSecret. For the two helper rows rows on six goods, (15,12,5,5,1,1) and (1,12,5,1,9,19), all entries are strictly positive, and no assignment σ of the six goods to three slots satisfies robust (add rows) σ. Nevertheless menu has cardinality four and for every function f from these six goods to the reals, with no sign assumption, some σ in menu satisfies picked f σ. That is, a slot maximizing the sum of f is free in this partition. Here free means the two helpers can be matched to the other slots while covering every one-item deletion from every slot. Moreover, for every natural n there are strictly positive natural item values w for helpers indexed by Fin 2 ⊕ Fin n on goods indexed by Fin 6 ⊕ Fin n such that no assignment of these goods to the slots Fin 3 ⊕ Fin n satisfies robust (add w). Robustness means that whichever single slot is reserved the helpers can be matched injectively to the rest covering every one-item deletion.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 2000
namespace EfxSecret
open Finset
abbrev H := Fin 2
abbrev Gd := Fin 6
abbrev Pos := Fin 3
abbrev Plan := Gd → Pos
abbrev Card := H → Gd → ℕ
def rows : Card := ![![15,12,5,5,1,1],![1,12,5,1,9,19]]
def seats (u : Card) (σ : Plan) (i : H) (j : Pos) :=
  ∀ k, ∀ x ∈ bag σ k, (∑ g ∈ (bag σ k).erase x, u i g) ≤ ∑ g ∈ bag σ j, u i g
instance (u : Card) (σ : Plan) (i : H) (j : Pos) : Decidable (seats u σ i j) := by
  unfold seats; infer_instance

lemma casts (u : Card) (σ : Plan) (i : H) (j : Pos) :
    accept (add u) σ i j ↔ seats u σ i j := by
  simp only [accept,seats,add,Nat.cast_le]

def survives (u : Card) (σ : Plan) :=
  ∀ r : Pos, ∃ j : Pos, j ≠ r ∧ seats u σ 0 j ∧
    ∃ k : Pos, k ≠ j ∧ k ≠ r ∧ seats u σ 1 k
instance (u : Card) (σ : Plan) : Decidable (survives u σ) := by unfold survives; infer_instance

lemma forced (u : Card) (σ : Plan) (ok : robust (add u) σ) :
    ∃ τ : Plan, τ 0 = 0 ∧ survives u τ := by
  let π := Equiv.swap (σ 0) (0 : Pos)
  let τ := π ∘ σ
  have h (j : Pos) : bag τ (π j) = bag σ j := by
    ext x
    simp [bag,τ]
  have a (i : H) (j : Pos) (q : accept (add u) σ i j) : seats u τ i (π j) := by
    apply (casts ..).mp
    intro k x hx
    obtain ⟨l,rfl⟩ := π.surjective k
    rw [h] at hx
    rw [h,h]
    exact q l x hx
  refine ⟨τ,Equiv.swap_apply_left _ _,?_⟩
  intro r
  obtain ⟨l,rfl⟩ := π.surjective r
  obtain ⟨f,inj,p⟩ := ok l
  exact ⟨π (f 0),π.injective.ne (p 0).1,a _ _ (p 0).2,π (f 1),
    π.injective.ne (inj.ne (by decide)),π.injective.ne (p 1).1,a _ _ (p 1).2⟩

lemma baseBad : ¬∃ σ : Plan, robust (add rows) σ := by
  rintro ⟨σ,h⟩
  obtain ⟨τ,t,ok⟩ := forced _ _ h
  have ban : ∀ a b c d e : Pos, ¬survives rows ![0,a,b,c,d,e] := by decide +kernel
  have rep : ![0,τ 1,τ 2,τ 3,τ 4,τ 5] = τ := by
    funext x; fin_cases x
    · exact t.symm
    all_goals rfl
  exact ban (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (by rw [rep]; exact ok)
end EfxSecret


namespace EfxSecret
open Finset

lemma liftBound {I G S : Type} [Fintype G] [DecidableEq G] [DecidableEq S]
    {u : I → G → ℕ} {σ : G → S} {i : I} {j k : S} {x y : G}
    (h : accept (add u) σ i j) (hx : x ∈ bag σ k) (hy : y ∈ bag σ k) (hne : y ≠ x) :
    u i y ≤ ∑ z ∈ bag σ j, u i z := by
  have t := h k x hx
  unfold add at t
  have s : (∑ z ∈ (bag σ k).erase x, u i z) ≤ ∑ z ∈ bag σ j, u i z := by
    exact_mod_cast t
  exact (single_le_sum (f := u i) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne, hy⟩)).trans s

lemma liftBad (n : ℕ) (u : Fin 2 → Fin 6 → ℕ) (pos : ∀ i x, 0 < u i x)
    (bad : ¬ ∃ σ : Fin 6 → Fin 3, robust (add u) σ) :
    ∃ w : (Fin 2 ⊕ Fin n) → (Fin 6 ⊕ Fin n) → ℕ,
      (∀ i x, 0 < w i x) ∧
      ¬ ∃ σ : (Fin 6 ⊕ Fin n) → (Fin 3 ⊕ Fin n), robust (add w) σ := by
  classical
  let w : (Fin 2 ⊕ Fin n) → (Fin 6 ⊕ Fin n) → ℕ :=
    Sum.elim (fun i => Sum.elim (fun x => 2 * u i x) (fun _ => 1))
      (fun t x => if x = Sum.inr t then n + 7 else 1)
  refine ⟨w, ?_, ?_⟩
  · intro i x
    cases i with
    | inl i =>
      cases x with
      | inl x => exact Nat.mul_pos (by decide) (pos i x)
      | inr t => exact Nat.zero_lt_one
    | inr t =>
      change 0 < (if x = Sum.inr t then n + 7 else 1)
      split <;> omega
  rintro ⟨σ, ok⟩
  have alone (t : Fin n) : bag σ (σ (.inr t)) = {Sum.inr t} := by
    obtain ⟨f, _, hf⟩ := ok (σ (.inr t))
    obtain ⟨miss, acc⟩ := hf (.inr t)
    ext x
    rw [mem_singleton]
    refine ⟨fun hx => ?_, ?_⟩
    · by_contra ne
      have ht : Sum.inr t ∈ bag σ (σ (.inr t)) := by simp [bag]
      have bound := liftBound acc hx ht (Ne.symm ne)
      have small : (∑ y ∈ bag σ (f (.inr t)), w (.inr t) y) ≤ 6 + n := by
        calc
          _ = ∑ _y ∈ bag σ (f (.inr t)), (1 : ℕ) := by
            apply sum_congr rfl
            intro y hy
            have ny : y ≠ Sum.inr t := by
              rintro rfl
              exact miss (mem_filter.mp hy).2.symm
            simp [w, ny]
          _ = (bag σ (f (.inr t))).card := by simp
          _ ≤ 6 + n := by simpa using (card_le_univ (bag σ (f (.inr t))))
      have impossible : n + 7 ≤ 6 + n := by simpa [w] using bound.trans small
      omega
    · rintro rfl
      simp [bag]
  have same (t : Fin n) (x : Fin 6 ⊕ Fin n) (h : σ x = σ (.inr t)) :
      x = Sum.inr t := by
    have hx : x ∈ bag σ (σ (.inr t)) := by simp [bag, h]
    rwa [alone, mem_singleton] at hx
  let d : Fin n ↪ (Fin 3 ⊕ Fin n) :=
    ⟨fun t => σ (.inr t), fun _ t h => Sum.inr.inj (same t _ h)⟩
  let U : Finset (Fin 3 ⊕ Fin n) := (univ.map d)ᶜ
  have free (j : Fin 3 ⊕ Fin n) : j ∈ U ↔ ∀ t, j ≠ σ (.inr t) := by
    rw [show U = (univ.map d)ᶜ from rfl, mem_compl]
    constructor
    · intro h t he
      exact h (mem_map.mpr ⟨t, mem_univ _, he.symm⟩)
    · intro h hj
      obtain ⟨t, _, ht⟩ := mem_map.mp hj
      exact h t ht.symm
  have size : Fintype.card ↥U = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, show U = (univ.map d)ᶜ from rfl, card_compl,
      card_map, card_univ, Fintype.card_sum]
    simp
  let e : ↥U ≃ Fin 3 := Fintype.equivOfCardEq size
  let ρ : Fin 3 → (Fin 3 ⊕ Fin n) := fun j => (e.symm j).val
  have inj : Function.Injective ρ := fun _ _ h => e.symm.injective (Subtype.ext h)
  have oldFree (x : Fin 6) : σ (.inl x) ∈ U := by
    refine (free _).mpr fun t h => ?_
    cases same t (.inl x) h
  let τ : Fin 6 → Fin 3 := fun x => e ⟨σ (.inl x), oldFree x⟩
  have back (x : Fin 6) : ρ (τ x) = σ (.inl x) := by simp [ρ, τ]
  let old : Fin 6 ↪ (Fin 6 ⊕ Fin n) := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  have bags (j : Fin 3) : bag σ (ρ j) = (bag τ j).map old := by
    ext g
    cases g with
    | inl x =>
      simp only [bag, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro h
        exact ⟨x, inj ((back x).trans h), rfl⟩
      · rintro ⟨y, hy, he⟩
        have xy : y = x := Sum.inl.inj he
        subst y
        exact (back x).symm.trans (congrArg ρ hy)
    | inr t =>
      have ne : σ (.inr t) ≠ ρ j := Ne.symm ((free _).mp (e.symm j).property t)
      simp [bag, old, ne]
  have scaled (i : Fin 2) (B : Finset (Fin 6)) :
      add w (.inl i) (B.map old) = 2 * add u i B := by
    unfold add
    rw [sum_map]
    change (↑(∑ x ∈ B, 2 * u i x) : ℝ) = 2 * ↑(∑ x ∈ B, u i x)
    rw [← mul_sum, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt τ (by norm_num)
  have hx : Sum.inl x ∈ bag σ (ρ (τ x)) := by simp [bag, back]
  have hy : Sum.inl y ∈ bag σ (ρ (τ x)) := by rw [eq]; simp [bag, back]
  apply bad
  refine ⟨τ, ?_⟩
  intro r
  obtain ⟨f, fi, fa⟩ := ok (ρ r)
  have good (i : Fin 2) : f (.inl i) ∈ U := by
    refine (free _).mpr fun t ht => ?_
    have bound := liftBound (fa (.inl i)).2 hx hy
      (show (Sum.inl y : Fin 6 ⊕ Fin n) ≠ .inl x from fun h => ne (Sum.inl.inj h).symm)
    rw [ht, alone, sum_singleton] at bound
    change 2 * u i y ≤ 1 at bound
    have := pos i y
    omega
  let f' : Fin 2 → Fin 3 := fun i => e ⟨f (.inl i), good i⟩
  have ff (i : Fin 2) : ρ (f' i) = f (.inl i) := by simp [ρ, f']
  refine ⟨f', ?_, ?_⟩
  · intro i j h
    exact Sum.inl.inj (fi ((ff i).symm.trans ((congrArg ρ h).trans (ff j))))
  intro i
  refine ⟨fun he => (fa (.inl i)).1 ((ff i).symm.trans (congrArg ρ he)), ?_⟩
  intro k z hz
  have hz' : old z ∈ bag σ (ρ k) := by
    rw [bags]
    exact mem_map.mpr ⟨z, hz, rfl⟩
  have hit := (fa (.inl i)).2 (ρ k) (old z) hz'
  rw [← ff i, bags, bags, ← map_erase, scaled, scaled] at hit
  exact le_of_mul_le_mul_left hit (by norm_num)
end EfxSecret


namespace EfxSecret
open Finset
def path0 : Plan := ![2,1,2,1,0,0]
def path1 : Plan := ![0,1,0,2,1,2]
def path2 : Plan := ![0,1,2,0,1,2]
def path3 : Plan := ![1,2,0,2,1,0]
def menu : Finset Plan := {path0,path1,path2,path3}
def free (σ : Plan) (r : Pos) :=
  ∃ f : H → Pos, Function.Injective f ∧ ∀ i, f i ≠ r ∧ accept (add rows) σ i (f i)

lemma either (σ : Plan) (r : Pos)
    (ok : ∃ j : Pos, j ≠ r ∧ seats rows σ 0 j ∧
      ∃ k : Pos, k ≠ j ∧ k ≠ r ∧ seats rows σ 1 k) : free σ r := by
  obtain ⟨j,jr,p,k,kj,kr,q⟩ := ok
  refine ⟨![j,k],?_,?_⟩
  · intro i l
    fin_cases i <;> fin_cases l
    · exact fun _ => rfl
    · exact fun e => (kj e.symm).elim
    · exact fun e => (kj e).elim
    · exact fun _ => rfl
  intro i
  fin_cases i
  · exact ⟨jr,(casts ..).mpr p⟩
  · exact ⟨kr,(casts ..).mpr q⟩

lemma openTwo {σ : Plan} (e : σ ∈ menu) : free σ 1 ∧ free σ 2 := by
  simp only [menu,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl <;> constructor <;> apply either <;> decide +kernel

def picked (f : Gd → ℝ) (σ : Plan) :=
  ∃ r, free σ r ∧ ∀ j : Pos, (∑ x ∈ bag σ j, f x) ≤ ∑ x ∈ bag σ r, f x

lemma pathCover (f : Gd → ℝ) : ∃ σ ∈ menu, picked f σ := by
  classical
  by_contra bad
  let val (σ : Plan) (j : Pos) := ∑ x ∈ bag σ j, f x
  have gt (σ) (h : σ ∈ menu) : val σ 2 < val σ 0 ∧ val σ 1 < val σ 0 := by
    have no : ¬ picked f σ := fun p => bad ⟨σ,h,p⟩
    obtain ⟨l,r⟩ := openTwo h
    rcases le_total (val σ 1) (val σ 2) with m|m
    · have lt : val σ 2 < val σ 0 := by
        by_contra! t
        apply no
        refine ⟨2,r,fun j => ?_⟩
        fin_cases j
        · exact t
        · exact m
        · exact le_rfl
      exact ⟨lt,m.trans_lt lt⟩
    · have lt : val σ 1 < val σ 0 := by
        by_contra! t
        apply no
        refine ⟨1,l,fun j => ?_⟩
        fin_cases j
        · exact t
        · exact le_rfl
        · exact m
      exact ⟨m.trans_lt lt,lt⟩
  have a := (gt path0 (by simp [menu])).1
  have b := (gt path1 (by simp [menu])).1
  have c := (gt path2 (by simp [menu])).1
  have d := (gt path3 (by simp [menu])).2
  have b00 : bag path0 0 = {4,5} := by decide +kernel
  have b02 : bag path0 2 = {0,2} := by decide +kernel
  have b10 : bag path1 0 = {0,2} := by decide +kernel
  have b12 : bag path1 2 = {3,5} := by decide +kernel
  have b20 : bag path2 0 = {0,3} := by decide +kernel
  have b22 : bag path2 2 = {2,5} := by decide +kernel
  have b30 : bag path3 0 = {2,5} := by decide +kernel
  have b31 : bag path3 1 = {0,4} := by decide +kernel
  simp [val,b00,b02,b10,b12,b20,b22,b30,b31] at a b c d
  linarith
end EfxSecret

open EfxSecret in

theorem efx_secretive_three_extra :
    (∀ i x, 0 < rows i x) ∧ (¬∃ σ : Plan, robust (add rows) σ) ∧
    menu.card = 4 ∧ (∀ f : Gd → ℝ, ∃ σ ∈ menu, picked f σ) ∧
    ∀ n : ℕ, ∃ w : (Fin 2 ⊕ Fin n) → (Fin 6 ⊕ Fin n) → ℕ,
      (∀ i x, 0 < w i x) ∧
      ¬ ∃ σ : (Fin 6 ⊕ Fin n) → (Fin 3 ⊕ Fin n), robust (add w) σ := by
  have hp : ∀ i x, 0 < rows i x := by decide +kernel
  exact ⟨hp,baseBad,by decide +kernel,pathCover,fun n => liftBad n rows hp baseBad⟩
