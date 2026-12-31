import AFTD.Prelude

/-!
# efx_rainbow_forced_order

Topic: fair_division   Node: 506574980641

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

On a vertex set of size one more than a positive number of labels, suppose each vertex has an outgoing arc of every label and there is no directed simple cycle with pairwise distinct labels. From any given vertex there is a cyclic listing of all vertices such that for every label the only possible successor of each vertex is the next one in this order.
-/

-- With one fewer label than vertices, ruling out cycles on distinct labels forces a single cyclic order.
namespace EfxRainbow
open Finset
variable {n m : ℕ}
def seqOn {α : Type} (V : Finset α) (p : ℕ → α) (l : ℕ) : Prop :=
  (∀ i, i < l → p i ∈ V) ∧ ∀ i, i < l → ∀ j, j < l → p i = p j → i = j

def tour (V : Finset (Fin n)) (p : ℕ → Fin n) : Prop :=
  seqOn V p V.card ∧ (∀ i, p (i + V.card) = p i) ∧
  (∀ a ∈ V, ∃ i < V.card, p i = a)

set_option maxHeartbeats 900000
end EfxRainbow
open Finset EfxRainbow
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_rainbow_forced_order {n m : ℕ}
    (V : Finset (Fin n)) (G : Finset (Fin m)) (R : Fin n → Fin m → Fin n → Prop)
    (size : V.card = G.card + 1) (pos : 0 < G.card)
    (all : ∀ x ∈ V, ∀ g ∈ G, ∃ y ∈ V, R x g y)
    (no : ∀ l : ℕ, 0 < l → ∀ p : ℕ → Fin n, seqOn V p l → p l = p 0 →
      ∀ a : ℕ → Fin m, seqOn G a l → (∀ i, i < l → R (p i) (a i) (p (i+1))) → False)
    (x : Fin n) (hx : x ∈ V) :
    ∃ p : ℕ → Fin n, p 0 = x ∧ tour V p ∧
      ∀ i : ℕ, ∀ g ∈ G, ∀ y ∈ V, R (p i) g y ↔ y = p (i+1) := by
  classical
  let E : Fin G.card ≃ ↥G := (Finset.equivFinOfCardEq rfl).symm
  let a (j : ℕ) : Fin m := E ⟨j % G.card, Nat.mod_lt _ pos⟩
  have am (j : ℕ) : a j ∈ G := (E ⟨j % G.card, Nat.mod_lt _ pos⟩).property
  have ai (s i j : ℕ) (hi : i < G.card) (hj : j < G.card)
      (h : a (s + i) = a (s + j)) : i = j := by
    have eq : E ⟨(s+i) % G.card, Nat.mod_lt _ pos⟩ =
        E ⟨(s+j) % G.card, Nat.mod_lt _ pos⟩ := Subtype.ext h
    have h' : (s + i) ≡ (s + j) [MOD G.card] :=
      congrArg Fin.val (E.injective eq)
    exact (Nat.ModEq.add_left_cancel' s h').eq_of_lt_of_lt hi hj
  have next (j : ℕ) (v : ↥V) : ∃ y : ↥V, R v (a j) y := by
    obtain ⟨y,hy,h⟩ := all v v.property (a j) (am j)
    exact ⟨⟨y,hy⟩,h⟩
  let w : ℕ → ↥V := Nat.rec (motive := fun _ => ↥V) ⟨x,hx⟩
    (fun j v => (next j v).choose)
  let p (j : ℕ) : Fin n := (w j).val
  have pm (j : ℕ) : p j ∈ V := (w j).property
  have step (j : ℕ) : R (p j) (a j) (p (j+1)) := (next j (w j)).choose_spec
  have avoid (s l : ℕ) (hl : l < G.card)
      (hs : seqOn V (fun j => p (s+j)) (l+1))
      (y : Fin n) (hy : R (p (s+l)) (a (s+l)) y)
      (t : ℕ) (ht : t ≤ l) : y ≠ p (s+t) := by
    intro eq
    let b := l+1-t
    have hb : 0 < b := by dsimp [b]; omega
    let q (i : ℕ) := if i < b then p (s+(t+i)) else y
    have qs : seqOn V q b := by
      constructor
      · intro i hi
        rw [show q i = p (s+(t+i)) from if_pos hi]
        exact pm _
      intro i hi j hj h
      rw [show q i = p (s+(t+i)) from if_pos hi,
        show q j = p (s+(t+j)) from if_pos hj] at h
      exact Nat.add_left_cancel (hs.2 (t+i) (by dsimp [b] at hi; omega) (t+j)
        (by dsimp [b] at hj; omega) h)
    have endq : q b = q 0 := by simp [q,hb,eq]
    apply no b hb q qs endq (fun i => a (s+(t+i)))
    · refine ⟨fun i _ => am _,?_⟩
      intro i hi j hj h
      exact Nat.add_left_cancel (ai s (t+i) (t+j) (by dsimp [b] at hi; omega)
        (by dsimp [b] at hj; omega) h)
    intro i hi
    rw [show q i = p (s+(t+i)) from if_pos hi]
    by_cases h : i+1 < b
    · rw [show q (i+1) = p (s+(t+(i+1))) from if_pos h,
        ← Nat.add_assoc t i 1, ← Nat.add_assoc s (t+i) 1]
      exact step _
    rw [show q (i+1) = y from if_neg h, show t+i = l by dsimp [b] at hi h; omega]
    exact hy
  have walk (s l : ℕ) (hl : l ≤ G.card) :
      seqOn V (fun j => p (s+j)) (l+1) := by
    induction l with
    | zero =>
      refine ⟨fun i _ => pm _,?_⟩
      intro i hi j hj _
      omega
    | succ l ih =>
      have hs := ih (by omega)
      have fresh := avoid s l (by omega) hs _ (step (s+l))
      refine ⟨fun i _ => pm _,?_⟩
      intro i hi j hj h
      change p (s+i) = p (s+j) at h
      by_cases h1 : i = l+1
      · by_cases h2 : j = l+1
        · exact h1.trans h2.symm
        rw [h1, ← Nat.add_assoc] at h
        exact (fresh j (by omega) h).elim
      by_cases h2 : j = l+1
      · rw [h2, ← Nat.add_assoc] at h
        exact (fresh i (by omega) h.symm).elim
      exact hs.2 i (by omega) j (by omega) h
  have cover (s : ℕ) (v : Fin n) (hv : v ∈ V) :
      ∃ i < G.card+1, p (s+i) = v := by
    let h (i : ℕ) := p (s+i)
    have sub : (range (G.card+1)).image h ⊆ V := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact pm _
    have eq : (range (G.card+1)).image h = V := by
      apply eq_of_subset_of_card_le sub
      have hin : Set.InjOn h ↑(range (G.card+1)) := by
        intro i hi j hj hij
        exact (walk s _ le_rfl).2 i (mem_range.mp hi) j (mem_range.mp hj) hij
      rw [card_image_of_injOn hin,card_range,size]
    have vm : v ∈ (range (G.card+1)).image h := by rw [eq]; exact hv
    obtain ⟨i,hi,he⟩ := mem_image.mp vm
    exact ⟨i,mem_range.mp hi,he⟩
  have forced (s : ℕ) (y : Fin n) (hy : y ∈ V)
      (edge : R (p (s+G.card)) (a (s+G.card)) y) : y = p s := by
    obtain ⟨i,hi,eq⟩ := cover s y hy
    by_cases iz : i = 0
    · subst i
      exact eq.symm
    rw [show s+G.card = s+1+(G.card-1) by omega] at edge
    have bad := avoid (s+1) (G.card-1) (by omega) (walk _ _ (by omega))
      y edge (i-1) (by omega)
    rw [show s+1+(i-1) = s+i by omega] at bad
    exact (bad eq.symm).elim
  have period (s : ℕ) : p (s+V.card) = p s := by
    rw [size,← Nat.add_assoc]
    exact forced s (p (s+G.card+1)) (pm (s+G.card+1)) (step (s+G.card))
  have per (s k : ℕ) : p (s+k*V.card) = p s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,period,ih]
  have seq : seqOn V p V.card := by
    rw [size]
    simpa only [Nat.zero_add] using walk 0 _ le_rfl
  have cov (v : Fin n) (hv : v ∈ V) : ∃ i < V.card, p i = v := by
    rw [size]
    simpa only [Nat.zero_add] using cover 0 v hv
  refine ⟨p,rfl,⟨seq,period,cov⟩,?_⟩
  intro i g hg y hy
  obtain ⟨r,hr⟩ := E.surjective ⟨g,hg⟩
  let z := r.val + G.card - ((i+1) % G.card)
  let s := i+1 + z*V.card
  have hs : p s = p (i+1) := per (i+1) z
  have hp : p (s+G.card) = p i := by
    rw [show s+G.card = i+(z+1)*V.card by dsimp [s]; rw [Nat.succ_mul]; omega]
    exact per _ _
  have ha : a (s+G.card) = g := by
    have hmod : (s+G.card) % G.card = r.val := by
      rw [Nat.add_mod_right]
      unfold s
      rw [size,show i+1+z*(G.card+1) = i+1+z+z*G.card by ring,
        Nat.add_mul_mod_self_right,← Nat.mod_add_mod]
      have hlt := Nat.mod_lt (i+1) pos
      rw [show (i+1) % G.card + z = r.val + G.card by dsimp [z]; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt r.isLt]
    have hind : (⟨(s+G.card) % G.card,Nat.mod_lt _ pos⟩ : Fin G.card) = r :=
      Fin.ext hmod
    unfold a
    rw [hind,hr]
  constructor
  · intro h
    have h' := forced s y hy
    rw [hp,ha,hs] at h'
    exact h' h
  intro h
  obtain ⟨w',hw',edge⟩ := all (p i) (pm _) g hg
  have h' := forced s w' hw'
  rw [hp,ha,hs] at h'
  rw [h,← h' edge]
  exact edge
