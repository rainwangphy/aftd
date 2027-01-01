import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs
import AFTD.Kb.GameTheoryEconomics.UnitRankAugmentSet

/-!
# rank_pair_protected_entry

Topic: social_choice   Node: 43fdfb6e4519

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Component criterion for a unit transfer for binary X-rays.

Suppose a natural list T increased at one position is the sum of two rank permutations. Each marked row has an assigned pair with sum T at that row, and must contain at least one of those two ranks, even when holding the increment. There is such a representation in which the position with the extra unit is marked or has first rank zero.
-/

open Finset

theorem rank_pair_protected_entry (n : ℕ) (T : Fin n → ℕ) (Z : Finset (Fin n))
    (f g : Fin n → ℕ) (row : ∀ i ∈ Z, f i + g i = T i)
    (h : ∃ (A B : Equiv.Perm (Fin n)) (x : Fin n),
      (∀ i ∈ Z, (A i).val = f i ∨ (A i).val = g i ∨
        (B i).val = f i ∨ (B i).val = g i) ∧
      ∀ i, (A i).val + (B i).val = T i + if i = x then 1 else 0) :
    ∃ (C D : Equiv.Perm (Fin n)) (y : Fin n), (y ∈ Z ∨ (C y).val = 0) ∧
      (∀ i ∈ Z, (C i).val = f i ∨ (C i).val = g i ∨
        (D i).val = f i ∨ (D i).val = g i) ∧
      ∀ i, (C i).val + (D i).val = T i + if i = y then 1 else 0 := by
  classical
  let can (b : ℕ) := ∃ (A B : Equiv.Perm (Fin n)) (x : Fin n),
    (if x ∈ Z then 0 else (A x).val) = b ∧
    (∀ i ∈ Z, (A i).val = f i ∨ (A i).val = g i ∨
        (B i).val = f i ∨ (B i).val = g i) ∧
    ∀ i, (A i).val + (B i).val = T i + if i = x then 1 else 0
  have start : ∃ b, can b := by
    obtain ⟨A,B,x,g0,tot⟩ := h
    exact ⟨_,A,B,x,rfl,g0,tot⟩
  let b := Nat.find start
  obtain ⟨A,B,x,hb,guard,tot⟩ := (show can b from Nat.find_spec start)
  by_cases mark : x ∈ Z
  · exact ⟨A,B,x,.inl mark,guard,tot⟩
  rw [if_neg mark] at hb
  by_cases zero : b = 0
  · exact ⟨A,B,x,.inr (hb.trans zero),guard,tot⟩
  let R (i) := (A i).val
  let L (i) := (B i).val
  have rx : R x = b := hb
  have inj : Function.Injective R := fun _ _ h => A.injective (Fin.ext h)
  let O := univ.filter fun i => i ≠ x ∧ R i ≠ 0 ∧ i ∉ Z
  have mem (i) : i ∈ O ↔ i ≠ x ∧ R i ≠ 0 ∧ i ∉ Z := by simp [O]
  obtain ⟨s,t,V,src,sub,ps,pt,last,stop,keep,eq⟩ :=
    unit_rank_augment_set n O R L inj.injOn b 0 zero (fun i hi =>
      ⟨by rw [← rx]; exact inj.ne ((mem i).mp hi).1,((mem i).mp hi).2.1⟩)
  have sb : s = b := src.resolve_right ps.ne'
  subst s
  have tn : t < n := by
    rcases last with e|⟨i,_,e⟩
    · rw [e,← rx]; exact (A x).isLt
    · rw [← e]; exact (A i).isLt
  obtain ⟨y,hy⟩ := B.surjective ⟨t-1,by omega⟩
  have ly : L y + 1 = t := by
    have : L y = t-1 := congrArg Fin.val hy
    omega
  have ny : y ∉ O := fun u => stop y u ly
  have xv : x ∉ V := fun u => ((mem x).mp (sub u)).1 rfl
  have yv : y ∉ V := fun u => ny (sub u)
  let U (i) := if i = x ∨ i ∈ V then R i-1 else R i
  let W (i) := if i = y ∨ i ∈ V then L i+1 else L i
  let M (i) : Fin 2 → ℕ := ![U i,W i]
  have pool (f : ℕ → ℤ) : (∑ i, ∑ v, f (M i v)) = 2 * ∑ j : Fin n, f j.val := by
    let g (k : ℕ) := f (k-1) - f k
    have delta (i) : (∑ v, f (M i v)) - (f (R i) + f (L i)) =
        (if i = x then g b else 0) - (if i = y then g t else 0) +
        (if i ∈ V then g (R i) - g (L i+1) else 0) := by
      rw [Fin.sum_univ_two]
      change f (U i) + f (W i) - _ = _
      by_cases iv : i ∈ V
      · have ix : i ≠ x := fun e => xv (e ▸ iv)
        have iy : i ≠ y := fun e => yv (e ▸ iv)
        simp [U,W,ix,iy,iv,g]; ring
      by_cases ix : i = x <;> by_cases iy : i = y
      · have ex : R i = b := by rw [ix,rx]
        have ey : L i+1 = t := by rw [iy,ly]
        rw [show U i = R i-1 by exact if_pos (.inl ix),show W i = L i+1 by exact if_pos (.inl iy),
          if_pos ix,if_pos iy,if_neg iv,← ex,← ey]
        simp only [g,Nat.add_sub_cancel]
        ring
      · subst i; simp [U,W,xv,iy,rx,g]
      · subst i; simp [U,W,yv,ix,← ly,g]
      · simp [U,W,iv,ix,iy]
    have a : (∑ i, f (R i)) = ∑ j : Fin n, f j.val := Equiv.sum_comp A (fun j => f j.val)
    have c : (∑ i, f (L i)) = ∑ j : Fin n, f j.val := Equiv.sum_comp B (fun j => f j.val)
    have e := sum_congr (s₁:=univ) rfl (fun i _ => delta i)
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_filter,
      filter_mem_eq_inter,univ_inter,a,c] at e
    have := eq g
    omega

  have lt : (if y ∈ Z then 0 else U y) < b := by
    by_cases out : y ∈ Z
    · rw [if_pos out]; omega
    rw [if_neg out]
    by_cases e : y = x
    · simp [U,e,rx]; omega
    have rz : R y = 0 := Classical.byContradiction fun h => ny ((mem y).mpr ⟨e,h,out⟩)
    simp [U,e,yv,rz]; omega
  obtain ⟨C,P,dec⟩ := unit_rank_color_pairs n M pool
  let J := (C y).symm
  have u : (P (J 0) y).val = U y := by rw [← dec]; simp [M,J]
  exfalso
  refine Nat.find_min start lt ⟨P (J 0),P (J 1),y,by rw [u],?_,fun i => ?_⟩
  · intro i hi
    have ix : i ≠ x := fun e => mark (e ▸ hi)
    have iv : i ∉ V := fun h => ((mem i).mp (sub h)).2.2 hi
    have old : (A i).val = f i ∨ (A i).val = g i := by
      have a := guard i hi
      have c := tot i
      rw [if_neg ix] at c
      have := row i hi
      omega
    obtain ⟨v,hv⟩ := (J.trans (C i)).surjective 0
    have t : (P (J v) i).val = (A i).val := by
      change C i (J v) = 0 at hv
      rw [← dec,hv]
      simp [M,U,ix,iv,R]
    rcases (show v = 0 ∨ v = 1 by omega) with hv0|hv1
    · rw [hv0] at t
      omega
    · rw [hv1] at t
      omega
  have p := Equiv.sum_comp J (fun v => (P v i).val)
  have q := Equiv.sum_comp (C i) (M i)
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at p
  rw [Fin.sum_univ_two,Fin.sum_univ_two,dec,dec] at q
  change (P 0 i).val + (P 1 i).val = U i + W i at q
  rw [p,q]
  have z : R i + L i = T i + if i = x then 1 else 0 := tot i
  by_cases iv : i ∈ V
  · have ix : i ≠ x := fun e => xv (e ▸ iv)
    have iy : i ≠ y := fun e => yv (e ▸ iv)
    have := (keep i iv).1
    simp [iv,U,W,ix,iy] at z ⊢
    omega
  by_cases ix : i = x
  · subst i
    simp [U,W,xv,rx] at z ⊢
    split_ifs <;> omega
  simp [U,W,iv,ix] at z ⊢
  split_ifs <;> omega
