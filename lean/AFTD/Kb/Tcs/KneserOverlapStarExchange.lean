import AFTD.Prelude

/-!
# kneser_overlap_star_exchange

Topic: combinatorics   Node: cd5039e82248

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. A joint change on an equal-star cone. Experiments 94459 and 94463.

Take p+q+h=2k+s with s,J positive and 2J+s=q+1. Give antitone natural marked cutoffs a,b on shared traces of an h-set, with opposite sums at most p+1 and q+1. Let W be a down-set in the b=J layer. Any disjoint two members together omit at least two points. For each T in W put t=p−a(T complement), with 0<t<p, t+|T|+J=k and b(T complement)≤J. The a value on every proper subset of T complement strictly exceeds its value there. When a(T)+a(T complement)=p+1 the a value on every proper superset of T is strictly smaller than at T. Let g(m,i,c,d) be C(m,i) for i<c, zero for i≥c and i+d>m, and C(m−1,i) otherwise. Misses count the product of the two g values with each cutoff and its opposite, summed over traces and nonnegative exclusive ranks adding to k minus the trace size. Then antitone cutoffs preserving the opposite sum constraints exist whose reduction in misses is the sum over T in W of R times [C(q−1,J)−g(q,J−1,b(T complement),J)] plus C(p,t+s)C(q−1,J−1), where R=g(p,t,a(T),a(T complement)).
-/

open Finset in
theorem kneser_overlap_star_exchange {p q h k s J : ℕ}
    (n : p+q+h = 2*k+s) (rank : 2*J+s = q+1) (hj : 1 ≤ J) (hs : 1 ≤ s)
    (a b : Finset (Fin h) → ℕ) (ha : Antitone a) (hb : Antitone b)
    (da : ∀ T, a T + a Tᶜ ≤ p+1) (db : ∀ T, b T + b Tᶜ ≤ q+1)
    (W : Finset (Finset (Fin h)))
    (sep : ∀ T ∈ W, ∀ U ∈ W, Disjoint T U → T.card+U.card+2 ≤ h)
    (pos : ∀ T ∈ W, 1 ≤ a Tᶜ ∧ a Tᶜ < p)
    (pin : ∀ T ∈ W, k + a Tᶜ = T.card+p+J ∧ b T = J ∧ b Tᶜ ≤ J)
    (down : ∀ T ∈ W, ∀ U, U ⊂ Tᶜ → a Tᶜ < a U)
    (up : ∀ T ∈ W, a T + a Tᶜ = p+1 → ∀ U, T ⊂ U → a U < a T)
    (closed : ∀ T ∈ W, ∀ U, U ⊆ T → b U = J → U ∈ W) :
    let g (m i c d : ℕ) :=
      if i < c then m.choose i else if m < i+d then 0 else (m-1).choose i
    let miss (f e : Finset (Fin h) → ℕ) :=
      ∑ T, ∑ i ∈ range (p+1),
        if T.card+i ≤ k then
          g p i (f T) (f Tᶜ) * g q (k-(T.card+i)) (e T) (e Tᶜ)
        else 0
    let t (T) := p-a Tᶜ
    let R (T) := g p (t T) (a T) (a Tᶜ)
    ∃ A B : Finset (Fin h) → ℕ, Antitone A ∧ Antitone B ∧
      (∀ T, A T + A Tᶜ ≤ p+1 ∧ B T + B Tᶜ ≤ q+1) ∧
      miss A B + (∑ T ∈ W, (R T * (q-1).choose J +
        p.choose (t T+s) * (q-1).choose (J-1))) =
      miss a b + ∑ T ∈ W, R T * g q (J-1) (b Tᶜ) J := by
  classical
  intro g miss t R
  let A (T : Finset (Fin h)) :=
    if T ∈ W then min (a T) (t T) else if Tᶜ ∈ W then a T + 1 else a T
  let B (T : Finset (Fin h)) := if T ∈ W then J+1 else b T
  have dis (T) (hT : T ∈ W) : Tᶜ ∉ W := by
    intro hh
    have z := sep T hT Tᶜ hh disjoint_compl_right
    rw [card_compl,Fintype.card_fin] at z
    omega
  have dec (T) (hT : T ∈ W) : A T = min (a T) (t T) := if_pos hT
  have inc (T) (hT : T ∈ W) : A Tᶜ = a Tᶜ + 1 := by simp [A,dis _ hT,hT]
  have fix (T) (hT : T ∉ W) (hT' : Tᶜ ∉ W) : A T = a T := by simp [A,hT,hT']
  have pair (T) (hT : T ∈ W) : A T + A Tᶜ ≤ p+1 ∧ B T + B Tᶜ ≤ q+1 := by
    rw [dec _ hT,inc _ hT]
    have c := pos T hT
    have d := pin T hT
    simp only [B,if_pos hT,if_neg (dis T hT),t]
    omega
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro T U sub
    by_cases eq : T = U
    · subst U; exact le_rfl
    have ss : T ⊂ U := ⟨sub,fun e => eq (Subset.antisymm sub e)⟩
    have e := ha sub
    by_cases hT : T ∈ W
    · rw [dec _ hT]
      have l := pos T hT
      have d := da T
      have j := up T hT
      have bound : a U ≤ t T := by
        have : a T + a Tᶜ = p+1 → a U < a T := fun z => j z U ss
        unfold t
        omega
      by_cases hU' : Uᶜ ∈ W
      · have m := sep T hT Uᶜ hU' (by
          rw [disjoint_left]
          intro z hz h
          exact (mem_compl.mp h) (sub hz))
        have c₁ := (pin T hT).1
        have c₂ := (pin Uᶜ hU').1
        rw [compl_compl] at c₂
        have r := inc Uᶜ hU'
        rw [compl_compl] at r
        rw [r]
        have st := down Uᶜ hU'
        rw [compl_compl] at st
        have sl := st T ss
        unfold t at bound ⊢
        omega
      unfold A
      split_ifs <;> omega
    have low : a T ≤ A T := by
      simp only [A,if_neg hT]
      split <;> omega
    by_cases hU' : Uᶜ ∈ W
    · have f := down Uᶜ hU'
      rw [compl_compl] at f
      have := f T ss
      have r := inc Uᶜ hU'
      rw [compl_compl] at r
      omega
    unfold A
    split_ifs <;> omega
  · intro T U sub
    have be := hb sub
    unfold B
    split_ifs with u l l
    · exact le_rfl
    · have := (pin U u).2.1
      have ne : b T ≠ J := fun e => l (closed U u T sub e)
      omega
    · have := (pin T l).2.1
      omega
    omega
  · intro T
    by_cases hT : T ∈ W
    · exact pair T hT
    by_cases hT' : Tᶜ ∈ W
    · have z := pair Tᶜ hT'
      rw [compl_compl] at z
      omega
    rw [fix T hT hT',fix Tᶜ hT' (by simpa)]
    simp only [B,if_neg hT,if_neg hT']
    exact ⟨da T, db T⟩
  · let cell (f e : Finset (Fin h) → ℕ) (T : Finset (Fin h)) (i : ℕ) :=
      if T.card+i ≤ k then g p i (f T) (f Tᶜ) * g q (k-(T.card+i)) (e T) (e Tᶜ)
      else 0
    let old (T) := ∑ i ∈ range (p+1), cell a b T i
    let new (T) := ∑ i ∈ range (p+1), cell A B T i
    let save (T) := R T * (q-1).choose J
    let extra (T) := p.choose (t T+s) * (q-1).choose (J-1)
    let pay (T) := R T * g q (J-1) (b Tᶜ) J
    have first (T) (hT : T ∈ W) : new T + save T = old T := by
      obtain ⟨e,l,r⟩ := pin T hT
      have z := pos T hT
      have d := da T
      have ht : t T + a Tᶜ = p := by unfold t; omega
      have bt : B T = J+1 := if_pos hT
      have bu : B Tᶜ = b Tᶜ := if_neg (dis _ hT)
      have step (i : ℕ) : cell A B T i + (if i = t T then save T else 0) =
          cell a b T i := by
        unfold cell
        rw [dec _ hT,inc _ hT,bt,bu,l]
        by_cases hi : i = t T
        · subst i
          simp only [if_pos (show T.card+t T ≤ k by omega),ite_true,
            show k-(T.card+t T) = J by omega,save,R]
          have u : g p (t T) (min (a T) (t T)) (a Tᶜ+1) = 0 := by
            unfold g
            split_ifs <;> omega
          have v : g q J J (b Tᶜ) = (q-1).choose J := by
            unfold g
            split_ifs <;> omega
          rw [u,v,zero_mul,zero_add]
        rw [if_neg hi,add_zero]
        split
        · rename_i h
          have same₁ : g p i (min (a T) (t T)) (a Tᶜ+1) = g p i (a T) (a Tᶜ) := by
            unfold g
            split_ifs <;> first | rfl | omega
          have same₂ : g q (k-(T.card+i)) (J+1) (b Tᶜ) =
              g q (k-(T.card+i)) J (b Tᶜ) := by
            unfold g
            split_ifs <;> first | rfl | omega
          rw [same₁,same₂]
        rfl
      have w := sum_congr (s₁ := range (p+1)) rfl (fun i _ => step i)
      rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))] at w
      exact w
    have second (T) (hT : T ∈ W) : new Tᶜ + extra T = old Tᶜ + pay T := by
      obtain ⟨e,l,r⟩ := pin T hT
      have z := pos T hT
      have d := da T
      have ht : t T + a Tᶜ = p := by unfold t; omega
      have bt : B T = J+1 := if_pos hT
      have bu : B Tᶜ = b Tᶜ := if_neg (dis _ hT)
      have cc : T.card + Tᶜ.card = h := by
        rw [card_compl,Fintype.card_fin]
        have := card_le_univ T
        rw [Fintype.card_fin] at this
        omega
      have delta : g p (a Tᶜ) (a Tᶜ+1) (min (a T) (t T)) =
          g p (a Tᶜ) (a Tᶜ) (a T) + R T := by
        have h₀ : p.choose (a Tᶜ) = p.choose (t T) := Nat.choose_symm_of_eq_add (by omega)
        have h₁ : p.choose (a Tᶜ) = (p-1).choose (t T) + (p-1).choose (a Tᶜ) := by
          have f := Nat.choose_succ_succ' (p-1) (a Tᶜ-1)
          rw [show p-1+1=p by omega,show a Tᶜ-1+1=a Tᶜ by omega,
            Nat.choose_symm_of_eq_add (n:=p-1) (a:=a Tᶜ-1) (b:=t T) (by omega)] at f
          exact f
        unfold R g
        split_ifs <;> omega
      have step (i : ℕ) :
          cell A B Tᶜ i + (if i = a Tᶜ-s then extra T else 0) =
          cell a b Tᶜ i + (if i = a Tᶜ then pay T else 0) := by
        unfold cell
        rw [compl_compl,inc _ hT,dec _ hT,bu,bt,l]
        have gain : (if i = a Tᶜ-s then extra T else 0) =
            if i+s = a Tᶜ then extra T else 0 := by
          by_cases h : s ≤ a Tᶜ
          · split_ifs <;> first | rfl | omega
          simp [extra,Nat.choose_eq_zero_of_lt (show p < t T+s by omega)]
        rw [gain]
        by_cases hi : i = a Tᶜ
        · subst i
          have h : k-(Tᶜ.card+a Tᶜ) = J-1 := by omega
          have u : g q (J-1) (b Tᶜ) (J+1) = g q (J-1) (b Tᶜ) J := by
            unfold g
            split_ifs <;> first | rfl | omega
          simp only [if_pos (show Tᶜ.card+a Tᶜ ≤ k by omega),if_neg
            (show a Tᶜ+s ≠ a Tᶜ by omega),ite_true,h,u,delta,pay,add_zero,add_mul]
        rw [if_neg hi,add_zero]
        by_cases he : i+s = a Tᶜ
        · have h : k-(Tᶜ.card+i) = q-J := by omega
          have u : g q (q-J) (b Tᶜ) (J+1) = 0 := by
            unfold g
            split_ifs <;> omega
          have v : g q (q-J) (b Tᶜ) J = (q-1).choose (J-1) := by
            have eq : (q-1).choose (q-J) = (q-1).choose (J-1) :=
              Nat.choose_symm_of_eq_add (by omega)
            unfold g
            split_ifs <;> omega
          have w : g p i (a Tᶜ) (a T) = p.choose (t T+s) := by
            unfold g
            rw [if_pos (by omega)]
            exact Nat.choose_symm_of_eq_add (by omega)
          simp only [if_pos (show Tᶜ.card+i ≤ k by omega),if_pos he,h,u,v,w,
            extra,mul_zero,zero_add]
        rw [if_neg he,add_zero]
        split
        · rename_i h
          have same₁ : g p i (a Tᶜ+1) (min (a T) (t T)) = g p i (a Tᶜ) (a T) := by
            unfold g
            split_ifs <;> first | rfl | omega
          have same₂ : g q (k-(Tᶜ.card+i)) (b Tᶜ) (J+1) =
              g q (k-(Tᶜ.card+i)) (b Tᶜ) J := by
            unfold g
            split_ifs <;> first | rfl | omega
          rw [same₁,same₂]
        rfl
      have w := sum_congr (s₁ := range (p+1)) rfl (fun i _ => step i)
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
        if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega))] at w
      exact w
    have point (T) :
        new T + (if T ∈ W then save T else 0) + (if Tᶜ ∈ W then extra Tᶜ else 0) =
        old T + (if Tᶜ ∈ W then pay Tᶜ else 0) := by
      by_cases hT : T ∈ W
      · simp only [if_pos hT,if_neg (dis T hT),add_zero,first T hT]
      by_cases hT' : Tᶜ ∈ W
      · simp only [if_neg hT,if_pos hT',add_zero]
        simpa only [compl_compl] using second Tᶜ hT'
      have same : new T = old T := by
        unfold new old cell
        simp only [fix _ hT hT',fix _ hT' (by simpa),B,if_neg hT,if_neg hT']
      simp [same,hT,hT']
    have total (f : Finset (Fin h) → ℕ) :
        (∑ T, if Tᶜ ∈ W then f Tᶜ else 0) = ∑ T ∈ W, f T := by
      let E : Equiv.Perm (Finset (Fin h)) :=
        ⟨fun T => Tᶜ,fun T => Tᶜ,fun T => compl_compl T,fun T => compl_compl T⟩
      change (∑ T, (fun U => if U ∈ W then f U else 0) (E T)) = _
      refine (Equiv.sum_comp E (fun U => if U ∈ W then f U else 0)).trans ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    have result := sum_congr (s₁ := univ) rfl (fun T _ => point T)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,total extra,total pay,
      ← sum_filter,filter_mem_eq_inter,univ_inter] at result
    rw [sum_add_distrib,← add_assoc]
    exact result
