import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation

/-!
# op1056_bounded_outer_digit_template

Topic: combinatorics   Node: 095fab9c7eb1

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Use six small integer slopes on the packed smaller digits. Two agreeing slopes recover both the packed index and the distinguished digit. After six checks the entire high tuple fits.

For j information digits and s later checks, suppose the distinguished digit alphabet is at most H with H at least 512. If the other alphabets have product at most 16 and their deficits total at most four, the sum modulo H can be used as first check in a systematic code with fewer than j agreements for different inputs. The first six later checks have alphabet H and every remaining check has alphabet 16H.
-/

private theorem same_sum_two_differences {j : ℕ} {a : Fin j → ℕ}
    (x y : (i : Fin j) → Fin (a i)) (ne : x≠y)
    (eq : (∑ i,(x i).val)=(∑ i,(y i).val)) : 2 ≤ hammingDist x y := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by by_contra! h; exact ne (funext h)
  by_contra! small
  let D := Finset.univ.filter (fun i => x i≠y i)
  have dc : D.card ≤ 1 := by change D.card < 2 at small; omega
  have single := Finset.card_le_one.mp dc
  have rest : (∑ k∈Finset.univ.erase i,(x k).val)=(∑ k∈Finset.univ.erase i,(y k).val) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_contra bad
    have kn : x k≠y k := fun e => bad (congrArg Fin.val e)
    exact (Finset.mem_erase.mp hk).1 (single _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kn⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  have sumx := Finset.sum_erase_add Finset.univ (fun k => (x k).val) (Finset.mem_univ i)
  have sumy := Finset.sum_erase_add Finset.univ (fun k => (y k).val) (Finset.mem_univ i)
  exact hi (Fin.ext (by omega))

private theorem outer_two_slopes (H z z' T T' u v r s : ℕ) (hH : 512 ≤ H)
    (hu : u < 16) (hv : v < 16) (hr : r ≤ 6) (hs : s ≤ 6) (ne : r ≠ s)
    (a : (z+T+5*r*u)%H=(z'+T'+5*r*v)%H)
    (b : (z+T+5*s*u)%H=(z'+T'+5*s*v)%H) : u=v := by
  have main (r s : ℕ) (rs : r<s) (hs : s≤6)
      (ar : z+T+5*r*u ≡ z'+T'+5*r*v [MOD H])
      (bs : z+T+5*s*u ≡ z'+T'+5*s*v [MOD H]) : u=v := by
    let w := 5*(s-r)
    have wa : 0 < w := by dsimp [w]; omega
    have wb : w ≤ 30 := by dsimp [w]; omega
    have split (x t : ℕ) : t+5*s*x=t+5*r*x+w*x := by
      have h : s = r+(s-r) := by omega
      dsimp only [w]; nth_rewrite 1 [h]; ring
    rw [split u (z+T),split v (z'+T')] at bs
    have h := ar.add_left_cancel bs
    have bound (v : ℕ) (hv : v < 16) : w*v < H := by
      have := Nat.mul_le_mul wb (show v ≤ 15 by omega); omega
    change (w*u)%H=(w*v)%H at h
    rw [Nat.mod_eq_of_lt (bound _ hu),Nat.mod_eq_of_lt (bound _ hv)] at h
    exact Nat.eq_of_mul_eq_mul_left wa h
  rcases lt_or_gt_of_ne ne with h|h
  · exact main _ _ h hs a b
  · exact main _ _ h hr b a

theorem op1056_bounded_outer_digit_template (j s H : ℕ) (l : Fin j) (b : Fin j → ℕ)
    (hH : 512 ≤ H) (hz : b l ≤ H)
    (small : (∏ k∈Finset.univ.erase l,b k) ≤ 16)
    (weight : (∑ k∈Finset.univ.erase l,(b k-1)) ≤ 4) :
    ∃ f : Fin s → ((i : Fin j) → Fin (b i)) → ℕ,
      (∀ k x,f k x < if k.val < 6 then H else 16*H) ∧ ∀ x y,x≠y →
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => f k x=f k y)).card+
      (if (∑ i,(x i).val)%H=(∑ i,(y i).val)%H then 1 else 0) < j := by
  classical
  let W := (i : Fin j) → Fin (b i)
  let I := Finset.univ.erase l
  let P := (i : I) → Fin (b i.val)
  let z (x : W) := (x l).val
  let R (x : W) (i : I) := x i.val
  let u (x : W) := (Fintype.equivFin P (R x)).val
  let T (x : W) := ∑ i∈I,(x i).val
  have ub (x : W) : u x < 16 := by
    have card : Fintype.card P=∏ i∈I,b i := by simp [P,Fintype.card_pi,Finset.prod_attach]
    have h := (Fintype.equivFin P (R x)).isLt
    change u x < _ at h; rw [card] at h; exact h.trans_le small
  have tb (x : W) : T x ≤ 4 := (Finset.sum_le_sum (s:=I) (fun i _ =>
    show (x i).val ≤ b i-1 by have := (x i).isLt; omega)).trans weight
  have zb (x : W) : z x < H := (x l).isLt.trans_le hz
  have sr (x y : W) (e : u x=u y) : R x=R y := (Fintype.equivFin P).injective (Fin.ext e)
  have tEq (x y : W) (e : u x=u y) : T x=T y := by
    apply Finset.sum_congr rfl; intro i hi; exact congrArg Fin.val (congrFun (sr _ _ e) ⟨i,hi⟩)
  have recover (x y : W) (e : u x=u y) (zz : z x=z y) : x=y := by
    funext i; by_cases h : i=l
    · subst i; exact Fin.ext zz
    · exact congrFun (sr _ _ e) ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  have sum (x : W) : (∑ i,(x i).val)=z x+T x := by
    simpa [z,T,I,add_comm] using (Finset.sum_erase_add Finset.univ (fun i => (x i).val) (Finset.mem_univ l)).symm
  let g (r : ℕ) (x : W) := if r ≤ 6 then (z x+T x+5*r*u x)%H else z x+H*u x
  have packed (x y : W) (e : z x+H*u x=z y+H*u y) : x=y := by
    have e' := congrArg (fun w : ℕ => w%H) e
    have zz : z x=z y := by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (zb x),Nat.mod_eq_of_lt (zb y)] using e'
    rw [zz] at e; exact recover _ _ (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)) zz
  have du (x y : W) (ne : x≠y) (r : ℕ) (h : g r x=g r y) : u x≠u y := by
    intro e
    by_cases le : r ≤ 6
    · have M : (z x+(T y+5*r*u y)) ≡ (z y+(T y+5*r*u y)) [MOD H] := by
        simpa [Nat.ModEq,g,le,tEq _ _ e,e,Nat.add_assoc] using h
      have Z := Nat.ModEq.add_right_cancel' _ M
      apply ne (recover _ _ e ?_)
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (zb x),Nat.mod_eq_of_lt (zb y)] using Z
    · exact ne (packed x y (by simpa [g,le] using h))
  have one (x y : W) (ne : x≠y) (r s : ℕ) (e : g r x=g r y) (d : g s x=g s y) : r=s := by
    by_contra rs
    by_cases hr : r≤6
    · by_cases hs : s≤6
      · exact du _ _ ne r e (outer_two_slopes H _ _ _ _ _ _ r s hH (ub x) (ub y) hr hs rs
          (by simpa [g,hr] using e) (by simpa [g,hs] using d))
      · exact ne (packed _ _ (by simpa [g,hs] using d))
    · exact ne (packed _ _ (by simpa [g,hr] using e))
  have offset (x : W) (r : ℕ) (hr : r≤6) : T x+5*r*u x < H := by
    have h := Nat.mul_le_mul (show 5*r≤30 by omega) (show u x≤15 by have := ub x; omega)
    have := tb x; omega
  have two (x y : W) (ne : x≠y) (r : ℕ) (e : g r x=g r y) : 2 ≤ hammingDist x y := by
    have uv := du _ _ ne r e
    by_cases zz : z x=z y
    · by_cases hr : r≤6
      · have eq : z y+(T x+5*r*u x) ≡ z y+(T y+5*r*u y) [MOD H] := by
          simpa [Nat.ModEq,g,hr,zz,Nat.add_assoc] using e
        have O := Nat.ModEq.add_left_cancel' _ eq
        change (T x+5*r*u x)%H=(T y+5*r*u y)%H at O
        rw [Nat.mod_eq_of_lt (offset _ _ hr),Nat.mod_eq_of_lt (offset _ _ hr)] at O
        by_cases zero : r=0
        · subst r
          simp at O
          exact same_sum_two_differences _ _ ne (by rw [sum,sum,zz,O])
        · exfalso
          have far (v w : W) (lt : u v<u w) : T v+5*r*u v < T w+5*r*u w := by
            have h := Nat.mul_le_mul_left (5*r) (show u v+1 ≤ u w from lt)
            rw [Nat.mul_add,Nat.mul_one] at h; have := tb v; omega
          rcases lt_or_gt_of_ne uv with h|h
          · exact (far x y h).ne O
          · exact (far y x h).ne O.symm
      · exact (ne (packed _ _ (by simpa [g,hr] using e))).elim
    · obtain ⟨i,hi⟩ : ∃ i : I, x i.val≠y i.val := by
        by_contra! h; apply uv; have eq : R x=R y := funext h; exact congrArg (fun w : P => (Fintype.equivFin P w).val) eq
      let D := Finset.univ.filter (fun k => x k≠y k)
      have im : i.val∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      have lm : l∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => zz (congrArg Fin.val h)⟩
      exact Finset.one_lt_card.mpr ⟨i.val,im,l,lm,(Finset.mem_erase.mp i.property).1⟩
  let f (k : Fin s) (x : W) := g (k.val+1) x
  refine ⟨f,?_,?_⟩
  · intro k x; by_cases h : k.val < 6
    · simpa [f,g,h,show k.val+1≤6 by omega] using Nat.mod_lt (z x+T x+5*(k.val+1)*u x) (by omega : 0 < H)
    · simp only [f,g,if_neg h,if_neg (show ¬ k.val+1 ≤ 6 by omega)]
      have b := Nat.mul_le_mul_left H (show u x+1≤16 from ub x)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H 16] at b; have := zb x; omega
  · intro x y ne
    let A := Finset.univ.filter (fun i => f i x=f i y)
    have ca : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi k hk
      have e := one x y ne _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
      exact Fin.ext (Nat.add_right_cancel e)
    have count := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin j))) (fun i => x i=y i)
    change _+hammingDist x y=Finset.univ.card at count
    simp only [Finset.card_univ,Fintype.card_fin] at count
    change _+A.card+_ < j
    by_cases e : (∑ i,(x i).val)%H=(∑ i,(y i).val)%H
    · rw [if_pos e]
      have zero : g 0 x=g 0 y := by simpa [g,sum] using e
      have ax : A=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have E := one x y ne 0 (i.val+1) zero (Finset.mem_filter.mp hi).2
        omega
      have := two x y ne 0 zero; rw [ax,Finset.card_empty]; omega
    · rw [if_neg e]
      by_cases nz : A.Nonempty
      · obtain ⟨k,hk⟩ := nz
        have := two x y ne (k.val+1) (Finset.mem_filter.mp hk).2; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp nz,Finset.card_empty]
        have pos := hammingDist_pos.mpr ne
        omega
