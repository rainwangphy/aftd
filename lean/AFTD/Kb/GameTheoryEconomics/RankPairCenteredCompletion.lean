import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankWalkPeriod
import AFTD.Kb.GameTheoryEconomics.RankPairDyckSigns
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_centered_completion

Topic: social_choice   Node: ce572c1d2a76

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Integer displacement construction for arXiv:2612.15764 §10 via the transfer-key method. Compare https://gustavnordh.com/perfskolfinal.pdf#page=11 and the modular theorem https://doi.org/10.1090/S0002-9939-1952-0050579-7. Experiments 101259, 101354, 101426 and 101427.

For any natural b,m let h be a list of m natural numbers bounded by 2b, with sum mb. There exist two bijections A,B from the disjoint union of Fin (2b+1) with Fin m onto Fin (2b+1+m). On the first summand A(i)+b=B(i)+i, and on the second A(j)+b=B(j)+h(j). Equivalently the displacement multiset consists of one copy of every integer from −b through b together with all h(j)−b.
-/

open Finset
open scoped Classical

namespace RankWalk
variable {m b : ℕ}

def depth (U : Finset ℕ) (k : ℕ) : ℤ := 2*((U.filter (· < k)).card:ℤ) - k

lemma step_depth {U V : Finset ℕ} {h : ℕ} (e : Step U V h) (k : ℕ) :
    depth V k = depth U (k+1) + 1 - (if h ≤ k then 0 else 2) := by
  have hi : h ∉ U.filter (· < k+1) := fun a => e.1 (mem_filter.mp a).1
  have eq := congrArg (fun W : Finset ℕ => (W.filter (· < k+1)).card) e.2
  have eq' : ((V.image Nat.succ).filter (· < k+1)) = (V.filter (· < k)).image Nat.succ := by
    ext x
    simp only [mem_filter,mem_image]
    exact ⟨fun ⟨⟨y,hy,eq⟩,lt⟩ => ⟨y,⟨hy,by omega⟩,eq⟩,
      fun ⟨y,⟨hy,lt⟩,eq⟩ => ⟨⟨y,hy,eq⟩,by omega⟩⟩
  have zn : 0 ∉ (V.filter (· < k)).image Nat.succ := by simp
  simp only [filter_insert, Nat.zero_lt_succ, if_true,eq',card_insert_of_notMem zn,
    card_image_of_injective _ Nat.succ_injective] at eq
  unfold depth
  by_cases h' : h ≤ k
  · rw [if_pos (by omega : h < k+1),card_insert_of_notMem hi] at eq
    rw [if_pos h']
    omega
  rw [if_neg (by omega : ¬h < k+1)] at eq
  rw [if_neg h']
  omega

lemma has_first (U : Finset ℕ) (b : ℕ)  :
    ∃ r, r ≤ 2*b ∧ (∀ j, j ≤ 2*b → depth U r ≤ depth U j) ∧
      ∀ j, j < r → depth U r < depth U j := by
  let S := Iic (2*b)
  have ne : S.Nonempty := ⟨0,mem_Iic.mpr (Nat.zero_le _)⟩
  obtain ⟨r,hr,h⟩ := exists_min_image S (depth U) ne
  let A := S.filter fun i => depth U i = depth U r
  have ha : A.Nonempty := ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have k := mem_filter.mp (A.min'_mem ha)
  have up : A.min' ha ≤ 2*b := mem_Iic.mp k.1
  refine ⟨_,up,?_,?_⟩
  · exact fun j hj => k.2.trans_le (h j (mem_Iic.mpr hj))
  · intro j lt
    have mem : j ∈ S := mem_Iic.mpr (lt.le.trans up)
    exact lt_of_le_of_ne (k.2.trans_le (h j mem)) fun eq =>
      lt.not_ge (A.min'_le _ (mem_filter.mpr ⟨mem,eq.symm.trans k.2⟩))

lemma falls {U V : Finset ℕ} {h r s : ℕ}
    (e : Step U V h) (pos : 0 < r)
    (hr : r ≤ 2*b) (low : ∀ j, j ≤ 2*b → depth U r ≤ depth U j)
    (hs : s ≤ 2*b) (early : ∀ j, j < s → depth V s < depth V j)
    (sz : V.card = b) (bound : ∀ x ∈ V, x < 2*b) : s < r := by
  have ls : s < 2*b := by
    by_contra! bad
    have er := early 0 (by omega)
    rw [show s = 2*b by omega] at er
    have v : V.filter (· < 2*b) = V := filter_true_of_mem bound
    simp [depth,v,sz] at er
  by_contra! rs
  have less := early (r-1) (by omega)
  rw [step_depth e,step_depth e,Nat.sub_add_cancel pos] at less
  have := low (s+1) ls
  split_ifs at less <;> omega

open Fin.NatCast in
lemma rotate [NeZero m] (h : Fin m → ℕ) (P : Equiv.Perm (Fin m)) (U : ℕ → Finset ℕ)
    (endU : U m = U 0)
    (sz : ∀ i, i ≤ m → (U i).card = b ∧ ∀ x ∈ U i, x < 2*b)
    (step : ∀ i : Fin m, Step (U i.val) (U (i.val+1)) (h (P i))) :
    ∃ (Q : Equiv.Perm (Fin m)) (V : ℕ → Finset ℕ),
      V m = V 0 ∧ (V 0).card = b ∧ (∀ x ∈ V 0, x < 2*b) ∧
      (∀ r, r ≤ 2*b → 0 ≤ depth (V 0) r) ∧
      ∀ i : Fin m, Step (V i.val) (V (i.val+1)) (h (Q i)) := by
  choose r lim small early using (fun i : Fin m => has_first (U i.val) b)
  obtain ⟨a,_,min_a⟩ := exists_min_image univ r univ_nonempty
  let next (i : Fin m) : Fin m := i + 1
  have sn (i : Fin m) : U (i.val + 1) = U (next i).val := by
    have v : (next i).val = (i.val+1)%m := by
      simpa [next] using (Fin.val_natCast (i.val+1) m)
    rw [v]
    by_cases lt : i.val+1 < m
    · rw [Nat.mod_eq_of_lt lt]
    rw [show i.val+1=m by omega,Nat.mod_self,endU]
  have ga : r a = 0 := by
    by_contra! bad
    have e := step a
    rw [sn] at e
    exact (min_a (next a) (mem_univ _)).not_gt (falls e (by omega)
      (lim a) (small a) (lim _) (early _) (sz _ (next a).isLt.le).1 (sz _ (next a).isLt.le).2)
  let V (k : ℕ) := U (a+(k:Fin m)).val
  have v0 : V 0 = U a.val := by simp [V]
  refine ⟨(Equiv.addLeft a).trans P,V,?_,?_,?_,?_,?_⟩
  · simp [V]
  · rw [v0]; exact (sz _ a.isLt.le).1
  · rw [v0]; exact (sz _ a.isLt.le).2
  · rw [v0]
    intro j hj
    have q := small a j hj
    rw [ga] at q
    simpa [depth] using q
  · intro i
    have e := step (a+i)
    rw [sn] at e
    simpa [V,next,add_assoc] using e

end RankWalk


namespace RankWalk

lemma advancement {U V : Finset ℕ} {h : ℕ} (step : Step U V h)
    (f : ℕ → ℤ) (i : ℕ) :
    (∑ x ∈ U, f (i+x)) + f (i+h) = f i + ∑ x ∈ V, f (i+1+x) := by
  have z : 0 ∉ V.image Nat.succ := by simp
  have e := congrArg (fun W : Finset ℕ => ∑ x ∈ W, f (i+x)) step.2
  simp only [sum_insert step.1,sum_insert z,add_zero,sum_image Nat.succ_injective.injOn] at e
  rw [add_comm,e]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  omega

lemma sweep {m : ℕ} (B : Fin m → ℕ) (V : ℕ → Finset ℕ) (last : V m = V 0)
    (e : ∀ i : Fin m, Step (V i.val) (V (i.val+1)) (B i)) (f : ℕ → ℤ) :
    (∑ x ∈ V 0, f x) + (∑ i : Fin m, f (i.val+B i)) =
      (∑ i : Fin m, f i.val) + ∑ x ∈ V 0, f (m+x) := by
  let W := fun i => ∑ x ∈ V i, f (i+x)
  have z := sum_range_sub W m
  rw [← Fin.sum_univ_eq_sum_range] at z
  have q : (∑ i : Fin m, (f (i.val+B i) - f i.val)) = W m - W 0 := by
    rw [← z]
    apply sum_congr rfl
    intro i _
    have a : W i.val + f (i.val+B i) = f i.val + W (i.val+1) := advancement (e i) f _
    omega
  simp only [W,last,zero_add,sum_sub_distrib] at q
  omega

lemma mkset {b : ℕ} (U : Finset ℕ) (sz : U.card = b)
    (bound : ∀ x ∈ U, x < 2*b) (d : ∀ r, r ≤ 2*b → 0 ≤ depth U r) :
    ∃ (S : Finset (Fin (2*b))) (hs : S.card = b),
      (∀ i, (S.orderEmbOfFin hs i).val ≤ 2*i.val) ∧ U = S.image Fin.val := by
  let S := U.attach.image fun x => (⟨x.val,bound _ x.property⟩ : Fin (2*b))
  have eq : U = S.image Fin.val := by ext i; simp [S, image_image]
  have hs : S.card = b := by
    rw [eq,card_image_of_injective _ Fin.val_injective] at sz
    exact sz
  refine ⟨S,hs,fun i => ?_,eq⟩
  let e := S.orderEmbOfFin hs
  have r := d (e i).val (e i).isLt.le
  have shape : (S.filter fun x => x.val < (e i).val) = (Iio i).map e.toEmbedding := by
    have t : univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hs
    have a : ((univ.map e.toEmbedding).filter fun x => x.val < (e i).val) =
        (Iio i).map e.toEmbedding := by
      rw [filter_map]
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_Iio,Function.comp_apply]
      exact e.lt_iff_lt
    rwa [t] at a
  unfold depth at r
  rw [eq,filter_image,card_image_of_injective _ Fin.val_injective,shape,card_map,Fin.card_Iio] at r
  change (e i).val ≤ _
  omega

end RankWalk


namespace RankWalk

variable {m b : ℕ}

def placed (G : Equiv.Perm (Fin (2*b+1))) (m : ℕ) (i : Fin (2*b+1)) :=
  if i.val < b then (G i).val else m + (G i).val

lemma placed_sum {S : Finset (Fin (2*b))}
    (G : Equiv.Perm (Fin (2*b+1))) (m : ℕ) (f : ℕ → ℤ)
    (middle : G ⟨b,by omega⟩ = Fin.last (2*b))
    (mem : ∀ x : Fin (2*b), x ∈ S ↔ (G.symm x.castSucc).val < b) :
    (∑ i, f (placed G m i)) + (∑ x ∈ S.image Fin.val, f (m+x)) =
      (∑ x ∈ S.image Fin.val, f x) + ∑ i : Fin (2*b+1), f (m+i.val) := by
  have eq (g : ℕ → ℤ) :
      (∑ x ∈ S.image Fin.val, g x) =
        ∑ i : Fin (2*b+1), if i.val < b then g (G i).val else 0 := by
    rw [sum_image Fin.val_injective.injOn,← Equiv.sum_comp G.symm]
    simp only [Equiv.apply_symm_apply]
    rw [Fin.sum_univ_castSucc]
    have e : G.symm (Fin.last (2*b)) = ⟨b,by omega⟩ := G.symm_apply_eq.mpr middle.symm
    rw [e,if_neg (by simp),add_zero]
    simp_rw [← mem]
    simp
  rw [eq (fun x => f (m+x)),eq f,← Equiv.sum_comp G (fun i => f (m+i.val))]
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by unfold placed; split <;> simp)

abbrev Parts (b m : ℕ) := Fin (2*b+1) ⊕ Fin m

noncomputable def permFrom {g : Parts b m → ℕ}
    (h : ∀ f : ℕ → ℤ, ∑ i, f (g i) = ∑ i ∈ range (2*b+1+m), f i) :
    Parts b m ≃ Fin (2*b+1+m) := by
  have cnt (a : ℕ) :
      (((univ.filter fun i => g i = a).card) : ℤ) =
        if a < 2*b+1+m then 1 else 0 := by
    simpa [sum_boole] using h (fun j => if j = a then 1 else 0)
  have bd (i : Parts b m) : g i < 2*b+1+m := by
    have pos : 0 < (univ.filter fun j => g j = g i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    by_contra! no
    have := cnt (g i)
    rw [if_neg no.not_gt] at this
    omega
  refine Equiv.ofBijective (fun i => ⟨g i,bd i⟩) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Parts]⟩
  intro i j e
  have eq : g i = g j := congrArg Fin.val e
  have le : (univ.filter fun k => g k = g j).card ≤ 1 := by have := cnt (g j); split at this <;> omega
  exact card_le_one.mp le i (mem_filter.mpr ⟨mem_univ _,eq⟩) j (mem_filter.mpr ⟨mem_univ _,rfl⟩)

lemma lengths (f : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range (k+m), f i) =
      (∑ i : Fin m, f i.val) + ∑ i : Fin k, f (m+i.val) := by
  rw [Nat.add_comm k m,sum_range_add]
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f (m+i))]

lemma splice {S : Finset (Fin (2*b))} (G H : Equiv.Perm (Fin (2*b+1)))
    (p : ∀ i, (G i).val + b = i.val + (H i).val)
    (middle : G ⟨b,by omega⟩ = Fin.last (2*b))
    (mem : ∀ x : Fin (2*b), x ∈ S ↔ (G.symm x.castSucc).val < b)
    (g : Fin m → ℕ)
    (tally : ∀ f : ℕ → ℤ, (∑ x ∈ S.image Fin.val, f x) + (∑ i : Fin m, f (i.val+g i)) =
      (∑ i : Fin m, f i.val) + ∑ x ∈ S.image Fin.val, f (m+x)) :
    ∃ A B : Parts b m ≃ Fin (2*b+1+m),
      (∀ i, (A (.inl i)).val + b = (B (.inl i)).val + (H i).val) ∧
      ∀ j, (A (.inr j)).val + b = (B (.inr j)).val + g j := by
  let X : Parts b m → ℕ := Sum.elim (placed G m) (fun i => i.val + g i)
  let Y : Parts b m → ℕ := Sum.elim (placed (Equiv.refl _) m) (fun i => b + i.val)
  have xx (f : ℕ → ℤ) : ∑ i, f (X i) = ∑ i ∈ range (2*b+1+m), f i := by
    have u := placed_sum G m f middle mem
    have v := tally f
    rw [lengths (m:=m),Fintype.sum_sum_type]
    simp only [X,Sum.elim_inl,Sum.elim_inr]
    omega
  have yy (f : ℕ → ℤ) : ∑ i, f (Y i) = ∑ i ∈ range (2*b+1+m), f i := by
    rw [Fintype.sum_sum_type]
    simp only [Y,Sum.elim_inl,Sum.elim_inr,placed,Equiv.refl_apply]
    let L (i : ℕ) := f (if i < b then i else m+i)
    change (∑ i : Fin (2*b+1), L i.val) + _ = _
    rw [Fin.sum_univ_eq_sum_range,show 2*b+1=b+(b+1) by omega,sum_range_add]
    have h₁ : (∑ i ∈ range b, L i) = ∑ i ∈ range b, f i := by
      exact sum_congr rfl fun i hi => by simp [L,mem_range.mp hi]
    have h₂ : (∑ i ∈ range (b+1), L (b+i)) = ∑ i ∈ range (b+1), f (b+m+i) := by
      exact sum_congr rfl fun i hi => by simp [L,show m+(b+i)=b+m+i by omega]
    rw [h₁,h₂,show b+(b+1)+m=b+m+(b+1) by omega,sum_range_add f (b+m),sum_range_add f b]
    rw [Fin.sum_univ_eq_sum_range (fun i => f (b+i))]
    omega
  refine ⟨permFrom xx,permFrom yy,?_,?_⟩
  · intro i
    change placed G m i + b = placed (Equiv.refl _) m i + (H i).val
    have := p i
    unfold placed
    simp only [Equiv.refl_apply]
    split <;> omega
  · intro j
    change j.val + g j + b = b + j.val + g j
    omega

end RankWalk

theorem rank_pair_centered_completion (b m : ℕ) (h : Fin m → ℕ)
    (bound : ∀ i, h i ≤ 2*b) (total : ∑ i, h i = m*b) :
    ∃ A B : Fin (2*b+1) ⊕ Fin m ≃ Fin (2*b+1+m),
      (∀ i, (A (.inl i)).val + b = (B (.inl i)).val + i.val) ∧
      ∀ j, (A (.inr j)).val + b = (B (.inr j)).val + h j := by
  have existsWalk :
      ∃ (Q : Equiv.Perm (Fin m)) (V : ℕ → Finset ℕ),
        V m = V 0 ∧ (V 0).card = b ∧ (∀ x ∈ V 0, x < 2*b) ∧
        (∀ r, r ≤ 2*b → 0 ≤ RankWalk.depth (V 0) r) ∧
        ∀ i : Fin m, RankWalk.Step (V i.val) (V (i.val+1)) (h (Q i)) := by
    by_cases zero : m = 0
    · subst m
      refine ⟨Equiv.refl _,fun _ => range b,rfl,card_range _,?_,?_,fun x => Fin.elim0 x⟩
      · intro x hx
        have := mem_range.mp hx
        omega
      intro r hr
      have fil : (range b).filter (· < r) = range (min b r) := by ext; simp
      unfold RankWalk.depth
      rw [fil,card_range]
      omega
    have : NeZero m := ⟨zero⟩
    obtain ⟨P,U,last,sz,step⟩ := rank_walk_period m b h bound total
    exact RankWalk.rotate h P U last sz step
  obtain ⟨Q,V,last,sz,bd,d,e⟩ := existsWalk
  obtain ⟨S,hs,dyck,eq⟩ := RankWalk.mkset _ sz bd d
  obtain ⟨f,P,spec⟩ := rank_pair_dyck_signs b S hs dyck
  obtain ⟨G,H,p,middle,mem⟩ := RankDyck.center f P spec
  obtain ⟨A,B,x,y⟩ := RankWalk.splice G H p middle mem (fun i => h (Q i))
    (fun f => by rw [← eq]; exact RankWalk.sweep _ V last e f)
  let R := Equiv.sumCongr H.symm Q.symm
  refine ⟨R.trans A,R.trans B,?_,?_⟩
  · intro i
    simpa [R] using x (H.symm i)
  · intro j
    simpa [R] using y (Q.symm j)
