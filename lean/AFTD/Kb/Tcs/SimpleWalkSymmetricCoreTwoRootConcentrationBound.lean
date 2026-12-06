import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkSymmetricCoreTwoPathIndexFormula
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.Potential

/-!
# simple_walk_symmetric_core_two_root_concentration_bound

Topic: graphs   Node: 70a215212276

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For arbitrary positive lengths a≤b on a connected core of order p with symmetric hitting times mR, assume the two roots have matching R-profiles up to a permutation. Their two-arm index exceeds the index with both arms at the long-arm root by at most ab R(r,s)(m+2p+2b).
-/

open Finset
namespace ArmSeparation

theorem mix_abs (a b x y z : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*|a*x+b*y-z| ≤ a*|(a+b)*x-z|+b*|(a+b)*y-z| := by
  rw [←abs_of_nonneg (add_nonneg ha hb),←abs_mul]
  have he : (a+b)*(a*x+b*y-z)=a*((a+b)*x-z)+b*((a+b)*y-z) := by ring
  rw [he,abs_of_nonneg (add_nonneg ha hb)]
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*((a+b)*x-z)) (b*((a+b)*y-z))

theorem mix_row {V : Type*} [Fintype V] (e : Equiv.Perm V) (f g : V → ℚ)
    (he : ∀ x, f (e x)=g x) (a b z : ℚ) (ha : 0<a) (hb : 0<b) :
    (∑ v, |a*f v+b*g v-z|) ≤ ∑ v, |(a+b)*g v-z| := by
  have hr : (∑ v, |(a+b)*f v-z|) = ∑ v, |(a+b)*g v-z| := by
    rw [←Equiv.sum_comp e (fun v => |(a+b)*f v-z|)]; simp only [he]
  have h := sum_le_sum (s:=univ) (fun v hv => mix_abs a b (f v) (g v) z ha.le hb.le)
  simp only [sum_add_distrib,← mul_sum,hr] at h
  apply le_of_mul_le_mul_left (a:=a+b) _ (add_pos ha hb)
  linarith only [h]

theorem shifted_row {V : Type*} [Fintype V] (e : Equiv.Perm V) (f g : V → ℚ)
    (he : ∀ x, f (e x)=g x) (a b z d : ℚ) (ha : 0<a) (hb : 0<b) (hd : 0≤d) :
    (∑ v, |a*f v+b*g v-d-z|) ≤ (∑ v, |(a+b)*g v-z|) + Fintype.card V*d := by
  have one v : |a*f v+b*g v-d-z| ≤ |a*f v+b*g v-z|+d := by
    rw [show a*f v+b*g v-d-z=(a*f v+b*g v-z)+(-d) by ring]
    simpa only [abs_neg,abs_of_nonneg hd] using abs_add_le (a*f v+b*g v-z) (-d)
  have hh := sum_le_sum (s:=univ) (fun v hv => one v)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add_left (mix_row e f g he a b z ha hb) _)

theorem mix_pairs {V : Type*} [Fintype V] (e : Equiv.Perm V) (f g : V → ℚ)
    (he : ∀ x,f (e x)=g x) (a b : ℚ) (ha : 0<a) (hb : 0<b) :
    (∑ x, ∑ y, |(a*f y+b*g y)-(a*f x+b*g x)|) ≤ ∑ x,∑ y,|(a+b)*g y-(a+b)*g x| := by
  have hh := mix_row (e.prodCongr e) (fun xy : V × V => f xy.2-f xy.1)
    (fun xy : V × V => g xy.2-g xy.1) (by intro xy; simp [he]) a b 0 ha hb
  simp only [Fintype.sum_prod_type,sub_zero,mul_sub] at hh
  convert hh using 1 <;> apply sum_congr rfl <;> intro x hx <;> apply sum_congr rfl <;>
    intro y hy <;> congr 1 <;> ring
end ArmSeparation

open Finset SplitArmBlocks
namespace ArmSeparation
theorem three_row {p : ℕ} (e : Equiv.Perm (Fin p)) (f g h : Fin p → ℚ)
    (he : ∀ x, f (e x)=g x) (hsum : ∑ v,h v=∑ v,g v) (a b M z c d : ℚ)
    (ha : 0<a) (hb : 0<b) (hd : 0≤d) :
    (∑ v, (M*h v+(c+|a*f v+b*g v-d-z|))) ≤
      (∑ v, (M*g v+(c+|(a+b)*g v-z|)))+(p:ℚ)*d := by
  have hh := shifted_row e f g he a b z d ha hb hd
  simp only [Fintype.card_fin] at hh
  simp only [sum_add_distrib,←mul_sum,hsum]
  linarith only [hh]

theorem blocks_bound {p : ℕ} (R : Fin p → Fin p → ℚ) (hs : ∀ x y,R y x=R x y)
    (hz : ∀ x,R x x=0) (hn : ∀ x y,0≤R x y) (r s : Fin p)
    (e : Equiv.Perm (Fin p)) (he : ∀ x,R (e x) r=R x s)
    (a b : ℕ) (ha : 0<a) (hab : a≤b) (M : ℚ) :
    let K := fun x y => M*R x y
    let D := ArmSeparation.dip (ArmSeparation.potential R a b r s)
    let T := ArmSeparation.dip (ArmSeparation.potential R a b s s)
    baseBlock K D+mixedBlock M K D r a+mixedBlock M K D s b+crossBlock M K D r s a b ≤
      baseBlock K T+mixedBlock M K T s a+mixedBlock M K T s b+crossBlock M K T s s a b +
        (a:ℚ)*b*R r s*(2*p+M+((b:ℚ)-a)) := by
  let K (x y) := M*R x y
  let P := ArmSeparation.potential R a b r s
  let P₀ := ArmSeparation.potential R a b s s
  have h₀ (v) : P₀ v=((a:ℚ)+b)*R v s := by dsimp [P₀,ArmSeparation.potential]; ring
  have h₀s : P₀ s=0 := by rw [h₀,hz,mul_zero]
  have hPr : P r=(b:ℚ)*R r s := by simp [P,ArmSeparation.potential,hz]
  have hPs : P s=(a:ℚ)*R r s := by simp [P,ArmSeparation.potential,hz,hs r s]
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hb' : (0:ℚ)<b := by exact_mod_cast ha.trans_le hab
  have hc : baseBlock K (ArmSeparation.dip P) ≤ baseBlock K (ArmSeparation.dip P₀) := by
    have h := mix_pairs e (R · r) (R · s) he a b ha' hb'
    unfold baseBlock
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [sum_add_distrib]
    apply add_le_add_right
    change (∑ x, ∑ y, |P y-P x|) ≤ ∑ x, ∑ y, |P₀ y-P₀ x|
    simp only [h₀]; exact h
  have hsum : (∑ v,R v r)=∑ v,R v s := by
    rw [←Equiv.sum_comp e (R · r)]; simp only [he]
  have mh (w : Fin p) (q : ℕ) (hrow : (∑ v,R v w)=∑ v,R v s) (hw : 0≤P w) :
      mixedBlock M K (ArmSeparation.dip P) w q ≤ mixedBlock M K (ArmSeparation.dip P₀) s q + (q:ℚ)*((p:ℚ)*P w) := by
    have h₁ (i : Fin q) := three_row e (R · r) (R · s) (R · w) he hrow a b M
      (Q M q i.val) (M*Depth i.val) (P w) ha' hb' hw
    have h₂ := sum_le_sum (s:=univ) (fun i hi => h₁ i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
    unfold mixedBlock ArmSeparation.dip
    have huw (v) : K w v=M*R v w := congrArg (M*·) (hs v w)
    have hus (v) : K s v=M*R v s := congrArg (M*·) (hs v s)
    simp only [huw,hus,h₀s,sub_zero,h₀]
    exact h₂
  have hA := mh r a hsum (hPr ▸ mul_nonneg (Nat.cast_nonneg _) (hn r s))
  have hB := mh s b rfl (hPs ▸ mul_nonneg (Nat.cast_nonneg _) (hn r s))
  have hcross : crossBlock M K (ArmSeparation.dip P) r s a b ≤ crossBlock M K (ArmSeparation.dip P₀) s s a b+
      (a:ℚ)*b*((M+((b:ℚ)-a))*R r s) := by
    have hv : P s-P r ≤ 0 := by
      rw [hPs,hPr]; exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (hn r s))
    have hterm (i : Fin a) (j : Fin b) :
        K r s + M*(Depth i.val+Depth j.val)+|ArmSeparation.dip P r s+Q M b j.val-Q M a i.val| ≤
        (K s s+M*(Depth i.val+Depth j.val)+|ArmSeparation.dip P₀ s s+Q M b j.val-Q M a i.val|)+
        (M+((b:ℚ)-a))*R r s := by
      have h := abs_add_le (P s-P r) (Q M b j.val-Q M a i.val)
      rw [abs_of_nonpos hv,← add_sub_assoc] at h
      simp only [K,hz,mul_zero,ArmSeparation.dip,sub_self,zero_add]
      rw [hPr,hPs] at h ⊢
      linarith only [h]
    have ht := sum_le_sum (s:=univ) (fun i hi => sum_le_sum (s:=univ) (fun j hj => hterm i j))
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    dsimp [crossBlock]
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [ht]
  change _ ≤ _ + _
  rw [hPr] at hA; rw [hPs] at hB
  change baseBlock K (ArmSeparation.dip P)+mixedBlock M K (ArmSeparation.dip P) r a+mixedBlock M K (ArmSeparation.dip P) s b+crossBlock M K (ArmSeparation.dip P) r s a b ≤
    baseBlock K (ArmSeparation.dip P₀)+mixedBlock M K (ArmSeparation.dip P₀) s a+mixedBlock M K (ArmSeparation.dip P₀) s b+crossBlock M K (ArmSeparation.dip P₀) s s a b+_
  linarith only [hc,hA,hB,hcross]
end ArmSeparation

open ArmSeparation

theorem simple_walk_symmetric_core_two_root_concentration_bound {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected)
    (hm : 0 < G.edgeFinset.card) (R : Fin p → Fin p → ℚ)
    (hs : ∀ x y,R y x=R x y) (hz : ∀ x,R x x=0) (hn : ∀ x y,0≤R x y)
    (hh : ∀ x y, simple_walk_mean_hit G x y=(G.edgeFinset.card:ℚ)*R x y)
    (r s : Fin p) (e : Equiv.Perm (Fin p)) (he : ∀ x,R (e x) r=R x s)
    (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)) ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr s)) +
      (a:ℚ)*b*R r s*((G.edgeFinset.card:ℚ)+2*p+2*b) := by
  have eqn := simple_walk_symmetric_core_two_path_index_formula G hc hm R hs hh a b
  rw [eqn r s ha (ha.trans_le hab),eqn s s ha (ha.trans_le hab)]
  have h := blocks_bound R hs hz hn r s e he a b ha hab ((G.edgeFinset.card+(a+b):ℕ):ℚ)
  dsimp only at h ⊢
  push_cast at h ⊢
  linarith only [h]
