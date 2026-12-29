import AFTD.Prelude
import AFTD.Kb.Tcs.MomentCurveTwoCrossings
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# moment_curve_pruned_forest

Topic: graphs   Node: a2de2f6864a0

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Pruning the moment curve forest while retaining parallel crossings and many fresh pairs.

For a field of prime order p at least seven with d=p−2 put P=p^(d−2). For every b between p times the integer quotient (P+p−2)/(p−1) and p^(d−1), one can choose a row set R of size p^(d−1)+(p−1)b and centers B with |B|(p−1)+p=|R|. Two additional centers have component labels t and t+1 along their translates. The negative moment translates of all these centers lie in R. Those in B have constant component label and propagate every predicate within each fibre in R. Among all selected centers, including the two additional ones, there is a subset of at least P centers each having two consecutive rows that lie on no other selected translate.
-/

namespace WGPrune
open Finset

theorem many_fresh {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [DecidableEq V]
    (c : F → V) (D R : Finset V) (cov : ∀ r ∈ R, ∃ w ∈ D, ∃ t, w - c t = r)
    (P : ℕ) (quota : P * Fintype.card F + 4 * (D.card * Fintype.card F - R.card) ≤
      D.card * Fintype.card F) :
    ∃ A : Finset V, A ⊆ D ∧ P ≤ A.card ∧ ∀ w ∈ A, ∃ j : F, ∀ t : F,
      (w - c j + c t ∈ D ↔ t = j) ∧ (w - c (j+1) + c t ∈ D ↔ t = j+1) := by
  classical
  let U := D ×ˢ (univ : Finset F)
  let row : V × F → V := fun x => x.1 - c x.2
  have reps : ∀ r ∈ R, ∃ x ∈ U, row x = r := by
    intro r hr
    obtain ⟨w,hw,t,ht⟩ := cov r hr
    exact ⟨(w,t),mem_product.mpr ⟨hw,mem_univ _⟩,ht⟩
  choose! pick hpick hrow using reps
  have hinj : Set.InjOn pick ↑R := by
    intro r hr s hs e
    exact (hrow r hr).symm.trans ((congrArg row e).trans (hrow s hs))
  have sub : R.image pick ⊆ U := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact hpick r hr
  let E := U \ R.image pick
  have size : U.card = D.card * Fintype.card F := by simp only [U,card_product,card_univ]
  have sizeE : E.card = D.card * Fintype.card F - R.card := by
    unfold E
    rw [card_sdiff_of_subset sub,card_image_of_injOn hinj,size]
  -- Mark every surplus incidence and its representative.
  let bad := E ∪ E.image (pick ∘ row)
  have fixed (x : V × F) (hx : x ∈ U) (he : x ∉ E) : pick (row x) = x := by
    have h : x ∈ R.image pick := by
      by_contra hn
      exact he (mem_sdiff.mpr ⟨hx,hn⟩)
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    rw [hrow r hr]
  have unique (w : V) (hw : w ∈ D) (j : F) (hj : (w,j) ∉ bad) (t : F) :
      w - c j + c t ∈ D ↔ t = j := by
    constructor
    · intro ht
      have fx := fixed (w,j) (mem_product.mpr ⟨hw,mem_univ _⟩)
        (fun h => hj (mem_union_left _ h))
      let y := (w - c j + c t,t)
      have ry : row y = row (w,j) := add_sub_cancel_right _ _
      have py : pick (row y) = (w,j) := (congrArg pick ry).trans fx
      have ne : y ∉ E := by
        intro hy
        exact hj (mem_union_right _ (mem_image.mpr ⟨y,hy,py⟩))
      have fy := fixed y (mem_product.mpr ⟨ht,mem_univ _⟩) ne
      exact congrArg Prod.snd (fy.symm.trans py)
    · rintro rfl
      rwa [sub_add_cancel]
  -- A start is lost only at a marked incidence or one step before it.
  let prev : V × F → V × F := fun x => (x.1,x.2-1)
  let lost := bad ∪ bad.image prev
  let G := U \ lost
  let A := G.image Prod.fst
  have bound : bad.card ≤ E.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have bound' : lost.card ≤ bad.card + bad.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have cover : G ⊆ A ×ˢ (univ : Finset F) :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem Prod.fst hx,mem_univ _⟩
  refine ⟨A,?_,?_,?_⟩
  · intro w hw
    obtain ⟨⟨v,j⟩,hx,rfl⟩ := mem_image.mp hw
    exact (mem_product.mp (mem_sdiff.mp hx).1).1
  · have h := card_le_card cover
    rw [card_product,card_univ] at h
    have hs : U.card ≤ G.card + lost.card := card_le_card_sdiff_add_card
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := F))
    omega
  intro w hw
  obtain ⟨⟨v,j⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hx
  have hv : v ∈ D := (mem_product.mp hu).1
  have h₀ : (v,j) ∉ bad := fun h => hl (mem_union_left _ h)
  have h₁ : (v,j+1) ∉ bad := by
    intro h
    apply hl
    exact mem_union_right _ (mem_image.mpr ⟨(v,j+1),h,Prod.ext rfl (add_sub_cancel_right j 1)⟩)
  exact ⟨j,fun t => ⟨unique v hv j h₀ t,unique v hv (j+1) h₁ t⟩⟩

end WGPrune

namespace WGPrune
open Finset Function

lemma quota {p P h b : ℕ} (hp : 7 ≤ p) (hP : P ≤ h)
    (hc : h*(p-1)+p=p*P) (hb : p*((P+p-2)/(p-1)) ≤ b) :
    p*(h+2-P) ≤ b ∧
    P*p + 4*((b+h+2)*p-(p*P+(p-1)*b)) ≤ (b+h+2)*p := by
  let Q := h+2-P
  have h1 : P+Q=h+2 := by dsimp [Q]; omega
  have h2 : p*Q=h+p := by
    have h3 := congrArg (p * ·) h1
    rw [Nat.mul_add, Nat.mul_add] at h3
    have h4 : h*p=h*(p-1)+h := by
      rw [← Nat.mul_succ, show (p-1).succ=p by omega]
    nlinarith only [h3,h4,hc]
  have h3 : P+p-2=Q*(p-1) := by
    have h4 : p*Q=Q*(p-1)+Q := by
      rw [← Nat.mul_succ, show (p-1).succ=p by omega, Nat.mul_comm]
    omega
  rw [h3,Nat.mul_div_cancel _ (show 0 < p-1 by omega)] at hb
  refine ⟨hb,?_⟩
  have e : (b+h+2)*p = p*P+(p-1)*b+(b+p*Q) := by
    have h4 : b*p=(p-1)*b+b := by
      rw [Nat.mul_comm (p-1), ← Nat.mul_succ, show (p-1).succ=p by omega]
    have h5 := congrArg (· * p) h1
    nlinarith only [h4,h5]
  have f : (b+h+2)*p-(p*P+(p-1)*b) = b+p*Q := by omega
  rw [f,show b+h+2=b+(P+Q) by omega,add_mul,add_mul,mul_comm Q]
  have z := Nat.mul_le_mul_left b hp
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]


omit [Field F] [DecidableEq F] in
lemma reserve {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (δ : F → V) (H : Finset V) (u v : V) (Z : Finset V)
    (hz : Z ⊆ H) (l : V → F) (hl : ∀ z t, z+δ t ∈ Z ↔ t=l z)
    {b : ℕ} (hlow : Fintype.card F * (H.card+2-Z.card) ≤ b)
    (hhigh : b ≤ Fintype.card V) :
    ∃ S : Finset V, S.card=b ∧ (∀ z, z+δ (l z) ∈ H) ∧
      ∀ w ∈ insert u (insert v H), ∀ t, w-δ t ∉ S → t=l (w-δ t) := by
  let K := insert u (insert v H)
  have hzK : Z ⊆ K := hz.trans ((subset_insert _ _).trans (subset_insert _ _))
  let E := ((K \ Z) ×ˢ (univ : Finset F)).image (fun x => x.1-δ x.2)
  have hE : E.card ≤ b := by
    have hK : K.card ≤ H.card+2 := by
      have ha := card_insert_le u (insert v H)
      have hb := card_insert_le v H
      unfold K
      omega
    refine card_image_le.trans ?_
    rw [card_product,card_univ,card_sdiff_of_subset hzK,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hK _)).trans hlow
  obtain ⟨S,hS,_,hs⟩ := exists_subsuperset_card_eq (subset_univ E) hE
    (by rwa [card_univ])
  refine ⟨S,hs,fun z => hz ((hl _ _).mpr rfl),?_⟩
  intro w hw t ht
  apply (hl (w-δ t) t).mp
  rw [sub_add_cancel]
  by_contra h
  exact ht (hS (mem_image.mpr ⟨(w,t),mem_product.mpr
    ⟨mem_sdiff.mpr ⟨hw,h⟩,mem_univ _⟩,rfl⟩))

omit [DecidableEq F] in
lemma active {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (S : Finset V) (l : V → F) (J : V → F → W)
    (hinj : ∀ z t z' t', J z t = J z' t' → z=z' ∧ t=t') :
    ∃ R : Finset W, R.card = Fintype.card V+(Fintype.card F-1)*S.card ∧
      (∀ z t, J z t ∈ R ↔ z ∈ S ∨ t=l z) ∧
      ∀ x ∈ R, ∃ z t, J z t = x := by
  let Y := (S ×ˢ (univ : Finset F)).image fun x => J x.1 x.2
  let T := (univ \ S).image fun z => J z (l z)
  have memY (z : V) (t : F) : J z t ∈ Y ↔ z ∈ S := by
    constructor
    · intro h
      obtain ⟨⟨a,s⟩,ha,he⟩ := mem_image.mp h
      exact (hinj a s z t he).1 ▸ (show a ∈ S from (mem_product.mp ha).1)
    exact fun h => mem_image.mpr ⟨(z,t),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
  have dis : Disjoint Y T := by
    rw [disjoint_left]
    intro x hx ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact (mem_sdiff.mp hz).2 ((memY _ _).mp hx)
  refine ⟨Y ∪ T,?_,?_,?_⟩
  · have hY : Y.card=S.card*Fintype.card F := by
      unfold Y
      rw [card_image_of_injective,card_product,card_univ]
      exact fun a b h => Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2
    have hT : T.card=Fintype.card V-S.card := by
      unfold T
      rw [card_image_of_injective,card_sdiff_of_subset (subset_univ _),card_univ]
      exact fun a b h => (hinj _ _ _ _ h).1
    have hS := card_le_univ S
    have hn : 1 ≤ Fintype.card F := Fintype.card_pos
    have h : S.card*Fintype.card F=(Fintype.card F-1)*S.card+S.card := by
      rw [mul_comm S.card, ← Nat.succ_mul, show (Fintype.card F-1).succ=Fintype.card F by omega]
    rw [card_union_of_disjoint dis,hY,hT,h]
    omega
  · intro z t
    rw [mem_union,memY]
    by_cases h : z ∈ S
    · exact iff_of_true (.inl h) (.inl h)
    rw [or_iff_right h,or_iff_right h]
    constructor
    · intro ht
      obtain ⟨x,_,e⟩ := mem_image.mp ht
      obtain ⟨rfl,he⟩ := hinj x (l x) z t e
      exact he.symm
    · rintro rfl
      exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨⟨z,t⟩,_,e⟩ := mem_image.mp h
      exact ⟨z,t,e⟩
    · obtain ⟨z,_,e⟩ := mem_image.mp h
      exact ⟨z,l z,e⟩


omit [DecidableEq F] in
set_option maxHeartbeats 1200000 in
lemma expand {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [DecidableEq W]
    (p P b : ℕ) (hp : 7 ≤ p) (hf : Fintype.card F=p) (hV : Fintype.card V=p*P)
    (δ : F → V) (H : Finset V) (u v : V) (π : V → F)
    (hc : H.card*(p-1)+p=p*P)
    (level : ∀ w ∈ H, ∀ s t, π (w-δ s)=π (w-δ t))
    (conn : ∀ Q : V → Prop, (∀ w ∈ H, ∀ s t, Q (w-δ s) → Q (w-δ t)) →
        ∀ x y, π x=π y → Q x → Q y)
    (hu : ∀ s, π (u-δ s)=s) (hv : ∀ s, π (v-δ s)=s+1)
    (Z : Finset V) (hz : Z ⊆ H) (hZ : Z.card=P)
    (l : V → F) (hl : ∀ z t, z+δ t ∈ Z ↔ t=l z)
    (hlo : p*((P+p-2)/(p-1)) ≤ b) (hhi : b ≤ p*P)
    (c : F → W) (a g : V → W) (idx : W → V)
    (ia : Injective a) (ig : Injective g) (ag : ∀ x y, a x ≠ g y)
    (ic : Injective c) (ix : ∀ z t, idx (a z-c t)=z)
    (lift : ∀ w s, g w-c s = a (w-δ s)-c (s+1)) :
    ∃ (B R A : Finset W) (U T : W) (ρ : W → F),
      let D := insert U (insert T B)
      R.card = p*P+(p-1)*b ∧ B.card*(p-1)+p=R.card ∧
      (∀ w ∈ D, ∀ s, w-c s ∈ R) ∧
      (∀ w ∈ B, ∀ s t, ρ (w-c s)=ρ (w-c t)) ∧
      (∀ Q : W → Prop, (∀ w ∈ B, ∀ s t, Q (w-c s) → Q (w-c t)) →
        ∀ x ∈ R, ∀ y ∈ R, ρ x=ρ y → Q x → Q y) ∧
      (∀ s, ρ (U-c s)=s) ∧ (∀ s, ρ (T-c s)=s+1) ∧
      A ⊆ D ∧ P ≤ A.card ∧
      ∀ w ∈ A, ∃ j : F, ∀ t : F,
        (w-c j+c t ∈ D ↔ t=j) ∧ (w-c (j+1)+c t ∈ D ↔ t=j+1) := by
  obtain ⟨lim,hq⟩ := quota hp (hZ ▸ card_le_card hz) hc hlo
  obtain ⟨S,hS,anchor,forced⟩ := reserve (b:=b) δ H u v Z hz l hl
    (by rw [hf,hZ]; exact lim) (by rw [hV]; exact hhi)
  let B := S.image a ∪ H.image g
  let K := insert u (insert v H)
  let D := insert (g u) (insert (g v) B)
  have hD : D = S.image a ∪ K.image g := by
    ext w
    simp only [D,K,B,mem_insert,mem_union,image_insert]
    tauto
  have dis (L : Finset V) : Disjoint (S.image a) (L.image g) := by
    rw [disjoint_left]
    intro w x y
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    obtain ⟨j,_,e⟩ := mem_image.mp y
    exact ag i j e.symm
  have bc : B.card=b+H.card := by
    unfold B
    rw [card_union_of_disjoint (dis H),card_image_of_injective _ ia,
      card_image_of_injective _ ig,hS]
  have nu : u ∉ H := by
    intro h
    have e := level u h 0 1
    rw [hu,hu] at e
    exact zero_ne_one e
  have nv : v ∉ H := by
    intro h
    have e := level v h 0 1
    rw [hv,hv] at e
    exact zero_ne_one (add_right_cancel e)
  have ne : u ≠ v := by
    intro h
    have e := hu 0
    rw [h,hv,zero_add] at e
    exact one_ne_zero e
  have dc : D.card=b+H.card+2 := by
    have e : u ∉ insert v H := by simp [ne,nu]
    rw [hD,card_union_of_disjoint (dis K),card_image_of_injective _ ia,
      card_image_of_injective _ ig,hS]
    unfold K
    rw [card_insert_of_notMem e,card_insert_of_notMem nv]
    omega
  let J (z : V) (t : F) := a z - c t
  have inj : ∀ z t z' t', J z t=J z' t' → z=z' ∧ t=t' := by
    intro z t z' t' e
    have h := congrArg idx e
    unfold J at h e
    rw [ix,ix] at h
    subst z'
    exact ⟨rfl,ic (sub_right_inj.mp e)⟩
  obtain ⟨R,hR,memR,rep⟩ := active S (fun z => l z + 1) J inj
  rw [hV,hf,hS] at hR
  have mark (w : V) (hw : w ∈ K) (s : F) : g w-c s ∈ R := by
    rw [lift]
    apply (memR _ _).mpr
    exact or_iff_not_imp_left.mpr fun e => congrArg (· + 1) (forced w hw s e)
  have inside (w : W) (hw : w ∈ D) (s : F) : w-c s ∈ R := by
    rw [hD,mem_union] at hw
    rcases hw with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (memR _ _).mpr (.inl hz)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mark z hz s
  have cov (r : W) (hr : r ∈ R) : ∃ w ∈ D, ∃ t, w - c t = r := by
    obtain ⟨z,t,rfl⟩ := rep r hr
    rw [hD]
    rcases (memR z t).mp hr with h|h
    · exact ⟨a z,mem_union_left _ (mem_image_of_mem _ h),t,rfl⟩
    · have hk : z+δ (l z) ∈ K := mem_insert_of_mem (mem_insert_of_mem (anchor z))
      refine ⟨g (z+δ (l z)),mem_union_right _ (mem_image_of_mem _ hk),l z,?_⟩
      rw [lift,add_sub_cancel_right,h]
  obtain ⟨A,ha,hn,fresh⟩ := many_fresh c D R cov P (by rw [dc,hR,hf]; exact hq)
  refine ⟨B,R,A,g u,g v,π ∘ idx,hR,?_,inside,?_,?_,?_,?_,ha,hn,fresh⟩
  · rw [bc,hR,add_mul,mul_comm b]
    omega
  · intro w hw s t
    rcases mem_union.mp hw with h|h
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      simp only [comp_apply,ix]
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      simp only [comp_apply,lift,ix]
      exact level z hz s t
  · intro Q hQ x hx y hy eq h
    let Q' := fun z : V => Q (J z (l z+1))
    have base (z : V) (t : F) (ht : J z t ∈ R) : Q (J z t) ↔ Q' z := by
      rcases (memR z t).mp ht with h|h
      · have ht' := hQ _ (mem_union_left _ (mem_image_of_mem a h))
        exact ⟨ht' t _,ht' _ t⟩
      rw [h]
    have step : ∀ w ∈ H, ∀ s t, Q' (w-δ s) → Q' (w-δ t) := by
      intro w hw s t h
      have kw : w ∈ K := mem_insert_of_mem (mem_insert_of_mem hw)
      have qq := hQ _ (mem_union_right _ (mem_image_of_mem g hw)) s t
      have ms := mark w kw s
      have mt := mark w kw t
      rw [lift,lift] at qq
      rw [lift] at ms mt
      exact (base _ _ mt).mp (qq ((base _ _ ms).mpr h))
    obtain ⟨z,s,rfl⟩ := rep _ hx
    obtain ⟨r,t,rfl⟩ := rep _ hy
    change π (idx (a z-c s)) = π (idx (a r-c t)) at eq
    rw [ix,ix] at eq
    exact (base r t hy).mpr (conn Q' step z r eq ((base z s hx).mp h))
  · intro s
    simp only [comp_apply,lift,ix,hu]
  · intro s
    simp only [comp_apply,lift,ix,hv]
end WGPrune

open Nat Finset Function in
lemma WGPrune.affine {F : Type*} [Field F] (n : ℕ) (hp : n < ringChar F) (m : ℕ) (hm : m < n) : ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[m] (fun t => t^(m+1)) x = a*x+b := by
    induction m with
    | zero => exact ⟨1,0,one_ne_zero,fun x => by simp⟩
    | succ m ih =>
      obtain ⟨a,b,ha,h⟩ := ih (by omega)
      have hnz : ((m+2 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]
        intro he
        have := Nat.le_of_dvd (show 0 < m+2 by omega) he
        omega
      have e : (fwdDiff (1 : F) fun r => r^(m+2)) =
          ∑ i ∈ range (m+2), (m+2).choose i • (fun r : F => r ^ i) := by
        ext x
        simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
      have z : (∑ i ∈ range m, (m+2).choose i •
          (fwdDiff (1 : F))^[m] (fun r => r ^ i)) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi), smul_zero]
      refine ⟨((m+2 : ℕ) : F)*a, ((m+2).choose m : F)*(m.factorial : F)+((m+2 : ℕ) : F)*b,
        mul_ne_zero hnz ha, fun x => ?_⟩
      rw [iterate_succ_apply, e, fwdDiff_iter_finsetSum]
      simp only [fwdDiff_iter_const_smul,sum_range_succ,z,zero_add]
      simp only [Pi.add_apply,
        Pi.smul_apply, fwdDiff_iter_eq_factorial, Pi.natCast_apply, h,
        Nat.choose_succ_self_right]
      simp only [nsmul_eq_mul]
      ring

theorem moment_curve_pruned_forest (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (_hp : p.Prime) (_hf : Fintype.card F = p) (_hp7 : 7 ≤ p)
    (d : ℕ) (_hd : d+2=p) (b : ℕ)
    (_hlo : p*((p^(d-2)+p-2)/(p-1)) ≤ b) (_hhi : b ≤ p^(d-1)) :
    let c := fun (s : F) (i : Fin d) => s^(i.val+1)
    ∃ (B R A : Finset (Fin d → F)) (u v : Fin d → F) (π : (Fin d → F) → F),
      let D := insert u (insert v B)
      R.card = p^(d-1)+(p-1)*b ∧ B.card*(p-1)+p=R.card ∧
      (∀ w ∈ D, ∀ s, w-c s ∈ R) ∧
      (∀ w ∈ B, ∀ s t, π (w-c s)=π (w-c t)) ∧
      (∀ P : (Fin d → F) → Prop, (∀ w ∈ B, ∀ s t, P (w-c s) → P (w-c t)) →
        ∀ x ∈ R, ∀ y ∈ R, π x=π y → P x → P y) ∧
      (∀ s, π (u-c s)=s) ∧ (∀ s, π (v-c s)=s+1) ∧
      A ⊆ D ∧ p^(d-2) ≤ A.card ∧
      ∀ w ∈ A, ∃ j : F, ∀ t : F,
        (w-c j+c t ∈ D ↔ t=j) ∧ (w-c (j+1)+c t ∈ D ↔ t=j+1) := by
  obtain _ | n := d
  · omega
  have hn : 2 ≤ n := by omega
  have hp : n+1 < ringChar F := by rw [ringChar.eq F p]; omega
  let c (s : F) (i : Fin (n+1)) := s^(i.val+1)
  let δ : F → Fin n → F := fun s i => c (s+1) i.succ - c s i.succ
  have hδ (i : Fin n) : ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[i.val] (fun t => δ t i) x = a*x+b := by
    obtain ⟨a,b,h,k⟩ := WGPrune.affine (F:=F) (n+1) hp i.succ.val i.succ.isLt
    refine ⟨a,b,h,fun x => ?_⟩
    specialize k x
    rw [Fin.val_succ,Function.iterate_succ_apply] at k
    exact k
  obtain ⟨H,u,v,π,hc,base,level,conn,hu,hv⟩ :=
    finite_difference_crossing_forest n (by omega) δ hδ
  let i : Fin n := ⟨0,by omega⟩
  let Z := Finset.univ.filter (fun z : Fin n → F => z i = 0)
  have Hz : Z ⊆ H := fun z hz => base hn z (Finset.mem_filter.mp hz).2
  let P := p^(n-1)
  have hnP : p^n=p*P := by
    unfold P
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hV : Fintype.card (Fin n → F)=p*P := by simp [_hf,hnP]
  have cz : Z.card=P := by
    let e : (Fin n → F) ≃ (↥Z × F) :=
      { toFun := fun z => (⟨fun j => z j-z i, by simp [Z]⟩,z i)
        invFun := fun y j => y.1.val j + y.2
        left_inv := by
          intro z
          funext j
          exact sub_add_cancel _ _
        right_inv := by
          rintro ⟨⟨z,hz⟩,s⟩
          have h : z i = 0 := (Finset.mem_filter.mp hz).2
          apply Prod.ext
          · apply Subtype.ext
            funext j
            simp [h]
          · simp [h] }
    have k := Fintype.card_congr e
    rw [hV,Fintype.card_prod,Fintype.card_coe,_hf,mul_comm Z.card] at k
    exact (Nat.eq_of_mul_eq_mul_left (by omega) k).symm
  obtain ⟨α,β,nz,h0⟩ := hδ i
  change ∀ t, δ t i = α*t+β at h0
  let l : (Fin n → F) → F := fun z => (-z i-β)/α
  have hl (z : Fin n → F) (t : F) : z+δ t ∈ Z ↔ t=l z := by
    simp only [Z,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,h0,l,
      eq_div_iff nz]
    constructor <;> intro h <;> linear_combination h
  let a (z : Fin n → F) : Fin (n+1) → F :=
    Fin.cons (α := fun _ => F) 0 (-z)
  let g (z : Fin n → F) : Fin (n+1) → F :=
    Fin.cons (α := fun _ => F) (-1) (-z)
  let idx (x : Fin (n+1) → F) : Fin n → F := fun j => -(x j.succ+c (-x 0) j.succ)
  have ia : Function.Injective a := by
    intro x y h
    funext j
    simpa [a] using congrFun h j.succ
  have ig : Function.Injective g := by
    intro x y h
    funext j
    simpa [g] using congrFun h j.succ
  have ag (x y) : a x ≠ g y := by
    intro h
    simpa [a,g] using congrFun h 0
  have ic : Function.Injective c := by
    intro x y h
    simpa [c] using congrFun h 0
  have ix (z : Fin n → F) (t : F) : idx (a z-c t)=z := by
    funext j
    simp [idx,a,c]
  have lift (w : Fin n → F) (s : F) : g w-c s=a (w-δ s)-c (s+1) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [a,g,c]; ring
    | succ j => simp [g,a,δ]; ring
  rw [_hf,hnP] at hc
  have hb : p*((P+p-2)/(p-1)) ≤ b := by
    simpa only [P,show n+1-2=n-1 by omega] using _hlo
  have hb' : b ≤ p*P := by simpa only [Nat.add_sub_cancel,hnP] using _hhi
  have out := WGPrune.expand p P b _hp7 _hf hV δ H u v π hc level conn hu hv Z Hz cz
    l hl hb hb' c a g idx ia ig ag ic ix lift
  simpa only [Nat.add_sub_cancel,hnP,show n+1-2=n-1 by omega] using out
