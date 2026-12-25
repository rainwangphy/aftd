import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourStockGuestFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_adjacent_runner_field

Topic: fair_division   Node: 1a55be160b1e

Provenance: helper lemma. OP-4191, IN-2741, session 10. Helper for cake_four_one_pair_query_bound using CakeSlide.table and the steps of cake_four_one_discount_query_bound. Experiments 77822 and 77829. See state/campaigns/bounded_envy_free_two_intervals/session10.md.

Divide the unit interval of any linearly ordered field among two copies of length and two agents B,C whose interval values are increments of order automorphisms. Suppose both B,C rank one length quarter H first, allowing ties. At least one ranks the next quarter J highest among the other three. Then a complete envy-free allocation exists with at most two intervals per recipient.
-/

namespace CakeBorder
open CakeDuet CakeSlide Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
lemma meet (B C : K ≃o K) (a b z w : K) (ab : a ≤ b)
    (bot : B a ≤ z ∨ C a ≤ w) (top : z ≤ B b ∨ w ≤ C b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ((z ≤ B x ∧ C x ≤ w) ∨ (w ≤ C x ∧ B x ≤ z)) := by
  let y := B.symm z
  have eq : B y = z := B.apply_symm_apply _
  by_cases l : y < a
  · exact ⟨a,le_rfl,ab,.inl ⟨eq.ge.trans (B.monotone l.le),bot.resolve_left
      (not_le.mpr (eq.ge.trans_lt (B.strictMono l)))⟩⟩
  by_cases r : b < y
  · exact ⟨b,ab,le_rfl,.inr ⟨top.resolve_left
      (not_le.mpr ((B.strictMono r).trans_eq eq)),(B.monotone r.le).trans_eq eq⟩⟩
  exact ⟨y,le_of_not_gt l,le_of_not_gt r,(le_total (C y) w).imp
    (fun h => ⟨eq.ge,h⟩) (fun h => ⟨h,eq.le⟩)⟩

def layout (a h k l m n : K) :=
  k ≤ l ∧ m ≤ n ∧
  ((a=0 ∧ h=k ∧ l=m ∧ n=1) ∨ (k=0 ∧ l=a ∧ h=m ∧ n=1) ∨
   (k=0 ∧ l=m ∧ n=a ∧ h=1) ∨ (a=0 ∧ h=m ∧ n=k ∧ l=1) ∨
   (m=0 ∧ n=a ∧ h=k ∧ l=1) ∨ (m=0 ∧ n=k ∧ l=a ∧ h=1))

lemma outside {a h k l m n : K} (g : layout a h k l m n)
    (o : A → A) {s : Multiset (A × K × K)} (z : Tiles a h s) :
    Tiles 0 1 (s + {(o 2,k,l)} + {(o 3,m,n)}) := by
  obtain ⟨kl,mn,p⟩ := g
  have i : Tiles k l {(o 2,k,l)} := tileOne (k,l) (o 2) kl
  have j : Tiles m n {(o 3,m,n)} := tileOne (m,n) (o 3) mn
  rcases p with t|t|t|t|t|t <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := t
  · exact (z.join i).join j
  · convert (i.join z).join j using 1 <;> abel
  · convert (i.join j).join z using 1 <;> abel
  · convert (z.join j).join i using 1 <;> abel
  · convert (j.join z).join i using 1 <;> abel
  convert (j.join i).join z using 1 <;> abel

def high (v : A → K) (i : A) := ∀ j, v j ≤ v i

lemma choose {a b c : A → K} (h : a 0 ≤ a 2 ∧ a 1 ≤ a 2 ∧ a 3 = a 2)
    (m : (high b 0 ∧ high c 1) ∨ (high c 0 ∧ high b 1)) : win a b c := by
  obtain ⟨g,u,z⟩ := h
  have v : high a 2 := by
    intro i
    fin_cases i
    · exact g
    · exact u
    · exact le_rfl
    exact z.le
  have w : high a 3 := fun i => (v i).trans_eq z.symm
  rcases m with m|m
  · exact ⟨Equiv.refl _,m.1,m.2,v,w⟩
  exact ⟨Equiv.swap 0 1,by simpa [Equiv.swap_apply_def] using (show ∀ i, b i ≤ b 1 from m.2),
    by simpa [Equiv.swap_apply_def] using (show ∀ i, c i ≤ c 0 from m.1),
    by simpa [Equiv.swap_apply_def] using (show ∀ i, a i ≤ a 2 from v),
    by simpa [Equiv.swap_apply_def] using (show ∀ i, a i ≤ a 3 from w)⟩

abbrev Cut (K : Type) := K × K
abbrev Fee (K : Type) := (K → K) → K
abbrev Solved (B C : K ≃o K) := CakeBack.Solved (![⇑B,⇑C,id,id] : A → K → K)

lemma boxes (i j k l : Cut K) (σ : A → A) :
    CakeDuet.box ![i,j,k,l] σ =
    {(σ 0,i)} + {(σ 1,j)} + {(σ 2,k)} + {(σ 3,l)} := by
  unfold CakeDuet.box
  rw [Fin.sum_univ_four]
  rfl

def best (F : K → K) (u v w : Cut K) := max (price F u) (max (price F v) (price F w))

def card (P R : Fee K) (k l u v w : Cut K) (F : K → K) : A → K :=
  ![P F + price F u,R F,price F k + price F v,price F l + price F w]

def made (B C : K ≃o K) (P R : Fee K) (k l u v w : Cut K) :=
  win (card P R k l u v w id) (card P R k l u v w B) (card P R k l u v w C) → Solved B C

def menu (B C : K ≃o K) (P R : Fee K) (k l u v w : Cut K) :=
  made B C P R k l u v w ∧ made B C P R k l v w u ∧ made B C P R k l w u v

variable {B C : K ≃o K} {P R : Fee K} {k l u v w : Cut K}

lemma build (p q : Row K)
    (cost : ∀ F : K → K, total F p q = card P R k l u v w F)
    (lay : ∀ o : A → A, Tiles 0 1 (CakeDuet.box p o + CakeDuet.box q o)) :
    made B C P R k l u v w := by
  intro h
  apply table B C p q _ lay
  unfold Deal
  rw [cost,cost,cost]
  exact h

def reach (B : K ≃o K) (P R : Fee K) (k l u v w : Cut K) :=
  price B k ≤ P B ∧ price B l ≤ P B ∧ R B ≤ P B + best B u v w
def waitFor (B : K ≃o K) (P R : Fee K) (k l u v w : Cut K) :=
  price B k ≤ P B ∧ price B l ≤ P B ∧ P B + best B u v w ≤ R B
def fit (P R : Fee K) (k l u v w : Cut K) (s t : K) :=
  P id ≤ s ∧ R id ≤ s+t ∧ price id k=s ∧ price id l=s ∧
    price id u=t ∧ price id v=t ∧ price id w=t

lemma rank (F : K → K) (i : price F k ≤ P F) (j : price F l ≤ P F)
    (z : R F ≤ P F + price F u) (b : price F v ≤ price F u) (c : price F w ≤ price F u) :
    high (card P R k l u v w F) 0 := by
  intro r
  fin_cases r
  · exact le_rfl
  · exact z
  · exact add_le_add i b
  exact add_le_add j c

lemma second (F : K → K) (i : price F k ≤ P F) (j : price F l ≤ P F)
    (a : P F + price F u ≤ R F) (b : P F + price F v ≤ R F) (c : P F + price F w ≤ R F) :
    high (card P R k l u v w F) 1 := by
  intro r
  fin_cases r
  · exact a
  · exact le_rfl
  · exact (add_le_add i le_rfl).trans b
  exact (add_le_add j le_rfl).trans c

lemma bounds {s t : K} (h : fit P R k l u v w s t) :
    let g := card P R k l u v w id
    g 0 ≤ g 2 ∧ g 1 ≤ g 2 ∧ g 3 = g 2 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  simp [card,c,d,e,f,g,a,b]

lemma play {s t : K} (raw : menu B C P R k l u v w)
    (len : fit P R k l u v w s t)
    (side : (reach B P R k l u v w ∧ waitFor C P R k l u v w) ∨
            (reach C P R k l u v w ∧ waitFor B P R k l u v w)) :
    Solved B C := by
  have go (X Y : K ≃o K) (p : reach X P R k l u v w) (q : waitFor Y P R k l u v w)
      (step : ∀ i j m : Cut K, made B C P R k l i j m → fit P R k l i j m s t →
        high (card P R k l i j m X) 0 → high (card P R k l i j m Y) 1 → Solved B C) :
      Solved B C := by
    obtain ⟨i,j,a⟩ := p
    obtain ⟨i',j',b⟩ := q
    unfold best at a
    have b₁ := (add_le_add (le_refl (P Y)) (le_max_left (price Y u) (max (price Y v) (price Y w)))).trans b
    have b₂ := (add_le_add (le_refl (P Y)) ((le_max_left (price Y v) (price Y w)).trans
      (le_max_right (price Y u) _))).trans b
    have b₃ := (add_le_add (le_refl (P Y)) ((le_max_right (price Y v) (price Y w)).trans
      (le_max_right (price Y u) _))).trans b
    have h₁ : fit P R k l v w u s t := by
      obtain ⟨e,f,g,h,r,x,y⟩ := len
      exact ⟨e,f,g,h,x,y,r⟩
    have h₂ : fit P R k l w u v s t := by
      obtain ⟨e,f,g,h,r,x,y⟩ := len
      exact ⟨e,f,g,h,y,r,x⟩
    rcases le_total (price X v) (price X w) with vw|wv
    · rcases le_total (price X u) (price X w) with uw|wu
      · apply step _ _ _ raw.2.2 h₂ _ (second Y i' j' b₃ b₁ b₂)
        exact rank X i j (a.trans (add_le_add le_rfl (max_le uw (max_le vw le_rfl)))) uw vw
      apply step _ _ _ raw.1 len _ (second Y i' j' b₁ b₂ b₃)
      exact rank X i j (a.trans (add_le_add le_rfl (max_le le_rfl (max_le (vw.trans wu) wu)))) (vw.trans wu) wu
    rcases le_total (price X u) (price X v) with uv|vu
    · apply step _ _ _ raw.2.1 h₁ _ (second Y i' j' b₂ b₃ b₁)
      exact rank X i j (a.trans (add_le_add le_rfl (max_le uv (max_le le_rfl wv)))) wv uv
    apply step _ _ _ raw.1 len _ (second Y i' j' b₁ b₂ b₃)
    exact rank X i j (a.trans (add_le_add le_rfl (max_le le_rfl (max_le vu (wv.trans vu))))) vu (wv.trans vu)
  rcases side with h|h
  · exact go B C h.1 h.2 fun _ _ _ f l i j => f (choose (bounds l) (.inl ⟨i,j⟩))
  exact go C B h.1 h.2 fun _ _ _ f l i j => f (choose (bounds l) (.inr ⟨i,j⟩))

variable {a b c d e f g h s t : K} {r : Cut K}

def leading (F : K → K) (e f : K) (k l : Cut K) :=
  price F k ≤ F f-F e ∧ price F l ≤ F f-F e

def pairMark (F : K → K) (a b e f g h : K) (u v w : Cut K) :=
  F a + (F f-F e + (F b-F a) + best F u v w - (F h-F g)) / 2

def plus (b e f x : K) : Fee K := fun F => F f-F e+(F b-F x)
def minus (a g h x : K) : Fee K := fun F => F h-F g+(F x-F a)

lemma pairPlay (B C : K ≃o K) (ab : a ≤ b) (len : b-a=2*t)
    (ee : f-e+2*t ≤ s) (gv : h-g=s-t) (lk : price id k=s) (ll : price id l=s)
    (lu : price id u=t) (lv : price id v=t) (lw : price id w=t)
    (raw : ∀ x, a ≤ x → x ≤ b → menu B C (plus b e f x) (minus a g h x) k l u v w)
    (ht : ∀ F : K ≃o K, F=B ∨ F=C → leading F e f k l ∧ F h-F g ≤ F f-F e ∧
      F f-F e + best F u v w ≤ F h-F g+(F b-F a)) : Solved B C := by
  have inside : B a ≤ pairMark B a b e f g h u v w ∧ pairMark B a b e f g h u v w ≤ B b := by
    obtain ⟨_,p,q⟩ := ht B (.inl rfl)
    have d : 0 ≤ best B u v w := by
      have z : u.1 ≤ u.2 := by
        simp only [price,id_eq] at lu
        linarith
      exact le_trans (sub_nonneg.mpr (B.monotone z)) (le_max_left _ _)
    unfold pairMark
    constructor <;> linarith [B.monotone ab]
  obtain ⟨x,ax,xb,o⟩ := meet B C a b (pairMark B a b e f g h u v w)
    (pairMark C a b e f g h u v w) ab (.inl inside.1) (.inl inside.2)
  apply play (raw _ ax xb) (s:=s) (t:=t)
  · refine ⟨?_,?_,lk,ll,lu,lv,lw⟩ <;> simp only [plus,minus,id_eq] <;> linarith
  have use (F : K ≃o K) (p : F=B ∨ F=C) :
      (F x ≤ pairMark F a b e f g h u v w → reach F (plus b e f x) (minus a g h x) k l u v w) ∧
      (pairMark F a b e f g h u v w ≤ F x → waitFor F (plus b e f x) (minus a g h x) k l u v w) := by
    obtain ⟨i,j⟩ := (ht F p).1
    have δ := F.monotone xb
    constructor <;> intro q <;> unfold pairMark at q <;>
      refine ⟨?_,?_,?_⟩ <;> simp only [plus,minus] <;> linarith
  rcases o with m|m
  · exact .inr ⟨(use C (.inr rfl)).1 m.2,(use B (.inl rfl)).2 m.1⟩
  exact .inl ⟨(use B (.inl rfl)).1 m.2,(use C (.inr rfl)).2 m.1⟩

def borderMark (F : K → K) (e h : K) (r u v w : Cut K) :=
  (F h+F e+price F r-best F u v w)/2

def base (e x : K) : Fee K := fun F => F x-F e
def other (h x : K) (r : Cut K) : Fee K := fun F => F h-F x + price F r

lemma borderPlay (B C : K ≃o K) (fg : f ≤ g)
    (ee : g-e ≤ s) (fv : h-f=s) (lk : price id k=s) (ll : price id l=s)
    (lr : price id r=t) (lu : price id u=t) (lv : price id v=t) (lw : price id w=t)
    (raw : ∀ x, f ≤ x → x ≤ g → menu B C (base e x) (other h x r) k l u v w)
    (bb : leading B e f k l) (cc : leading C e f k l)
    (bot : B f ≤ borderMark B e h r u v w ∨ C f ≤ borderMark C e h r u v w)
    (top : borderMark B e h r u v w ≤ B g ∨ borderMark C e h r u v w ≤ C g) :
    Solved B C := by
  obtain ⟨x,fx,xg,o⟩ := meet B C _ _ _ _ fg bot top
  apply play (raw _ fx xg) (s:=s) (t:=t)
  · refine ⟨?_,?_,lk,ll,lu,lv,lw⟩ <;> simp only [base,other,id_eq] <;> linarith
  have take (F : K ≃o K) (p : leading F e f k l) :
      (borderMark F e h r u v w ≤ F x → reach F (base e x) (other h x r) k l u v w) ∧
      (F x ≤ borderMark F e h r u v w → waitFor F (base e x) (other h x r) k l u v w) := by
    obtain ⟨i,j⟩ := p
    have δ := F.monotone fx
    constructor <;> intro q <;> unfold borderMark at q <;>
      refine ⟨?_,?_,?_⟩ <;> simp only [base,other] <;> linarith
  rcases o with m|m
  · exact .inl ⟨(take B bb).1 m.1,(take C cc).2 m.2⟩
  exact .inr ⟨(take C cc).1 m.1,(take B bb).2 m.2⟩

def lineUp (a b : K) (r u v w : Cut K) := cover a b ![u,r,v,w]

lemma asMenu (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ex : e ≤ f) (fh : f ≤ h) (raw : lineUp a e r u v w) :
    menu B C (base e f) (other h f r) k l u v w := by
  have aux (i j m : Cut K) (hh : lineUp a e r i j m) :
      made B C (base e f) (other h f r) k l i j m := by
    apply build ![(e,f),(f,h),k,l] ![i,r,j,m]
    · intro F
      funext z
      fin_cases z <;> rfl
    intro σ
    have t := outside o σ (((hh σ).join (tileOne (e,f) (σ 0) ex)).join (tileOne (f,h) (σ 1) fh))
    simp only [boxes,Prod.mk.eta] at t ⊢
    convert t using 1 <;> abel
  refine ⟨aux _ _ _ raw,aux _ _ _ ?_,aux _ _ _ ?_⟩
  · exact switch raw 2 1 3 0 (by decide)
  exact switch raw 3 1 0 2 (by decide)

lemma far (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f) (fg : f ≤ g) (gh : g ≤ h)
    (x : K) (ax : a ≤ x) (xc : x ≤ c) :
    menu B C (plus c e f x) (minus a g h x) k l (c,d) (d,e) (f,g) := by
  refine ⟨?_,?_,?_⟩
  · apply build ![(e,f),(g,h),k,l] ![(x,d),(a,x),(d,e),(f,g)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,x) (σ 1) (by change a ≤ x; first | assumption | linarith)
    have t1 := t0.join (tileOne (x,d) (σ 0) (by change x ≤ d; first | assumption | linarith))
    have t2 := t1.join (tileOne (d,e) (σ 2) (by change d ≤ e; first | assumption | linarith))
    have t3 := t2.join (tileOne (e,f) (σ 0) (by change e ≤ f; first | assumption | linarith))
    have t4 := t3.join (tileOne (f,g) (σ 3) (by change f ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel
  · apply build ![(d,f),(g,h),k,l] ![(x,c),(a,x),(f,g),(c,d)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,x) (σ 1) (by change a ≤ x; first | assumption | linarith)
    have t1 := t0.join (tileOne (x,c) (σ 0) (by change x ≤ c; first | assumption | linarith))
    have t2 := t1.join (tileOne (c,d) (σ 3) (by change c ≤ d; first | assumption | linarith))
    have t3 := t2.join (tileOne (d,f) (σ 0) (by change d ≤ f; first | assumption | linarith))
    have t4 := t3.join (tileOne (f,g) (σ 2) (by change f ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel
  · apply build ![(e,g),(g,h),k,l] ![(x,c),(a,x),(c,d),(d,e)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,x) (σ 1) (by change a ≤ x; first | assumption | linarith)
    have t1 := t0.join (tileOne (x,c) (σ 0) (by change x ≤ c; first | assumption | linarith))
    have t2 := t1.join (tileOne (c,d) (σ 2) (by change c ≤ d; first | assumption | linarith))
    have t3 := t2.join (tileOne (d,e) (σ 3) (by change d ≤ e; first | assumption | linarith))
    have t4 := t3.join (tileOne (e,g) (σ 0) (by change e ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel

lemma near (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f) (fg : f ≤ g) (gh : g ≤ h)
    (x : K) (cx : c ≤ x) (xe : x ≤ e) :
    menu B C (plus e e f x) (minus c g h x) k l (a,b) (b,c) (f,g) := by
  refine ⟨?_,?_,?_⟩
  · apply build ![(x,f),(g,h),k,l] ![(a,b),(c,x),(b,c),(f,g)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,b) (σ 0) (by change a ≤ b; first | assumption | linarith)
    have t1 := t0.join (tileOne (b,c) (σ 2) (by change b ≤ c; first | assumption | linarith))
    have t2 := t1.join (tileOne (c,x) (σ 1) (by change c ≤ x; first | assumption | linarith))
    have t3 := t2.join (tileOne (x,f) (σ 0) (by change x ≤ f; first | assumption | linarith))
    have t4 := t3.join (tileOne (f,g) (σ 3) (by change f ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel
  · apply build ![(x,f),(g,h),k,l] ![(b,c),(c,x),(f,g),(a,b)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,b) (σ 3) (by change a ≤ b; first | assumption | linarith)
    have t1 := t0.join (tileOne (b,c) (σ 0) (by change b ≤ c; first | assumption | linarith))
    have t2 := t1.join (tileOne (c,x) (σ 1) (by change c ≤ x; first | assumption | linarith))
    have t3 := t2.join (tileOne (x,f) (σ 0) (by change x ≤ f; first | assumption | linarith))
    have t4 := t3.join (tileOne (f,g) (σ 2) (by change f ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel
  · apply build ![(x,f),(g,h),k,l] ![(f,g),(c,x),(a,b),(b,c)]
    · intro F
      funext r
      fin_cases r <;> simp [card,plus,minus,total,price] <;> ring
    intro σ
    have t0 := tileOne (a,b) (σ 2) (by change a ≤ b; first | assumption | linarith)
    have t1 := t0.join (tileOne (b,c) (σ 3) (by change b ≤ c; first | assumption | linarith))
    have t2 := t1.join (tileOne (c,x) (σ 1) (by change c ≤ x; first | assumption | linarith))
    have t3 := t2.join (tileOne (x,f) (σ 0) (by change x ≤ f; first | assumption | linarith))
    have t4 := t3.join (tileOne (f,g) (σ 0) (by change f ≤ g; first | assumption | linarith))
    have t5 := t4.join (tileOne (g,h) (σ 1) (by change g ≤ h; first | assumption | linarith))
    have r := outside o σ t5
    simp only [boxes,Prod.mk.eta] at r ⊢
    convert r using 1 <;> abel
def topMain (F : K → K) (f h : K) (k l : Cut K) :=
  max (F h-F f) (max (price F k) (price F l))

lemma priority (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ef : e ≤ f) (fh : f ≤ h) (raw : lineUp a e r u v w)
    (ee : f-e ≤ s) (fv : h-f=s) (lk : price id k=s) (ll : price id l=s)
    (lr : price id r=t) (lu : price id u=t) (lv : price id v=t) (lw : price id w=t)
    (bb : B f-B e=topMain B f h k l) (cc : topMain C f h k l ≤ C f-C e)
    (maxB : best B u v w ≤ price B r)
    (hit : topMain C f h k l + price C r ≤ C f-C e + best C u v w) :
    Solved B C := by
  have order (X : K → K) (z : topMain X f h k l ≤ X f-X e) :
      (X h-X f ≤ X f-X e ∧ price X k ≤ X f-X e ∧ price X l ≤ X f-X e) := by
    simpa only [topMain,max_le_iff] using z
  obtain ⟨bj,bk,bl⟩ := order B bb.ge
  obtain ⟨cj,ck,cl⟩ := order C cc
  let j : Cut K := (f,h)
  let take (p : Cut K) : Fee K := fun F => price F p + price F r
  have raw' (p q y : Cut K) (rec : ∀ i d m : Cut K, lineUp a e r i d m → ∀ σ : A → A,
      Tiles 0 1 (CakeDuet.box ![(e,f),p,q,y] σ + CakeDuet.box ![i,r,d,m] σ)) :
      menu B C (base e f) (take p) q y u v w := by
    have one (i d m : Cut K) (gg : lineUp a e r i d m) :
        made B C (base e f) (take p) q y i d m := by
      apply build ![(e,f),p,q,y] ![i,r,d,m]
      · intro F
        funext z
        fin_cases z <;> rfl
      intro σ
      exact rec i d m gg σ
    exact ⟨one u v w raw,one v w u (switch raw 2 1 3 0 (by decide)),
      one w u v (switch raw 3 1 0 2 (by decide))⟩
  have go (p q y : Cut K) (hp : price id p=s) (hq : price id q=s) (hy : price id y=s)
      (winB : price B p=topMain B f h k l)
      (bq : price B q ≤ B f-B e) (by' : price B y ≤ B f-B e)
      (cp : price C p ≤ topMain C f h k l)
      (cq : price C q ≤ C f-C e) (cy : price C y ≤ C f-C e)
      (m : menu B C (base e f) (take p) q y u v w) : Solved B C := by
    apply play m (s:=s) (t:=t)
    · exact ⟨ee,by simp only [take,hp,lr,le_refl],hq,hy,lu,lv,lw⟩
    right
    refine ⟨⟨cq,cy,?_⟩,⟨bq,by',?_⟩⟩ <;> simp only [base,take] <;> linarith
  have common (i d m : Cut K) (gg : lineUp a e r i d m) (σ : A → A) (z : A) :=
    ((gg σ).join (tileOne (e,f) (σ 0) ef)).join (tileOne (f,h) (σ z) fh)
  have je : price id j=s := fv
  rcases max_choice (B h-B f) (max (price B k) (price B l)) with a₀|a₀
  · exact go j k l je lk ll a₀.symm bk bl (le_max_left _ _) ck cl
      (asMenu B C o ef fh raw)
  have a₁ : topMain B f h k l = max (price B k) (price B l) := a₀
  rcases max_choice (price B k) (price B l) with z|z
  · apply go k j l lk je ll (a₁.trans z).symm bj bl
      ((le_max_left _ _).trans (le_max_right _ _)) cj cl
    apply raw'
    intro i d m gg σ
    have t' := outside o ![σ 0,σ 2,σ 1,σ 3] (common i d m gg σ 2)
    simp only [boxes,Prod.mk.eta,j,
      show (![σ 0,σ 2,σ 1,σ 3] : A → A) 2 = σ 1 from rfl,
      show (![σ 0,σ 2,σ 1,σ 3] : A → A) 3 = σ 3 from rfl] at t' ⊢

    convert t' using 1 <;> abel
  apply go l k j ll lk je (a₁.trans z).symm bk bj
    ((le_max_right _ _).trans (le_max_right _ _)) ck cj
  apply raw'
  intro i d m gg σ
  have t' := outside o ![σ 0,σ 3,σ 2,σ 1] (common i d m gg σ 3)
  simp only [boxes,Prod.mk.eta,j,
      show (![σ 0,σ 3,σ 2,σ 1] : A → A) 2 = σ 2 from rfl,
      show (![σ 0,σ 3,σ 2,σ 1] : A → A) 3 = σ 1 from rfl] at t' ⊢

  convert t' using 1 <;> abel

def inPair (F : K → K) (e f g h x y : K) (u v : Cut K) :=
  F f-F e + best F u v (f,g) ≤ F h-F g + (F y-F x)

lemma gain (F : K ≃o K) (fg : f ≤ g)
    (above : F g < borderMark F e h r u v w)
    (nonneg : 0 ≤ price F u)
    (gt : price F r ≤ F b - F a) :
    inPair F e f g h a b u v := by
  have q := F.monotone fg
  unfold borderMark best at above
  unfold inPair best
  have j := le_max_left (price F u) (max (price F v) (price F w))
  have i := (le_max_left (price F v) (price F w)).trans (le_max_right (price F u) _)
  rcases max_choice (price F u) (max (price F v) (price F (f,g))) with z|z
  · rw [z]; linarith
  rw [z]
  rcases max_choice (price F v) (price F (f,g)) with z|z <;>
    rw [z] <;> simp only [price] at * <;> linarith

lemma engine (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ef : e ≤ f) (fg : f ≤ g) (gh : g ≤ h)
    (ee : g-e ≤ s) (fv : h-f=s) (lk : price id k=s) (ll : price id l=s)
    (bb : B f-B e=topMain B f h k l) (cc : topMain C f h k l ≤ C f-C e)
    (runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l)
    {x y : K} (xy : x ≤ y) (len : y-x=2*t) (small : f-e+2*t ≤ s) (gv : h-g=s-t)
    (raw : lineUp a e r u v w) (lr : price id r=t) (lu : price id u=t)
    (lv : price id v=t) (lw : price id w=t) (lg : g-f=t)
    (maxB : best B u v w ≤ price B r)
    (part : ∀ F : K ≃o K, price F r ≤ F y - F x)
    (pairRaw : ∀ z, x ≤ z → z ≤ y → menu B C (plus y e f z) (minus x g h z) k l u v (f,g)) :
    Solved B C := by
  by_cases hit : topMain C f h k l + price C r ≤ C f-C e + best C u v w
  · exact priority B C o ef (fg.trans gh) raw (by linarith) fv lk ll lr lu lv lw bb cc maxB hit
  have bot : B f ≤ borderMark B e h r u v w ∨ C f ≤ borderMark C e h r u v w := by
    rcases runner with j|j
    · left; unfold borderMark; linarith
    right; unfold borderMark; linarith
  have above (F : K ≃o K) (p : F=B ∨ F=C) :
      leading F e f k l ∧ F h-F g ≤ F f-F e := by
    have t₀ : topMain F f h k l ≤ F f-F e := by
      rcases p with rfl|rfl
      · exact bb.ge
      exact cc
    simp only [topMain,max_le_iff] at t₀
    exact ⟨t₀.2,by linarith [t₀.1,F.monotone fg]⟩
  by_cases good : borderMark B e h r u v w ≤ B g ∨ borderMark C e h r u v w ≤ C g
  · exact borderPlay B C fg ee fv lk ll lr lu lv lw
      (fun _ fx xg => asMenu B C o (ef.trans fx) (xg.trans gh) raw)
      (above B (.inl rfl)).1 (above C (.inr rfl)).1 bot good
  push Not at good
  apply pairPlay (w:=(f,g)) B C xy len small gv lk ll lu lv lg pairRaw
  intro F p
  obtain ⟨i,j⟩ := above F p
  refine ⟨i,j,?_⟩
  have low : F g < borderMark F e h r u v w := by
    rcases p with rfl|rfl
    · exact good.1
    exact good.2
  have uu : u.1 ≤ u.2 := by
    simp only [price,id_eq] at lu
    linarith
  exact gain F fg low (sub_nonneg.mpr (F.monotone uu)) (part F)

lemma prepared (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f) (fg : f ≤ g) (gh : g ≤ h)
    (s₁ : b-a=t) (s₂ : c-b=t) (s₃ : d-c=t) (s₄ : e-d=t) (ut : g-f=t)
    (hf : f-a=s) (fv : h-f=s) (lk : price id k=s) (ll : price id l=s)
    (bb : B f-B e=topMain B f h k l) (cc : topMain C f h k l ≤ C f-C e)
    (runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l) : Solved B C := by
  have raw : cover a e ![(a,b),(b,c),(c,d),(d,e)] := by
    intro σ
    have z := (((tileOne (a,b) (σ 0) ab).join (tileOne (b,c) (σ 1) bc)).join
      (tileOne (c,d) (σ 2) cd)).join (tileOne (d,e) (σ 3) de)
    simpa [CakeDuet.box,Fin.sum_univ_four,add_assoc] using z
  have ee : g-e ≤ s := by linarith
  have small : f-e+2*t ≤ s := by linarith
  have gv : h-g=s-t := by linarith
  have choice :
      (best B (c,d) (d,e) (b,c) ≤ price B (a,b)) ∨
      (best B (c,d) (d,e) (a,b) ≤ price B (b,c)) ∨
      (best B (a,b) (b,c) (d,e) ≤ price B (c,d)) ∨
      (best B (a,b) (b,c) (c,d) ≤ price B (d,e)) := by
    simp only [best,max_le_iff]
    grind
  rcases choice with z|z|z|z
  · have m : lineUp a e (a,b) (c,d) (d,e) (b,c) := switch raw 2 0 3 1 (by decide)
    exact engine B C o ef fg gh ee fv lk ll bb cc runner (ab.trans bc) (by linarith)
      small gv m s₁ s₃ s₄ s₂ ut z (fun F => by simp only [price]; linarith [F.monotone bc]) (far B C o ab bc cd de ef fg gh)
  · have m : lineUp a e (b,c) (c,d) (d,e) (a,b) := switch raw 2 1 3 0 (by decide)
    exact engine B C o ef fg gh ee fv lk ll bb cc runner (ab.trans bc) (by linarith)
      small gv m s₂ s₃ s₄ s₁ ut z (fun F => by simp only [price]; linarith [F.monotone ab])
      (far B C o ab bc cd de ef fg gh)
  · have m : lineUp a e (c,d) (a,b) (b,c) (d,e) := switch raw 0 2 1 3 (by decide)
    exact engine B C o ef fg gh ee fv lk ll bb cc runner (cd.trans de) (by linarith)
      small gv m s₃ s₁ s₂ s₄ ut z (fun F => by simp only [price]; linarith [F.monotone de])
      (near B C o ab bc cd de ef fg gh)
  have m : lineUp a e (d,e) (a,b) (b,c) (c,d) := switch raw 0 3 1 2 (by decide)
  exact engine B C o ef fg gh ee fv lk ll bb cc runner (cd.trans de) (by linarith)
    small gv m s₄ s₁ s₂ s₃ ut z (fun F => by simp only [price]; linarith [F.monotone cd])
    (near B C o ab bc cd de ef fg gh)
lemma reverseRivals (p : Solved C B) : Solved B C := by
  obtain ⟨m,x,o,z,u,mon,cnt,nv⟩ := p
  let π := Equiv.swap (0:A) 1
  have eq (i j : A) : π i = j ↔ i = π j := by
    rw [← π.apply_eq_iff_eq (x:=i) (y:=π j)]
    simp [π]
  refine ⟨m,x,π ∘ o,z,u,mon,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,eq] using cnt (π i)
  intro i j
  have row : (![⇑B,⇑C,id,id] : A → K → K) i = (![⇑C,⇑B,id,id] : A → K → K) (π i) := by
    fin_cases i <;> simp [π,Equiv.swap_apply_def]
  simp only [Function.comp_apply,eq,row]
  exact nv (π i) (π j)

lemma prepare (B C : K ≃o K) (o : layout a h k.1 k.2 l.1 l.2)
    (af : a ≤ f) (fh : f ≤ h)
    (hf : f-a=s) (fv : h-f=s) (lk : price id k=s) (ll : price id l=s)
    (bb : topMain B f h k l ≤ B f-B a) (cc : topMain C f h k l ≤ C f-C a)
    (runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l) :
    Solved B C := by
  have take (F : K ≃o K) (ht : topMain F f h k l ≤ F f-F a) :
      ∃ x, a ≤ x ∧ x ≤ f ∧ F f-F x=topMain F f h k l := by
    let y := F.symm (F f-topMain F f h k l)
    have z : F y = F f-topMain F f h k l := F.apply_symm_apply _
    have pos : F h-F f ≤ topMain F f h k l := le_max_left _ _
    refine ⟨y,(F.le_iff_le).mp ?_,(F.le_iff_le).mp ?_,?_⟩ <;> linarith [F.monotone fh]
  obtain ⟨x,ax,xf,xt⟩ := take B bb
  obtain ⟨y,ay,yf,yt⟩ := take C cc
  have solve (U V : K ≃o K) (q : U h-U f = topMain U f h k l ∨ V h-V f = topMain V f h k l)
      (z : K) (az : a ≤ z) (zf : z ≤ f) (i : U f-U z=topMain U f h k l)
      (j : topMain V f h k l ≤ V f-V z) : Solved U V := by
    let t := (z-a)/4
    apply prepared U V (k:=k) (l:=l) (a:=a) (b:=a+t) (c:=a+2*t) (d:=a+3*t)
      (e:=z) (f:=f) (g:=f+t) (h:=h) (s:=s) (t:=t) o
      _ _ _ _ zf _ _ _ _ _ _ _ hf fv lk ll i j q
    all_goals unfold t; linarith
  rcases le_total x y with xy|yx
  · exact solve B C runner x ax xf xt (by linarith [C.monotone xy])
  exact reverseRivals (solve C B runner.symm y ay yf yt (by linarith [B.monotone yx]))
end
end CakeBorder

theorem cake_four_adjacent_runner_field
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C : K ≃o K) (a f h k l m n : K)
    (outside : k ≤ l ∧ m ≤ n ∧
      ((a=0 ∧ h=k ∧ l=m ∧ n=1) ∨ (k=0 ∧ l=a ∧ h=m ∧ n=1) ∨
       (k=0 ∧ l=m ∧ n=a ∧ h=1) ∨ (a=0 ∧ h=m ∧ n=k ∧ l=1) ∨
       (m=0 ∧ n=a ∧ h=k ∧ l=1) ∨ (m=0 ∧ n=k ∧ l=a ∧ h=1)))
    (af : a ≤ f) (fh : f ≤ h)
    (width : h-f=f-a ∧ l-k=f-a ∧ n-m=f-a)
    (prices :
      let runner := fun (F : K → K) => max (F h - F f) (max (F l-F k) (F n-F m))
      runner B ≤ B f-B a ∧ runner C ≤ C f-C a ∧
      (B h-B f=runner B ∨ C h-C f=runner C)) :
    let F : Fin 4 → K → K := ![⇑B,⇑C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then F i (x (r.val+1)) - F i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then F i (x (r.val+1)) - F i (x r.val) else 0 := by
  obtain ⟨u,v,w⟩ := prices
  exact CakeBorder.prepare B C (k:=(k,l)) (l:=(m,n)) outside af fh rfl width.1 width.2.1 width.2.2 u v w
