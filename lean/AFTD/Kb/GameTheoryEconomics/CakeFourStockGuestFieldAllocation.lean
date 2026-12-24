import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_stock_guest_field_allocation

Topic: fair_division   Node: 30694bd26fe1

Provenance: helper lemma. Helper for cake_four_one_pair_query_bound, OP-4191, IN-2731. The stock test from session 9 uses the CakeDuet tilings, a four-offer comparison suggested by cake_guest_core in 77619 and the pairing by larger minimum in cake_four_stock. The mains and stock still have to be found. See state/campaigns/bounded_envy_free_two_intervals/session9.md.

Consider four valuations on a linearly ordered field, in order an order automorphism B, any monotone function C and two copies of length. A function values an interval by the increment across it. Divide the unit interval into four consecutive slots from s(0)=0 to s(4)=1 and retain each slot's prefix ending at L. Only slot h can have a remainder, of length 4t for t nonnegative. Relabel the retained intervals by a permutation e, writing M_i for the retained interval in slot e(i). Three mains M_1,M_2,M_3 have equal length w, M_0 has length at most w−t, and B values M_1 and M_0 equally. Let Y_j be B's values of the four consecutive equal-length parts of the remainder. Put λ=max(min(Y_0,Y_1),min(Y_2,Y_3)). Suppose that for i=2,3 and every j the B value of M_i plus Y_j is at most B's value of M_0 plus λ. Then some finite partition of the unit interval by nondecreasing marks, with the intervals labeled by the four agents, is envy-free and each label occurs at most twice.
-/

namespace CakeSlide
open CakeDuet
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev Row (K : Type) := A → K × K

def cover (l r : K) (p : Row K) := ∀ o : A → A, Tiles l r (CakeDuet.box p o)
def price (F : K → K) (p : K × K) := F p.2 - F p.1
def total (F : K → K) (p q : Row K) (j : A) := price F (p j) + price F (q j)
def win (a b c : A → K) := ∃ e : A ≃ A, (∀ j, b j ≤ b (e 0)) ∧
    (∀ j, c j ≤ c (e 1)) ∧ (∀ j, a j ≤ a (e 2)) ∧ (∀ j, a j ≤ a (e 3))
def Deal (B C : K → K) (p q : Row K) :=
    win (total id p q) (total B p q) (total C p q)

omit [IsStrictOrderedRing K] in
lemma rearrange {p : Row K} {l r : K} (ok : cover l r p)
    (e : A → A) (bij : Function.Bijective e) : cover l r (fun i => p (e i)) := by
  intro o
  let g := Equiv.ofBijective e bij
  have u := ok (o ∘ g.symm)
  change Tiles l r (CakeDuet.box (fun i => p (g i)) o)
  unfold CakeDuet.box at *
  rw [← Equiv.sum_comp g (fun i => ({((o ∘ g.symm) i,p i)} : Multiset (A × K × K)))] at u
  simpa using u

omit [IsStrictOrderedRing K] in
lemma switch {p : Row K} {l r : K} (ok : cover l r p)
    (i j k m : A) (bij : Function.Bijective (![i,j,k,m] : A → A)) :
    cover l r ![p i,p j,p k,p m] := by
  have w : (fun z => p ((![i,j,k,m] : A → A) z)) = ![p i,p j,p k,p m] := by
    funext z; fin_cases z <;> rfl
  rw [← w]
  exact rearrange ok _ bij

lemma table (b c : K → K) (p q : Row K) (h : Deal b c p q)
    (lay : ∀ o : A → A, Tiles 0 1 (CakeDuet.box p o + CakeDuet.box q o)) :
    CakeBack.Solved (![b,c,id,id] : A → K → K) := by
  obtain ⟨e,hb,hc,ha,hd⟩ := h
  have u := lay e.symm
  rw [pack _ e,pack _ e] at u
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := u
  refine ⟨k,t,o,h0,h1,ht,?_,?_⟩
  · intro i
    have w := hf ℕ (fun p => if p.1=i then 1 else 0)
    simp only [CakeDuet.box,Fin.sum_univ_four] at w
    fin_cases i <;> simp at w <;> simpa using w.le
  have eq (F : K → K) (j : A) : (∑ l : Fin k, if o l = j then
      F (t (l.val+1)) - F (t l.val) else 0) = total F p q (e j) := by
    have w := hf K (fun z => if z.1 = j then F z.2.2 - F z.2.1 else 0)
    refine w.trans ?_
    fin_cases j <;> simp [CakeDuet.box,Fin.sum_univ_four,total,price,add_comm]
  intro i j
  rw [eq,eq]
  fin_cases i
  · exact hb _
  · exact hc _
  · exact ha _
  exact hd _

omit [IsStrictOrderedRing K] in
lemma reject {a₀ a b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : K}
    (no : ¬win ![a₀,a,a,a] ![b₀,b₁,b₂,b₃] ![c₀,c₁,c₂,c₃])
    (sa : a₀ ≤ a) (b1 : b₁ ≤ b₀) (b2 : b₂ ≤ b₀) (b3 : b₃ ≤ b₀) :
    c₁ < c₀ ∧ c₂ < c₀ ∧ c₃ < c₀ := by
  by_contra h
  have alt : (c₀ ≤ c₁ ∧ c₂ ≤ c₁ ∧ c₃ ≤ c₁) ∨ (c₀ ≤ c₂ ∧ c₁ ≤ c₂ ∧ c₃ ≤ c₂) ∨
      (c₀ ≤ c₃ ∧ c₁ ≤ c₃ ∧ c₂ ≤ c₃) := by grind
  apply no
  rcases alt with ⟨a1,a2,a3⟩|⟨a1,a2,a3⟩|⟨a1,a2,a3⟩
  · refine ⟨Equiv.refl _,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;> simp <;> assumption
  · refine ⟨Equiv.swap 1 2,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;>
      simp [Equiv.swap_apply_def] <;> assumption
  refine ⟨Equiv.swap 1 3,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;>
    simp [Equiv.swap_apply_def] <;> assumption

omit [IsStrictOrderedRing K] in
lemma splitLost {a₀ a₁ a b b₂ b₃ c₀ c₁ c₂ c₃ : K}
    (no : ¬win ![a₀,a₁,a,a] ![b,b,b₂,b₃] ![c₀,c₁,c₂,c₃])
    (sa : a₀ ≤ a) (sb : a₁ ≤ a) (b2 : b₂ ≤ b) (b3 : b₃ ≤ b) :
    c₀ < c₂ ∨ c₀ < c₃ := by
  by_contra! h
  apply no
  rcases le_total c₀ c₁ with r|r
  · have e2 := h.1.trans r
    have e3 := h.2.trans r
    refine ⟨Equiv.refl _,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;> simp <;> assumption
  refine ⟨Equiv.swap 0 1,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;>
    simp [Equiv.swap_apply_def] <;> first | assumption | exact h.1 | exact h.2

omit [IsStrictOrderedRing K] in
lemma last {a₀ a b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : K}
    (sa : a₀ ≤ a) (b0 : b₀ ≤ b₁) (b2 : b₂ ≤ b₁) (b3 : b₃ ≤ b₁)
    (u : c₁ ≤ c₀) (v : c₂ ≤ c₀) (w : c₃ ≤ c₀) :
    win ![a₀,a,a,a] ![b₀,b₁,b₂,b₃] ![c₀,c₁,c₂,c₃] := by
  refine ⟨Equiv.swap 0 1,?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;>
    simp [Equiv.swap_apply_def] <;> assumption

omit [IsStrictOrderedRing K] in
lemma vector (F : K → K) (p : Row K) (a b c d : K × K) :
    total F p ![a,b,c,d] =
    ![price F (p 0)+price F a,price F (p 1)+price F b,
      price F (p 2)+price F c,price F (p 3)+price F d] := by
  funext i; fin_cases i <;> rfl

lemma coverOffers (B C : K → K) (p : Row K) {l r t s : K}
    {U V W D X Y : K × K}
    (raw : cover l r ![U,V,W,D]) (cut : cover l r ![X,Y,W,D])
    (pos : 0 ≤ t) (qa : price id (p 0) + t ≤ s) (la : price id (p 1) = s)
    (sa : price id (p 2) = s) (pa : price id (p 3) = s)
    (tu : price id U = t) (tv : price id V = t)
    (tw : price id W = t) (td : price id D = t)
    (ax : price id X ≤ 2*t) (ay : price id Y ≤ t)
    (lb : price B (p 1) = price B (p 0))
    (uv : price B V ≤ price B U) (vw : price B W ≤ price B V)
    (sub : price B (p 2) + price B U ≤ price B (p 0) + price B V)
    (db : price B (p 3) + price B D ≤ price B (p 0) + price B V)
    (yb : price B Y = price B X) (xb : price B V ≤ price B X)
    (xc : price C V ≤ price C X) :
    ∃ q, cover l r q ∧ Deal B C p q := by
  by_contra! no
  have short := show price id (p 0) + t ≤ s + t by linarith
  have a := no _ raw
  simp only [Deal,vector,la,sa,pa,tu,tv,tw,td,lb] at a
  obtain ⟨f1,f2,f3⟩ := reject a short (by linarith) (by linarith) (by linarith)
  have b := no _ cut
  simp only [Deal,vector,la,sa,pa,tw,td,lb,yb] at b
  have block := splitLost b (by linarith) (by linarith) (by linarith) (by linarith)
  have g := no _ (switch raw 1 2 0 3 (by
    unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel))
  change ¬ Deal B C p ![V,W,U,D] at g
  simp only [Deal,vector,la,sa,pa,tw,td,tv,tu,lb] at g
  obtain ⟨_,g2,g3⟩ := reject g short (by linarith) sub db
  have h := no _ (switch raw 2 1 0 3 (by
    unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel))
  change ¬ Deal B C p ![W,V,U,D] at h
  simp only [Deal,vector,la,sa,pa,tw,td,tv,tu,lb] at h
  have high : price C U < price C W := by
    rcases block with z|z <;> linarith
  exact h (last short (by linarith) sub db (by linarith) (by linarith) (by linarith))


lemma double (B : K ≃o K) (C : K → K) (cm : Monotone C)
    (p : Row K) {l r t s a b c : K} {W D : K × K}
    (stock : ∀ m, a ≤ m → m ≤ c → cover l r ![(a,m),(m,c),W,D])
    (pos : 0 ≤ t) (qa : price id (p 0) + t ≤ s) (la : price id (p 1) = s)
    (sa : price id (p 2) = s) (pa : price id (p 3) = s)
    (lb : price B (p 1) = price B (p 0))
    (ab : b-a=t) (bc : c-b=t) (tw : price id W = t) (td : price id D = t)
    (low : price B W ≤ min (price B (a,b)) (price B (b,c)))
    (enough : ∀ i : A, (i=2 ∨ i=3) → ∀ x, (x=(a,b) ∨ x=(b,c) ∨ x=D) →
      price B (p i) + price B x ≤ price B (p 0) + min (price B (a,b)) (price B (b,c))) :
    ∃ q, cover l r q ∧ Deal B C p q := by
  let m := B.symm ((B a + B c)/2)
  have hm : 2*B m=B a+B c := by unfold m; rw [B.apply_symm_apply]; ring
  have ale : a ≤ b := by linarith
  have ble : b ≤ c := by linarith
  have le := B.monotone (ale.trans ble)
  have am : a ≤ m := B.le_iff_le.mp (by linarith)
  have mc : m ≤ c := B.le_iff_le.mp (by linarith)
  have part := stock m am mc
  have base := stock b ale ble
  have av : price B (a,m) = price B (m,c) := by simp [price]; linarith
  have sd := enough 3 (.inr rfl) D (.inr (.inr rfl))
  rcases le_total (price B (b,c)) (price B (a,b)) with bu|bu
  · have sub := enough 2 (.inl rfl) (a,b) (.inl rfl)
    rw [min_eq_right bu] at low sub sd
    have mb : m ≤ b := B.le_iff_le.mp (by simp [price] at bu; linarith)
    have cut := switch part 1 0 2 3 (CakeFlex.perm1 _ _ _ _ (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩))
    refine coverOffers B C p base (show cover l r ![(m,c),(a,m),W,D] from cut)
      pos qa la sa pa ab bc tw td ?_ ?_ lb bu low sub sd av ?_ ?_
    · simp [price]; linarith
    · simp [price]; linarith
    · exact sub_le_sub le_rfl (B.monotone mb)
    exact sub_le_sub le_rfl (cm mb)
  have sub := enough 2 (.inl rfl) (b,c) (.inr (.inl rfl))
  rw [min_eq_left bu] at low sub sd
  have bm : b ≤ m := B.le_iff_le.mp (by simp [price] at bu; linarith)
  have raw := switch base 1 0 2 3 (CakeFlex.perm1 _ _ _ _ (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩))
  refine coverOffers B C p (show cover l r ![(b,c),(a,b),W,D] from raw) part
    pos qa la sa pa bc ab tw td ?_ ?_ lb bu low sub sd av.symm ?_ ?_
  · simp [price]; linarith
  · simp [price]; linarith
  · exact sub_le_sub (B.monotone bm) le_rfl
  exact sub_le_sub (cm bm) le_rfl


lemma four (B : K ≃o K) (C : K → K) (cm : Monotone C)
    (p : Row K) {l r t s : K}
    (pos : 0 ≤ t) (width : r-l=4*t)
    (qa : price id (p 0) + t ≤ s) (la : price id (p 1) = s)
    (sa : price id (p 2) = s) (pa : price id (p 3) = s)
    (lb : price B (p 1) = price B (p 0))
    (cheap :
      let V := ![(l,l+t),(l+t,l+2*t),(l+2*t,l+3*t),(l+3*t,r)]
      let Y := fun i => price B (V i)
      ∀ i : A, (i=2 ∨ i=3) → ∀ j : A,
        price B (p i)+Y j ≤ price B (p 0)+max (min (Y 0) (Y 1)) (min (Y 2) (Y 3))) :
    ∃ q, cover l r q ∧ Deal B C p q := by
  let V : Row K := ![(l,l+t),(l+t,l+2*t),(l+2*t,l+3*t),(l+3*t,r)]
  let Y := fun i => price B (V i)
  have w : ∀ i, price id (V i) = t := by
    intro i; fin_cases i <;> simp [price,V] <;> linarith
  have cost : ∀ i : A, (i=2 ∨ i=3) → ∀ j : A,
      price B (p i)+Y j ≤ price B (p 0)+max (min (Y 0) (Y 1)) (min (Y 2) (Y 3)) := cheap
  have pick (i j : A) : ∃ u v, ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧ Y u=min (Y i) (Y j) := by
    rcases le_total (Y i) (Y j) with q|q
    · exact ⟨i,j,.inl ⟨rfl,rfl⟩,(min_eq_left q).symm⟩
    exact ⟨j,i,.inr ⟨rfl,rfl⟩,(min_eq_right q).symm⟩
  rcases le_total (min (Y 2) (Y 3)) (min (Y 0) (Y 1)) with big|big
  · obtain ⟨u,v,e,hu⟩ := pick 2 3
    simp only [max_eq_left big] at cost
    have stock (m : K) (lm : l ≤ m) (mm : m ≤ l+2*t) :
        cover l r ![(l,m),(m,l+2*t),V u,V v] := by
      have ok : cover l r ![(l,m),(m,l+2*t),(l+2*t,l+3*t),(l+3*t,r)] :=
        fun o => chain _ _ _ _ _ o lm mm (by linarith) (by linarith)
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ok
      exact switch ok 0 1 3 2 (CakeFlex.perm1 _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩))
    refine double B C cm p (b:=l+t) stock pos qa la sa pa lb (by ring) (by ring)
      (w u) (w v) (hu.trans_le big) ?_
    rintro i hi x (rfl|rfl|rfl)
    · exact cost i hi 0
    · exact cost i hi 1
    exact cost i hi v
  obtain ⟨u,v,e,hu⟩ := pick 0 1
  simp only [max_eq_right big] at cost
  have stock (m : K) (lm : l+2*t ≤ m) (mm : m ≤ r) :
      cover l r ![(l+2*t,m),(m,r),V u,V v] := by
    have ok : cover l r ![(l,l+t),(l+t,l+2*t),(l+2*t,m),(m,r)] :=
      fun o => chain _ _ _ _ _ o (by linarith) (by linarith) lm mm
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact switch ok 2 3 0 1 (CakeFlex.perm2 _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩))
    exact switch ok 2 3 1 0 (CakeFlex.perm2 _ _ _ _ (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩))
  refine double B C cm p (b:=l+3*t) stock pos qa la sa pa lb (by ring) (by linarith)
    (w u) (w v) (hu.trans_le big) ?_
  rintro i hi x (rfl|rfl|rfl)
  · exact cost i hi 2
  · exact cost i hi 3
  exact cost i hi v

end
end CakeSlide

theorem cake_four_stock_guest_field_allocation
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : K ≃o K) (C : K → K) (cm : Monotone C)
    (s : Fin 5 → K) (L : Fin 4 → K) (h : Fin 4) (e : Fin 4 ≃ Fin 4)
    (start : s 0 = 0) (finish : s 4 = 1) (hb : ∀ j, s j.castSucc ≤ L j)
    (he : ∀ j, j ≠ h → L j = s j.succ)
    (t w : K) (pos : 0 ≤ t) (width : s h.succ-L h = 4*t) :
    let M := fun i => (s (e i).castSucc,L (e i))
    let v := fun (F : K → K) (i : Fin 4) => F (M i).2 - F (M i).1
    let Y := fun j : Fin 4 => B (L h+((j.val+1:ℕ):K)*t) - B (L h+(j.val:K)*t)
    v id 0 + t ≤ w → v id 1 = w → v id 2 = w → v id 3 = w → v B 1 = v B 0 →
    (∀ i : Fin 4, (i=2 ∨ i=3) → ∀ j : Fin 4,
      v B i+Y j ≤ v B 0+max (min (Y 0) (Y 1)) (min (Y 2) (Y 3))) →
    let F : Fin 4 → K → K := ![⇑B,C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ l < k, x l ≤ x (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l=i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin k, if o l=j then F i (x (l.val+1)) - F i (x l.val) else 0) ≤
        ∑ l : Fin k, if o l=i then F i (x (l.val+1)) - F i (x l.val) else 0 := by
  intro M v Y qa la sa pa lb cheap
  let V : CakeSlide.Row K := ![(L h,L h+t),(L h+t,L h+2*t),
      (L h+2*t,L h+3*t),(L h+3*t,s h.succ)]
  have eq (j : Fin 4) : CakeSlide.price B (V j) = Y j := by
    have w4 : s h.succ = L h + 4*t := by linarith
    fin_cases j <;> norm_num [V,Y,CakeSlide.price,w4]
  have cost : ∀ i : Fin 4, (i=2 ∨ i=3) → ∀ j : Fin 4,
      CakeSlide.price B (M i) + CakeSlide.price B (V j) ≤
      CakeSlide.price B (M 0) + max (min (CakeSlide.price B (V 0)) (CakeSlide.price B (V 1)))
        (min (CakeSlide.price B (V 2)) (CakeSlide.price B (V 3))) := by
    simp only [eq]
    exact cheap
  obtain ⟨q,cover,ok⟩ := CakeSlide.four B C cm M pos width qa la sa pa lb cost
  apply CakeSlide.table B C M q ok
  intro o
  have u := CakeDuet.paste s L (o ∘ e.symm) h hb he (cover o)
  rw [start,finish] at u
  have pack : CakeDuet.box (fun j => (s j.castSucc,L j)) (o ∘ e.symm) =
      CakeDuet.box M o := by
    unfold CakeDuet.box
    rw [← Equiv.sum_comp e (fun i => ({((o ∘ e.symm) i,s i.castSucc,L i)} :
      Multiset (Fin 4 × K × K)))]
    simp [M]
  rw [pack] at u
  exact u
