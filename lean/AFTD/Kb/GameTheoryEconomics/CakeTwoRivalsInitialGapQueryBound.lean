import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.M

/-!
# cake_two_rivals_initial_gap_query_bound

Topic: fair_division   Node: b5759420b8d9

Provenance: original. Related work: OP-4191, session 7, IN-2682. Uses the two-stock orbit and resolves the complementary ranking case by a priority rule for the bonuses. Experiments 76547, 76552, 76560, 76626. Compare https://www.cs.toronto.edu/~nisarg/publication.html, https://www.cs.cmu.edu/~cpsomas/envy_free.pdf and https://arxiv.org/abs/2208.08670.

For positive natural numbers n and m (implicit, with hypotheses 0 < n and 0 < m), fix a recipient a in Fin (n+2). There exists a deterministic cake protocol p on n+2 recipients such that its query count on every path is at most n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2), and for every cake profile μ of n+2 atomless probability measures on the unit interval, the conjunction of the following two conditions implies a complete envy-free division with at most two intervals per recipient on every legal run of p.
The first condition is that for every j in Fin n, the measure μ of recipient j.succ.succ equals μ of recipient a.
The second condition is that for every real sequence t indexed by natural numbers satisfying the conjunction of t(0)=0, t(n+2)=1 and t(k) ≤ t(k+1) for all k<n+2, the following implication holds. Define V(i,j), for i and j in Fin (n+2), as the real value assigned by μ i to the closed interval from t(j.val) to t(j.val + 1). The addition in the upper endpoint is in the natural numbers after taking j.val, never modular. In particular the final slot ends at t(n+2). If V(a,i)=V(a,j) for every pair of slot indices i,j, then for each i equal to 0 or 1 and all H,K,j in Fin (n+2), if 2*V(i,j) < V(i,H)+V(i,K), then 2*V(i,j) + 3*(1/m) ≤ V(i,H)+V(i,K), with division in the reals. The slot indices may coincide.
-/

namespace CakeInitial
open TwoIntervals CakeRivals Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
open scoped Classical
variable {N n m d : ℕ} {a b c : Fin N} {P : TwoIntervals.Profile N → Prop}
  {μ : TwoIntervals.Profile N} {p : Row N}

lemma topExcept (v : Fin N → ℝ) (x z : Fin N) (zx : z ≠ x) :
    ∃ y, y≠x ∧ ∀ j, j≠x → v j ≤ v y := by
  obtain ⟨y,hy,g⟩ := (univ.erase x).exists_max_image v ⟨z,by simp [zx]⟩
  exact ⟨y,(mem_erase.mp hy).1,fun j hj => g j (by simp [hj])⟩

lemma order (v w : Fin N → ℝ) (bc : b≠c) :
    ∃ r : Equiv.Perm (Fin N), (∀ j, v j ≤ v (r b)) ∧ (∀ j, j ≠ b → w (r j) ≤ w (r c)) := by
  obtain ⟨x,_,hx⟩ := univ.exists_max_image v ⟨b,mem_univ _⟩
  have z : ∃ z, z≠x := by
    by_cases h : b=x
    · exact ⟨c,by rw [←h]; exact bc.symm⟩
    exact ⟨b,h⟩
  obtain ⟨z,hz⟩ := z
  obtain ⟨y,yx,hy⟩ := topExcept w x z hz
  obtain ⟨r,rb,rc⟩ := pairPerm bc yx.symm
  refine ⟨r,by rw [rb]; exact fun j => hx _ (mem_univ _),?_⟩
  intro j jb
  rw [rc]
  exact hy _ (by rw [←rb]; exact r.injective.ne jb)

structure Safe (μ : TwoIntervals.Profile N) (a b c : Fin N) (p : Row N) (x T : ℝ) : Prop where
  copies : ∀ i, ordinary b c i → μ i = μ a
  equal : ∀ i j, val μ a (p i) = val μ a (p j)
  bTie : val μ b ((p c).1,x) = val μ b (p b)
  bTop : ∀ j, j≠c → val μ b (p j) ≤ val μ b (p b)
  cPref : T ≤ val μ c ((p c).1,x)
  cTop : ∀ j, j≠c → val μ c (p j) ≤ T
  slack : val μ c (p c) + val μ c (p b) ≤ 2*T

lemma take (base : Legal (0,1) p) (a : Fin N) (bc : b≠c) {x T : ℝ}
    (l : (p c).1 ≤ x) (r : x ≤ (p c).2)
    (safe : ∀ μ, is_cake_profile μ → P μ → Safe μ a b c p x T) :
    Win P (0+N+N+N) := by
  apply grid (Nat.zero_lt_of_lt a.isLt) a (tail p c x) r (base.2 c).2.2
  intro t e
  apply rowAsk b (cell t)
  intro v
  apply rowAsk c (cell t)
  intro w
  obtain ⟨π,B,C⟩ := order v w bc
  let q := (cell t : Row N) ∘ π
  have leg : Legal (tail p c x) q := e.legal.perm π
  apply closeTwo (shorten p c x) q (CakeRivals.pack base l r leg) (Equiv.refl _)
  rintro μ h ⟨⟨⟨g,eq⟩,V⟩,W⟩ i j
  have G := safe μ h g
  have cut : shorten p c x c = ((p c).1,x) := Function.update_self _ _ _
  have other (j) (jc : j≠c) : shorten p c x j = p j := Function.update_of_ne jc _ _
  change val μ i (shorten p c x j) + val μ i (q j) ≤
    val μ i (shorten p c x i) + val μ i (q i)
  by_cases ib : i=b
  · subst i
    rw [other b bc]
    apply add_le_add
    · by_cases jc : j=c
      · rw [jc,cut,G.bTie]
      rw [other j jc]
      exact G.bTop _ jc
    change val μ b (cell t (π j)) ≤ val μ b (cell t (π b))
    rw [V,V]
    exact B _
  by_cases ic : i=c
  · subst i
    rw [cut]
    by_cases jb : j=b
    · rw [jb,other b bc]
      have cost := leg.le h c b
      change val μ c (q b) ≤ val μ c (x,(p c).2) at cost
      have total : val μ c ((p c).1,x)+val μ c (x,(p c).2)=val μ c (p c) := by
        simpa only [Prod.mk.eta] using splitval h c l r
      linarith only [G.cPref,G.slack,cost,total,nn μ c (q c)]
    by_cases jc : j=c
    · rw [jc,cut]
    rw [other j jc]
    apply add_le_add ((G.cTop _ jc).trans G.cPref)
    change val μ c (cell t (π j)) ≤ val μ c (cell t (π c))
    rw [W,W]
    exact C _ jb
  rw [other _ ic]
  have copy := G.copies i ⟨ib,ic⟩
  have f (z) : val μ i z = val μ a z := by simp only [TwoIntervals.val,copy]
  rw [f,f,f,f,show val μ a (q j) = val μ a (q i) from eq _ _]
  apply add_le_add _ le_rfl
  by_cases jc : j=c
  · rw [jc,cut,←G.equal c i]
    exact inside h _ le_rfl r
  rw [other _ jc,G.equal _ i]

lemma finishSide (a : Fin N) (bc : b≠c) (base : Legal (0,1) p)
    (H U : Fin N) (ne : U ≠ H) (x T : ℝ) (l : (p H).1 ≤ x) (r : x ≤ (p H).2)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i=μ a) ∧ (∀ i j, val μ a (p i)=val μ a (p j)) ∧
      val μ b ((p H).1,x) = val μ b (p U) ∧ (∀ j, j ≠ H → val μ b (p j) ≤ val μ b (p U)) ∧
      T ≤ val μ c ((p H).1,x) ∧ (∀ j, j ≠ H → val μ c (p j) ≤ T) ∧
      val μ c (p H) + val μ c (p U) ≤ 2*T) : Win P (0+N+N+N) := by
  obtain ⟨π,B,C⟩ := pairPerm bc ne
  apply take (T:=T) (base.perm π) a bc
    (show ((p ∘ π) c).1 ≤ x by simpa [C] using l) (show x ≤ ((p ∘ π) c).2 by simpa [C] using r)
  intro μ h g
  obtain ⟨copy,eq,e,top,d,w,bound⟩ := data μ h g
  have other (j) (hj : j≠c) : π j ≠ H := by rw [←C]; exact π.injective.ne hj
  constructor
  · exact copy
  · exact fun _ _ => eq _ _
  · simpa only [Function.comp_apply,C,B] using e
  · intro j hj
    simpa only [Function.comp_apply,B] using top (π j) (other j hj)
  · simpa only [Function.comp_apply,C] using d
  · exact fun j hj => w _ (other j hj)
  simpa only [Function.comp_apply,C,B] using bound

lemma cutBoth (a : Fin N) (bc : b≠c) (base : Legal (0,1) p)
    (H U V : Fin N) (u : U ≠ H) (v : V ≠ H) (S T : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i=μ a) ∧ (∀ i j, val μ a (p i)=val μ a (p j)) ∧
      val μ b (p U) = S ∧ val μ c (p V) = T ∧
      S ≤ val μ b (p H) ∧ T ≤ val μ c (p H) ∧
      (∀ j, j ≠ H → val μ b (p j) ≤ S) ∧ (∀ j, j ≠ H → val μ c (p j) ≤ T) ∧
      val μ c (p H)+val μ c (p U) ≤ 2*T ∧ val μ b (p H)+val μ b (p V) ≤ 2*S) :
    Win P (0+N+N+N+2) := by
  have l := (base.2 H).2.1
  have r : (p H).2 ≤ 1 := (base.2 H).2.2
  apply mark b l r S
  · intro μ h g
    obtain ⟨_,_,e,_,t,_⟩ := data _ h g
    rw [Prod.mk.eta]
    exact ⟨(nn μ _ _).trans_eq e,t⟩
  intro x lx xr
  apply mark c l r T
  · intro μ h g
    obtain ⟨_,_,_,e,_,t,_⟩ := data _ h g.1
    rw [Prod.mk.eta]
    exact ⟨(nn μ _ _).trans_eq e,t⟩
  intro y ly yr
  rcases le_total y x with yx|xy
  · apply finishSide a bc base H U u x T lx xr
    rintro μ h ⟨⟨g,e⟩,f⟩
    obtain ⟨copies,E,B,C,_,_,top,w,sl,_⟩ := data _ h g
    refine ⟨copies,E,e.trans B.symm,fun j hj => (top j hj).trans_eq B.symm,?_,w,sl⟩
    rw [←f]
    exact inside h _ le_rfl yx
  apply finishSide a bc.symm base H V v y S ly yr
  rintro μ h ⟨⟨g,e⟩,f⟩
  obtain ⟨copies,E,B,C,_,_,top,w,_,sl⟩ := data _ h g
  refine ⟨fun i hi => copies i ⟨hi.2,hi.1⟩,E,f.trans C.symm,fun j hj => (w j hj).trans_eq C.symm,
    ?_,top,sl⟩
  rw [←e]
  exact inside h _ le_rfl xy

open CakeOrbit
section
variable {A₀ : A n} {Q : M n → Prop} {p₀ : Row (n+2)}
def Separated (m : ℕ) (w : A n → ℝ) :=
  ∀ H K j, 2*w j < w H + w K → 2*w j + 3*(1/(m:ℝ)) ≤ w H + w K

def Table (μ : M n) (a : A n) (p : Row (n+2)) (B C : A n → ℝ) :=
  Base μ a p ∧ (∀ j, val μ 0 (p j)=B j) ∧ ∀ j, val μ 1 (p j)=C j

lemma stock (hn : 0 < n) (hm : 0 < m) (base : Legal (0,1) p₀)
    (B C : A n → ℝ) (sepB : Separated m B) (sepC : Separated m C)
    (table : ∀ μ, is_cake_profile μ → Q μ → Table μ A₀ p₀ B C)
    (H K : A n) (ne : K ≠ H) (ord : B K ≤ B H)
    (good : ∀ j, j≠H → j≠K → 2*B j < B H+B K ∧ 2*C j < C H+C K) :
    Win Q (limit n m) := by
  obtain ⟨π,h,k⟩ := pairPerm (show (0:A n) ≠ 1 from Fin.zero_ne_one) ne.symm
  apply solve hn hm A₀ (base.perm π) ((B H-B K)/2)
  intro μ r g
  obtain ⟨u,v,w⟩ := table _ r g
  refine ⟨⟨u.same,fun _ _ => u.equal _ _⟩,?_,by linarith,?_⟩
  · intro i hi j hj
    have G := good (π j) (by rw [←h]; exact π.injective.ne hj.1)
      (by rw [←k]; exact π.injective.ne hj.2)
    rcases hi with rfl|rfl
    · simp only [Function.comp_apply,v,h,k]
      exact sepB _ _ _ G.1
    simp only [Function.comp_apply,w,h,k]
    exact sepC _ _ _ G.2
  simp only [Function.comp_apply,v,h,k]
  ring

lemma matrix (hn : 0 < n) (hm : 0 < m) (base : Legal (0,1) p₀)
    (B C : A n → ℝ) (sepB : Separated m B) (sepC : Separated m C)
    (table : ∀ μ, is_cake_profile μ → Q μ → Table μ A₀ p₀ B C) :
    Win Q (limit n m) := by
  have bc : (0:A n) ≠ 1 := Fin.zero_ne_one
  by_cases direct : ∃ x y, x≠y ∧ (∀ j, B j ≤ B x) ∧ (∀ j, C j ≤ C y)
  · obtain ⟨x,y,ne,hx,hy⟩ := direct
    obtain ⟨π,l,r⟩ := pairPerm bc ne
    have legal := base.perm π
    apply closeOne _ (legal.1.tiles (fun j => (legal.2 j).2.1))
    intro μ h g i j
    obtain ⟨E,V,W⟩ := table μ h g
    by_cases ib : i=0
    · subst i
      simp only [Function.comp_apply,l,V]
      exact hx _
    by_cases ic : i=1
    · subst i
      simp only [Function.comp_apply,r,W]
      exact hy _
    obtain ⟨k,rfl⟩ := orig (show ordinary 0 1 i from ⟨ib,ic⟩)
    unfold TwoIntervals.val
    rw [E.same k]
    exact (E.equal _ _).le
  obtain ⟨H,_,h⟩ := univ.exists_max_image B ⟨0,mem_univ _⟩
  obtain ⟨J,_,j⟩ := univ.exists_max_image C ⟨0,mem_univ _⟩
  have same : H=J := by
    by_contra ne
    exact direct ⟨H,J,ne,fun _ => h _ (mem_univ _),fun _ => j _ (mem_univ _)⟩
  subst J
  have topB (i) (ne : i≠H) : B i < B H := by
    by_contra! le
    exact direct ⟨i,H,ne,fun k => (h k (mem_univ _)).trans le,fun _ => j _ (mem_univ _)⟩
  have topC (i) (ne : i≠H) : C i < C H := by
    by_contra! le
    exact direct ⟨H,i,ne.symm,fun _ => h _ (mem_univ _),fun k => (j k (mem_univ _)).trans le⟩
  obtain ⟨z,hz⟩ : ∃ z, z≠H := by
    by_cases e : (0:A n)=H
    · exact ⟨1,by rw [←e]; exact bc.symm⟩
    exact ⟨0,e⟩
  obtain ⟨U,u,bu⟩ := topExcept B H z hz
  obtain ⟨V,v,cv⟩ := topExcept C H z hz
  by_cases first : 2*C V < C H + C U
  · apply stock hn hm base B C sepB sepC table H U u (topB _ u).le
    intro k kh _
    constructor <;> linarith only [first,topB U u,bu k kh,cv k kh]
  by_cases second : 2*B U < B H + B V
  · apply stock hn hm base B C sepB sepC table H V v (topB _ v).le
    intro k kh _
    constructor <;> linarith only [second,topC V v,bu k kh,cv k kh]
  have bd : 0+(n+2)+(n+2)+(n+2)+2 ≤ limit n m := by
    unfold limit length
    have R := Nat.mul_le_mul_right (2*n) (show 1 ≤ 4*m by omega)
    omega
  apply longer bd
  apply cutBoth A₀ bc base H U V u v (B U) (C V)
  intro μ h g
  obtain ⟨E,R,W⟩ := table μ h g
  have copies (i) (hi : ordinary 0 1 i) : μ i=μ A₀ := by
    obtain ⟨k,rfl⟩ := orig hi
    exact E.same k
  refine ⟨copies,E.equal,R _,W _,?_⟩
  simp only [R,W]
  exact ⟨(topB _ u).le,(topC _ v).le,bu,cv,le_of_not_gt first,le_of_not_gt second⟩

def KnownGap (μ : M n) (a : A n) (m : ℕ) :=
  (∀ j : Fin n, μ j.succ.succ = μ a) ∧
  ∀ t : ℕ → ℝ, Line (0,1) (n+2) t → (∀ i j : A n, val μ a (cell t i) = val μ a (cell t j)) →
    ∀ i, i=0 ∨ i=1 → Separated m (fun j : A n => val μ i (cell t j))

lemma build (hn : 0 < n) (hm : 0 < m) (a : A n) :
    Win (fun μ => KnownGap μ a m) (limit n m + (n+2) + (n+2) + (n+2)) := by
  apply grid (by omega) a (0,1) zero_le_one le_rfl
  intro t e
  apply rowAsk 0 (cell t)
  intro B
  apply rowAsk 1 (cell t)
  intro C
  by_cases ok : Separated m B ∧ Separated m C
  · apply matrix (A₀:=a) hn hm e.legal B C ok.1 ok.2
    rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
    exact ⟨⟨p.1,eq⟩,V,W⟩
  apply empty _ a
  rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
  apply ok
  rw [←funext V,←funext W]
  exact ⟨p.2 t e eq 0 (.inl rfl),p.2 t e eq 1 (.inr rfl)⟩
end
end
end CakeInitial

theorem cake_two_rivals_initial_gap_query_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin (n+2)) :
    ∃ p : RwCakeProtocol (n+2),
      rw_cake_queries_le (n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2)) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t (n+2)=1 ∧ (∀ k<n+2, t k ≤ t (k+1)) →
            let V (i j : Fin (n+2)) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∀ i, i=0 ∨ i=1 → ∀ H K j, 2 * V i j < V i H + V i K →
                2 * V i j + 3*(1/(m:ℝ)) ≤ V i H + V i K) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeInitial.build hn hm a
