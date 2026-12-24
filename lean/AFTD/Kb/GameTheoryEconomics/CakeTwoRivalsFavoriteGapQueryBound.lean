import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.M

/-!
# cake_two_rivals_favorite_gap_query_bound

Topic: fair_division   Node: fdd9668c2b16

Provenance: original. Related work: OP-4191, session 7, IN-2682. Extends cake_two_rivals_initial_gap_query_bound by switching both the order and the runner-up slot taken when the first order fails. Uses the neighboring bonus construction and the two-stock bound. Experiments 76756, 76760, 76763, 76764, 76765. See https://arxiv.org/abs/2208.08670 and https://www.cs.cmu.edu/~cpsomas/envy_free.pdf.

For positive natural numbers n and m (implicit, with hypotheses 0 < n and 0 < m), fix a recipient a in Fin (n+2). There exists a deterministic cake protocol p on n+2 recipients such that its query count on every path is at most n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2), and for every cake profile μ of n+2 atomless probability measures on the unit interval, the conjunction of the following two conditions implies a complete envy-free division with at most two intervals per recipient on every legal run of p.
The first condition is that for every j in Fin n, the measure μ of recipient j.succ.succ equals μ of recipient a.
The second condition is that for every real sequence t indexed by natural numbers satisfying the conjunction of t(0)=0, t(n+2)=1 and t(k) ≤ t(k+1) for all k<n+2, the following implication holds. Define V(i,j), for i and j in Fin (n+2), as the real value assigned by μ i to the closed interval from t(j.val) to t(j.val + 1). The addition in the upper endpoint is in the natural numbers after taking j.val, never modular. In particular the final slot ends at t(n+2). If V(a,i)=V(a,j) for every pair of slot indices i,j, then for every H in Fin (n+2) the following implication holds. Suppose for all j distinct from H, both V(0,j) < V(0,H) and V(1,j) < V(1,H). Then for all j distinct from H we have both V(0,j)+6*(1/m) ≤ V(0,H) and V(1,j)+6*(1/m) ≤ V(1,H), with division in the reals.
-/

namespace CakeSwitch
open TwoIntervals CakeRivals Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800
open scoped Classical
variable {n m d : ℕ} {a b c H U V : Fin n} {P : TwoIntervals.Profile n → Prop}
  {μ : TwoIntervals.Profile n} {p q : Row n} {x : ℝ}

def main (p : Row n) (H : Fin n) (x : ℝ) := ((p H).1,x)
def cost (μ : TwoIntervals.Profile n) (i : Fin n) (p : Row n) (H : Fin n) (x : ℝ) :=
  val μ i (main p H x)

structure Slot (μ : TwoIntervals.Profile n) (a b c : Fin n)
    (p : Row n) (H U V : Fin n) (x : ℝ) : Prop where
  copies : ∀ i, ordinary b c i → μ i=μ a
  equal : ∀ i j, val μ a (p i) = val μ a (p j)
  tie : cost μ b p H x = val μ b (p U)
  topB : ∀ j, j≠H → val μ b (p j) ≤ val μ b (p U)
  topC : ∀ j, j≠H → val μ c (p j) ≤ val μ c (p V)
  pref : val μ c (p V) ≤ cost μ c p H x
  discB : val μ b (p H) + 2*val μ b (p V) ≤ 3*val μ b (p U)
  discC : val μ c (p H) + 2*val μ c (p U) ≤ 3*val μ c (p V)

lemma deliver (base : Legal (0,1) p) (leg : Legal (tail p H x) q)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2) (a : Fin n)
    (bc : b≠c) (ne : U≠H) {y z : Fin n} (yz : y≠z)
    (ok : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧ (∀ i j, val μ a (p i) = val μ a (p j)) ∧
      (∀ i, ordinary y z i → ∀ j, j≠z → val μ a (q j) ≤ val μ a (q i)) ∧
      cost μ b p H x + val μ b (q z) ≤ val μ b (p U) + val μ b (q y) ∧
      val μ c (p U) + val μ c (q y) ≤ cost μ c p H x + val μ c (q z) ∧
      ∀ j, j≠H → ∀ k, ordinary y z k →
        val μ b (p j)+val μ b (q k) ≤ val μ b (p U)+val μ b (q y) ∧
        val μ c (p j)+val μ c (q k) ≤ cost μ c p H x+val μ c (q z)) : Win P d := by
  obtain ⟨π,B,C⟩ := pairPerm bc ne
  obtain ⟨σ,Y,Z⟩ := pairPerm bc yz
  have leg' : Legal (tail (p ∘ π) c x) (q ∘ σ) := by
    simpa only [tail,Function.comp_apply,C] using leg.perm σ
  apply closeTwo (shorten (p ∘ π) c x) (q ∘ σ)
    (CakeRivals.pack (base.perm π) (by simpa [C] using l) (by simpa [C] using r) leg') (Equiv.refl _)
  intro μ h g i j
  obtain ⟨F,E,A,X,W,O⟩ := ok μ h g
  have cut : shorten (p ∘ π) c x c = main p H x := by simp [shorten,main,C]
  have other (k) (kc : k≠c) : shorten (p ∘ π) c x k = p (π k) := Function.update_of_ne kc _ _
  have ord (k) (kb : k≠b) (kc : k≠c) : ordinary y z (σ k) :=
    ⟨by rw [←Y]; exact σ.injective.ne kb,by rw [←Z]; exact σ.injective.ne kc⟩
  have outside (k) (kc : k≠c) : π k≠H := by rw [←C]; exact π.injective.ne kc
  simp only [score,Equiv.refl_apply,Function.comp_apply]
  by_cases ib : i=b
  · subst i
    rw [other b bc,B,Y]
    by_cases jc : j=c
    · subst j
      rw [cut,Z]
      exact X
    by_cases jb : j=b
    · subst j
      rw [other b bc,B,Y]
    rw [other j jc]
    exact (O _ (outside _ jc) _ (ord _ jb jc)).1
  by_cases ic : i=c
  · subst i
    rw [cut,Z]
    by_cases jc : j=c
    · subst j
      rw [cut,Z]
    rw [other j jc]
    by_cases jb : j=b
    · subst j
      rw [B,Y]
      exact W
    exact (O _ (outside _ jc) _ (ord _ jb jc)).2
  have copy := F i ⟨ib,ic⟩
  have f (z) : val μ i z = val μ a z := by simp only [TwoIntervals.val,copy]
  rw [other _ ic,f,f,f,f]
  by_cases jc : j=c
  · subst j
    rw [cut,← E H (π i)]
    have add : val μ a (main p H x) + val μ a (tail p H x) = val μ a (p H) := by
      simpa [main,tail] using splitval h a l r
    linarith only [add,leg.le h a (σ c),nn μ a (q (σ i))]
  rw [other _ jc,E (π j) (π i)]
  exact add_le_add le_rfl (A _ (ord _ ib ic) _ (by rw [←Z]; exact σ.injective.ne jc))

def Pair (μ : TwoIntervals.Profile n) (a b c : Fin n) (q : Row n) :=
  (∀ i, ordinary b c i → ∀ j, j≠c → val μ a (q j) ≤ val μ a (q i)) ∧
  val μ b (q b) = val μ b (q c) ∧
  ∀ i, i=b ∨ i=c → ∀ j, ordinary b c j →
    2*val μ i (q j) ≤ val μ i (q b)+val μ i (q c)

lemma choice (base : Legal (0,1) p) (leg : Legal (tail p H x) q)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2) (a : Fin n)
    (bc : b≠c) (u : U≠H) (v : V≠H)
    (data : ∀ μ, is_cake_profile μ → P μ → Slot μ a b c p H U V x ∧ Pair μ a b c q) :
    Win P (d+4) := by
  apply ask c (main p H x)
  intro s
  apply ask c (q c)
  intro y
  apply ask c (p V)
  intro w
  apply ask c (q b)
  intro z
  by_cases take : w+z ≤ s+y
  · apply deliver base leg l r a bc u bc
    rintro μ h ⟨⟨⟨⟨g,S⟩,Y⟩,W⟩,Z⟩
    obtain ⟨M,A,T,L⟩ := data _ h g
    change cost μ c p H x = s at S
    rw [←W,←Z,←Y,←S] at take
    refine ⟨M.copies,M.equal,A,by rw [M.tie,T],(add_le_add (M.topC _ u) le_rfl).trans take,?_⟩
    intro j hj k hk
    constructor
    · exact add_le_add (M.topB _ hj) (by linarith only [T,L b (.inl rfl) k hk])
    linarith only [take,M.pref,M.topC _ hj,L c (.inr rfl) k hk]
  apply deliver base leg l r a bc.symm v bc
  rintro μ h ⟨⟨⟨⟨g,S⟩,Y⟩,W⟩,Z⟩
  obtain ⟨M,A,T,L⟩ := data _ h g
  change cost μ c p H x = s at S
  rw [←W,←Z,←Y,←S] at take
  refine ⟨fun i hi => M.copies i ⟨hi.2,hi.1⟩,M.equal,A,le_of_not_ge take,?_,?_⟩
  · rw [M.tie,T]
    exact add_le_add (M.topB _ v) le_rfl
  intro j hj k hk
  constructor
  · linarith only [take,M.pref,M.topC _ hj,L c (.inr rfl) k hk]
  rw [M.tie]
  exact add_le_add (M.topB _ hj) (by linarith only [T,L b (.inl rfl) k hk])

lemma payPair {t s : ℕ → ℝ} {u : Part} (e : Line u n t) (f : Line u n s)
    {x : Fin n} {k : ℕ} (hk : k+1 < n)
    (occ : x = (⟨k,by omega⟩ : Fin n) ∨ x = ⟨k+1,hk⟩)
    (eq : ∀ j ≠ k+1, s j = t j)
    (r : Equiv.Perm (Fin n))
    (ord : (r b = ⟨k,by omega⟩ ∧ r c = ⟨k+1,hk⟩) ∨
           (r c = ⟨k,by omega⟩ ∧ r b = ⟨k+1,hk⟩))
    (h : is_cake_profile μ)
    (equal : ∀ i j : Fin n, val μ a (cell t i) = val μ a (cell t j))
    (best : ∀ i, i=b ∨ i=c → ∀ j : Fin n, j≠x → 2*val μ i (cell t j) ≤ val μ i (cell t x))
    (short : val μ a (cell s (r b)) ≤ val μ a (cell s (r c)))
    (tie : val μ b (cell s (r b)) = val μ b (cell s (r c))) :
    Pair μ a b c (cell s ∘ r) := by
  let l : Fin n := ⟨k,by omega⟩
  let v : Fin n := ⟨k+1,hk⟩
  have keep (j) (hj : ordinary b c j) : r j ≠ l ∧ r j ≠ v := by
    have J := r.injective.ne hj.1
    have K := r.injective.ne hj.2
    rcases ord with ⟨m,w⟩|⟨m,w⟩
    · exact ⟨fun t => J (t.trans m.symm),fun t => K (t.trans w.symm)⟩
    · exact ⟨fun t => K (t.trans m.symm),fun t => J (t.trans w.symm)⟩
  have stay (j) (hj : ordinary b c j) : cell s (r j) = cell t (r j) := by
    have p := (keep j hj).1
    have q := (keep j hj).2
    have lp : (r j).val ≠ k := fun z => p (Fin.ext z)
    have rp : (r j).val ≠ k+1 := fun z => q (Fin.ext z)
    unfold cell
    rw [eq _ rp,eq _ (by omega : (r j).val+1 ≠ k+1)]
  have comb (i) : val μ i (cell s (r b)) + val μ i (cell s (r c)) =
      val μ i (cell t l) + val μ i (cell t v) := by
    rcases ord with ⟨m,w⟩|⟨m,w⟩
    · rw [m,w]; exact grouped hk e f h i eq
    rw [m,w,add_comm]; exact grouped hk e f h i eq
  constructor
  · intro i hi j hj
    simp only [Function.comp_apply,stay i hi]
    by_cases jb : j=b
    · subst j
      linarith only [comb a,short,equal l (r i),equal v (r i)]
    rw [stay j ⟨jb,hj⟩,equal (r j) (r i)]

  refine ⟨tie,?_⟩
  intro i hi j hj
  simp only [Function.comp_apply,stay j hj]
  have ne : r j ≠ x := by
    rcases occ with rfl|rfl
    · exact (keep j hj).1
    exact (keep j hj).2
  have top := best i hi (r j) ne
  rw [comb i]
  rcases occ with rfl|rfl
  · exact top.trans (le_add_of_nonneg_right (nn μ _ _))
  exact top.trans (le_add_of_nonneg_left (nn μ _ _))

lemma reroute {u : Part} {t : ℕ → ℝ} (e : Line u n t) (r1 : u.2≤1)
    (a : Fin n) (bc : b≠c) (x : Fin n)
    (good : ∀ μ, is_cake_profile μ → P μ →
      (∀ i j : Fin n, val μ a (cell t i)=val μ a (cell t j)) ∧
      ∀ i, i=b ∨ i=c → ∀ j : Fin n, j≠x → 2*val μ i (cell t j) ≤ val μ i (cell t x))
    (step : ∀ q, Legal u q → Win (fun μ => P μ ∧ Pair μ a b c q) d) : Win P (d+4) := by
  obtain ⟨k,hk,occ⟩ := nextCell bc x
  let l : Fin n := ⟨k,by omega⟩
  let z : Fin n := ⟨k+1,hk⟩
  have ne : l ≠ z := by simp [l,z]
  have hi : t (k+2) ≤ 1 := ((e.bounds hk le_rfl).trans_eq e.2.1).trans r1
  refine half b (e.bounds (by omega : k ≤ k+2) hk) hi ?_
  intro m lk kr
  let s := Function.update t (k+1) m
  have f : Line u n s := changeCut e k hk lk kr
  have eq : ∀ j ≠ k+1, s j = t j := fun _ h => by simp [s,h]
  have L : cell s l = (t k,m) := by simp [cell,s,l]
  have R : cell s z = (m,t (k+2)) := by simp [cell,s,z]
  apply compareTwo a (cell s l) (cell s z)
  · obtain ⟨r,rb,rc⟩ := pairPerm bc ne.symm
    apply relax (step _ (f.legal.perm r))
    rintro μ h ⟨⟨p,tie⟩,short⟩
    refine ⟨p,payPair e f hk occ eq r (.inr ⟨rc,rb⟩) h (good _ h p).1 (good _ h p).2 ?_ ?_⟩
    · rwa [rb,rc]
    rw [rb,rc,R,L]; exact tie.symm
  obtain ⟨r,rb,rc⟩ := pairPerm bc ne
  apply relax (step _ (f.legal.perm r))
  rintro μ h ⟨⟨p,tie⟩,short⟩
  refine ⟨p,payPair e f hk occ eq r (.inl ⟨rb,rc⟩) h (good _ h p).1 (good _ h p).2 ?_ ?_⟩
  · rwa [rb,rc]
  rw [rb,rc,L,R]; exact tie

lemma lottery (a : Fin n) (bc : b≠c) (base : Legal (0,1) p)
    (u : U≠H) (v : V≠H) (l : (p H).1 ≤ x) (r : x ≤ (p H).2)
    (data : ∀ μ, is_cake_profile μ → P μ → Slot μ a b c p H U V x) :
    Win P (0+4+4+1+1+1+1+n+n+n) := by
  apply grid (Nat.zero_lt_of_lt a.isLt) a (tail p H x) r (base.2 H).2.2
  intro t e
  apply rowAsk b (cell t)
  intro f
  apply rowAsk c (cell t)
  intro g
  apply ask c (main p H x)
  intro w
  apply ask c (p U)
  intro k
  apply ask b (p U)
  intro s
  apply ask b (p V)
  intro o
  obtain ⟨y,_,best⟩ := univ.exists_max_image f ⟨a,mem_univ _⟩
  have z : ∃ z, z≠y := by
    by_cases he : b=y
    · exact ⟨c,by rw [←he]; exact bc.symm⟩
    exact ⟨b,he⟩
  obtain ⟨z,zy⟩ := z
  obtain ⟨j,jy,maxG⟩ := CakeInitial.topExcept g y z zy
  obtain ⟨i,iy,maxF⟩ := CakeInitial.topExcept f y z zy
  by_cases first : k+g y ≤ w+g j
  · apply deliver base e.legal l r a bc u jy.symm
    rintro μ hp ⟨⟨⟨⟨⟨⟨⟨h,E⟩,F⟩,G⟩,W⟩,K⟩,S⟩,O⟩
    have M := data μ hp h
    change cost μ c p H x = w at W
    refine ⟨M.copies,M.equal,fun _ _ _ _ => (E _ _).le,?_,?_,?_⟩
    · rw [M.tie,F,F]
      exact add_le_add le_rfl (best _ (mem_univ _))
    · rwa [K,G,W,G]
    intro d dh m hm
    rw [F,F,G,G]
    exact ⟨add_le_add (M.topB _ dh) (best _ (mem_univ _)),
      add_le_add ((M.topC _ dh).trans M.pref) (maxG _ hm.1)⟩
  by_cases second : o+f y ≤ s+f i
  · apply deliver base e.legal l r a bc.symm v iy.symm
    rintro μ hm ⟨⟨⟨⟨⟨⟨⟨h,E⟩,F⟩,G⟩,W⟩,K⟩,S⟩,O⟩
    have M := data μ hm h
    change cost μ c p H x = w at W
    have win : cost μ c p H x + g j ≤ val μ c (p V) + g y := by
      linarith only [first,K,W,M.topC _ u]
    refine ⟨fun b' hb => M.copies _ ⟨hb.2,hb.1⟩,M.equal,
      fun _ _ _ _ => (E _ _).le,?_,?_,?_⟩
    · rw [G,G]
      exact (add_le_add le_rfl (maxG _ iy)).trans win
    · rwa [M.tie,O,F,S,F]
    intro d dh m hm'
    rw [G,G,F,F,M.tie]
    exact ⟨(add_le_add ((M.topC _ dh).trans M.pref) (maxG _ hm'.1)).trans win,
      add_le_add (M.topB _ dh) (maxF _ hm'.1)⟩
  apply reroute e (base.2 H).2.2 a bc y
  · rintro μ hm ⟨⟨⟨⟨⟨⟨⟨h,E⟩,F⟩,G⟩,W⟩,K⟩,S⟩,O⟩
    have M := data μ hm h
    change cost μ c p H x = w at W
    have tot (d) : cost μ d p H x + val μ d (tail p H x) = val μ d (p H) := by
      simpa [cost,main,tail] using splitval hm d l r
    have valB : f y ≤ val μ b (tail p H x) := (F y).symm.trans_le (e.legal.le hm b _)
    have valC : g y ≤ val μ c (tail p H x) := (G y).symm.trans_le (e.legal.le hm c _)
    refine ⟨E,?_⟩
    intro d hd t' ne
    rcases hd with he|he <;> subst d
    · rw [F,F]
      linarith only [tot b,M.tie,M.discB,S,O,second,maxF _ ne,valB]
    rw [G,G]
    linarith only [tot c,M.pref,M.discC,W,K,first,maxG _ ne,valC]
  intro q hq
  apply choice base hq l r a bc u v
  rintro μ hm ⟨⟨⟨⟨⟨⟨⟨⟨h,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,pair⟩
  exact ⟨data μ hm h,pair⟩

lemma splitMain (a : Fin n) (bc : b≠c) (base : Legal (0,1) p)
    (H U V : Fin n) (u : U≠H) (v : V≠H) (S T : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i=μ a) ∧ (∀ i j, val μ a (p i)=val μ a (p j)) ∧
      val μ b (p U) = S ∧ val μ c (p V) = T ∧
      S ≤ val μ b (p H) ∧ T ≤ val μ c (p H) ∧
      (∀ j, j ≠ H → val μ b (p j) ≤ S) ∧ (∀ j, j ≠ H → val μ c (p j) ≤ T) ∧
      val μ c (p H)+2*val μ c (p U) ≤ 3*T ∧ val μ b (p H)+2*val μ b (p V) ≤ 3*S) :
    Win P (0+4+4+1+1+1+1+n+n+n+1+1) := by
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
  · apply lottery a bc base u v lx xr
    rintro μ h ⟨⟨g,e⟩,f⟩
    obtain ⟨copies,E,B,C,_,_,top,w,sl,ss⟩ := data _ h g
    refine ⟨copies,E,e.trans B.symm,fun j hj => (top j hj).trans_eq B.symm,
      fun j hj => (w j hj).trans_eq C.symm,?_,by rwa [B],by rwa [C]⟩
    rw [C,←f]
    exact inside h _ le_rfl yx
  apply lottery a bc.symm base v u ly yr
  rintro μ h ⟨⟨g,e⟩,f⟩
  obtain ⟨copies,E,B,C,_,_,top,w,sl,ss⟩ := data _ h g
  refine ⟨fun i hi => copies i ⟨hi.2,hi.1⟩,E,f.trans C.symm,fun j hj => (w j hj).trans_eq C.symm,
    fun j hj => (top j hj).trans_eq B.symm,?_,by rwa [C],by rwa [B]⟩
  rw [B,←e]
  exact inside h _ le_rfl xy

open CakeOrbit
section
variable {A₀ : A n} {Q : M n → Prop} {p₀ : Row (n+2)}
open CakeInitial
def Gap (m : ℕ) (B C : A n → ℝ) :=
  ∀ H, (∀ j, j≠H → B j < B H ∧ C j < C H) →
    ∀ j, j≠H → B j + 6*(1/(m:ℝ)) ≤ B H ∧ C j + 6*(1/(m:ℝ)) ≤ C H

lemma stock (hn : 0 < n) (hm : 0 < m) (base : Legal (0,1) p₀)
    (B C : A n → ℝ)
    (table : ∀ μ, is_cake_profile μ → Q μ → Table μ A₀ p₀ B C)
    (H K : A n) (ne : K ≠ H) (ord : B K ≤ B H)
    (good : ∀ j, j≠H → j≠K → 2*B j + 3*(1/(m:ℝ)) ≤ B H+B K ∧ 2*C j + 3*(1/(m:ℝ)) ≤ C H+C K) :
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
      exact G.1
    simp only [Function.comp_apply,w,h,k]
    exact G.2
  simp only [Function.comp_apply,v,h,k]
  ring

lemma matrix (hn : 0 < n) (hm : 0 < m) (base : Legal (0,1) p₀)
    (B C : A n → ℝ) (gap : Gap m B C)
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
  have both := gap H (fun j hj => ⟨topB j hj,topC j hj⟩)
  have bbig := (both U u).1
  have cbig := (both V v).2
  by_cases first : 2*C V+3*(1/(m:ℝ)) ≤ C H+C U
  · apply stock hn hm base B C table H U u (topB _ u).le
    intro k kh _
    constructor <;> linarith only [first,bbig,topB U u,bu k kh,cv k kh]
  by_cases second : 2*B U+3*(1/(m:ℝ)) ≤ B H+B V
  · apply stock hn hm base B C table H V v (topB _ v).le
    intro k kh _
    constructor <;> linarith only [second,cbig,topC V v,bu k kh,cv k kh]
  have bd : 0+4+4+1+1+1+1+(n+2)+(n+2)+(n+2)+1+1 ≤ limit n m := by
    unfold limit length
    have R := Nat.mul_le_mul_right (2*n) (show 1 ≤ 4*m by omega)
    omega
  apply longer bd
  apply splitMain A₀ bc base H U V u v (B U) (C V)
  intro μ h g
  obtain ⟨E,R,W⟩ := table μ h g
  have copies (i) (hi : ordinary 0 1 i) : μ i=μ A₀ := by
    obtain ⟨k,rfl⟩ := orig hi
    exact E.same k
  refine ⟨copies,E.equal,R _,W _,?_⟩
  simp only [R,W]
  exact ⟨(topB _ u).le,(topC _ v).le,bu,cv,by linarith only [cbig,first],by linarith only [bbig,second]⟩

def KnownGap (μ : M n) (a : A n) (m : ℕ) :=
  (∀ j : Fin n, μ j.succ.succ = μ a) ∧
  ∀ t : ℕ → ℝ, Line (0,1) (n+2) t → (∀ i j : A n, val μ a (cell t i) = val μ a (cell t j)) →
    Gap m (fun j : A n => val μ 0 (cell t j)) (fun j : A n => val μ 1 (cell t j))

lemma build (hn : 0 < n) (hm : 0 < m) (a : A n) :
    Win (fun μ => KnownGap μ a m) (limit n m + (n+2) + (n+2) + (n+2)) := by
  apply grid (by omega) a (0,1) zero_le_one le_rfl
  intro t e
  apply rowAsk 0 (cell t)
  intro B
  apply rowAsk 1 (cell t)
  intro C
  by_cases ok : Gap m B C
  · apply matrix (A₀:=a) hn hm e.legal B C ok
    rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
    exact ⟨⟨p.1,eq⟩,V,W⟩
  apply empty _ a
  rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
  apply ok
  rw [←funext V,←funext W]
  exact p.2 t e eq
end
end
end CakeSwitch

theorem cake_two_rivals_favorite_gap_query_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin (n+2)) :
    ∃ p : RwCakeProtocol (n+2),
      rw_cake_queries_le (n+10 + 4*(4*m+1) + 6*((4*m)*(2*n)) + (n+2) + (n+2) + (n+2)) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t (n+2)=1 ∧ (∀ k<n+2, t k ≤ t (k+1)) →
            let V (i j : Fin (n+2)) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∀ H, (∀ j, j≠H → V 0 j < V 0 H ∧ V 1 j < V 1 H) →
                ∀ j, j≠H → V 0 j + 6*(1/(m:ℝ)) ≤ V 0 H ∧ V 1 j + 6*(1/(m:ℝ)) ≤ V 1 H) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeSwitch.build hn hm a
