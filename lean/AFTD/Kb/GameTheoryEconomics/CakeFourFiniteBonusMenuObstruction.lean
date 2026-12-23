import AFTD.Prelude

/-!
# cake_four_finite_bonus_menu_obstruction

Topic: fair_division   Node: 64913fe51ed7

Provenance: original. Related work: OP-4191, IN-2625. A single round of equal slots, one-sided trimming and connected bonuses. The equal slots and intact slot condition come from the four-agent core. The finite menu restriction on bonus cuts is being tested here. Experiments 75566 and 75569-75574.

For any finite set S of reals there are a real function F on the real line and a sequence q from the naturals into the reals with the following properties. Let G(x)=1−F(1−x). Both F and G are continuous and strictly increasing, fixing 0 and 1. The marks q from index 0 to 4 run from 0 to 1 in steps of F-value 1/4. Agents 0 and 1 use F, agents 2 and 3 use G. For every permutation e of the four slots assigning one to each agent i, take a closed subinterval [l(i),r(i)] of [q(e(i)),q(e(i)+1)], possibly a point. Suppose one or more whole slots remain, the subinterval in slot 0 shares an endpoint with that slot, and no agent envies another's subinterval. Then t, the agent getting slot 0, is 2 or 3, and every other slot remains whole. There is a positive-length remainder [u,v] in slot 0, running from r(t) to q(1) if l(t)=0 or from 0 to l(t) if r(t)=q(1).
For every real sequence z indexed by the naturals with 0 through 4 nondecreasing from u to v and contained in [u,v], and every permutation p assigning each i the bonus [z(p(i)),z(p(i)+1)], suppose the combined values of the main intervals and bonuses give no envy. Call (a,k,b) a mark if for H equal to F or G and some fraction ρ in S between zero and one inclusive, H(z(k))−H(z(a)) = ρ times (H(z(b))−H(z(a))). There are no distinct k,m in {1,2,3} for which (0,k,4) is a mark and any of the following holds. Either (0,m,4) is a mark, or m<k and (0,m,k) is a mark, or k<m and (k,m,4) is a mark.
-/

open Finset
namespace CakeMenu
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

abbrev I := Fin 4

-- Join two increasing pieces where they agree.
def splice (x : ℝ) (f g : ℝ → ℝ) (y : ℝ) := if y ≤ x then f y else g y

def Nice (f : ℝ → ℝ) : Prop := Continuous f ∧ StrictMono f

lemma join {x : ℝ} {f g : ℝ → ℝ} (a : Nice f) (b : Nice g) (e : f x = g x) :
    Nice (splice x f g) := by
  constructor
  · exact a.1.if_le b.1 continuous_id continuous_const (by intro z h; change z = x at h; rwa [h])
  intro y z yz
  unfold splice
  split_ifs with hy hz hz
  · exact a.2 yz
  · exact ((a.2.monotone hy).trans_eq e).trans_lt (b.2 (not_le.mp hz))
  · exact (hy (yz.le.trans hz)).elim
  exact b.2 yz

lemma line (b m : ℝ) (p : 0 < m) : Nice (fun x => b+m*x) :=
  ⟨by fun_prop,fun _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_left lt p) _⟩

-- Local coordinates. The two total amounts are both 4.
def curve (h : ℝ) :=
  splice (1/2) (fun x => 0+(1-4*h)*x) <|
  splice (3/2) (fun x => -2*h+1*x) <|
  splice (7/4) (fun x => -8*h+(1+4*h)*x) <|
  splice (9/4) (fun x => -h+1*x) <|
  splice (5/2) (fun x => 8*h+(1-4*h)*x) <|
  splice (7/2) (fun x => -2*h+1*x) (fun x => -16*h+(1+4*h)*x)

lemma props {h : ℝ} (p : 0 < h) (s : h < 1/500) :
    Nice (curve h) ∧ curve h 0 = 0 ∧ curve h 4 = 4 ∧
    (∀ x, 0 ≤ x → x ≤ 4 → x-2*h ≤ curve h x ∧ curve h x ≤ x) ∧
    (∀ x, 1/2 < x → x ≤ 3/2 → curve h x = x-2*h) ∧
    (∀ x, 7/4 < x → x ≤ 9/4 → curve h x = x-h) ∧
    (∀ x, 5/2 < x → x ≤ 7/2 → curve h x = x-2*h) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold curve
    repeat' first | apply join | apply line
    all_goals norm_num [splice] <;> first | ring1 | linarith
  · norm_num [curve,splice]
  · norm_num [curve,splice]; ring
  · intro x l r
    unfold curve splice
    split_ifs
    all_goals constructor <;> nlinarith
  all_goals
    intro x l r
    unfold curve splice
    split_ifs <;> first | ring1 | exfalso; linarith

def Sep (S : Finset ℝ) (h : ℝ) : Prop :=
  ∀ r ∈ S, ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
    -100*h ≤ (a:ℝ) - b*r → (a:ℝ) - b*r ≤ 100*h → (a:ℝ) = b*r

lemma small (S : Finset ℝ) (ε : ℝ) (pos : 0 < ε) :
    ∃ h, 0 < h ∧ h < ε ∧ Sep S h := by
  classical
  let D := ((((range 5) ×ˢ (range 5)) ×ˢ S).image
    (fun t : (ℕ × ℕ) × ℝ => |(t.1.1:ℝ) - t.1.2*t.2|)).filter (0 < ·)
  have aux : ∃ h : ℝ, 0 < h ∧ h < ε ∧ ∀ x ∈ D, 100*h < x := by
    rcases D.eq_empty_or_nonempty with e|ne
    · exact ⟨ε/2,by linarith,by linarith,by simp [e]⟩
    have d := (mem_filter.mp (D.min'_mem ne)).2
    obtain ⟨h,hp,hh⟩ := exists_between (lt_min pos (div_pos d (show (0:ℝ)<100 by norm_num)))
    refine ⟨h,hp,(lt_min_iff.mp hh).1,fun x hx => ?_⟩
    linarith [(lt_min_iff.mp hh).2,D.min'_le x hx]
  obtain ⟨h,p,s,lo⟩ := aux
  refine ⟨h,p,s,?_⟩
  intro r hr a b ha hb l u
  by_contra e
  have hu : |(a:ℝ) - b*r| ∈ D := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨((a,b),r),?_,rfl⟩, abs_pos.mpr (sub_ne_zero.mpr e)⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_range.mpr (Nat.lt_succ_of_le hb)⟩,hr⟩
  exact (lo _ hu).not_ge (abs_le.mpr ⟨by linarith,u⟩)

def frac (S : Finset ℝ) (z : ℕ → ℝ) (a k b : ℕ) : Prop :=
  ∃ r ∈ S, 0 ≤ r ∧ r ≤ 1 ∧ z k-z a = (z b-z a)*r

def two (S : Finset ℝ) (z w : ℕ → ℝ) : Prop :=
  let cut := fun a k b => frac S z a k b ∨ frac S w a k b
  ∃ k l : ℕ, 0 < k ∧ k < 4 ∧ 0 < l ∧ l < 4 ∧ k ≠ l ∧ cut 0 k 4 ∧
    (cut 0 l 4 ∨ (l < k ∧ cut 0 l k) ∨ (k < l ∧ cut k l 4))

def cell (z : ℕ → ℝ) (i : I) := z (i.val+1) - z i.val

def Happy (z w : ℕ → ℝ) (e : I ≃ I) :=
    cell z (e 0) = cell z (e 1) ∧ cell w (e 2) = cell w (e 3) ∧
    (∀ i, cell w i ≤ cell w (e 2)) ∧ min (cell z (e 2)) (cell z (e 3)) ≤ cell z (e 0)


lemma apportion {z w : ℕ → ℝ} {e : I ≃ I} (ok : Happy z w e) (i : I) :
    cell z i = cell z (e 0) ∨ cell w i = cell w (e 2) := by
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inl ok.1.symm
  · exact Or.inr rfl
  exact Or.inr ok.2.1.symm

lemma near {z w : ℕ → ℝ} {e : I ≃ I} {h : ℝ} (p : 0 < h)
    (z0 : z 0 = 0) (z4 : z 4 = 4) (ok : Happy z w e)
    (bound : ∀ i ≤ 4, z i - 2*h ≤ w i ∧ w i ≤ z i) :
    (∀ i : ℕ, i ≤ 4 → (i:ℝ)-20*h ≤ z i ∧ z i ≤ (i:ℝ)+20*h) := by
  have abs (i : I) : cell z i - 2*h ≤ cell w i ∧ cell w i ≤ cell z i + 2*h := by
    unfold cell
    constructor <;> linarith [bound i.val i.isLt.le,bound (i.val+1) i.isLt]
  have cmp : cell z (e 0) - 2*h ≤ cell w (e 2) ∧ cell w (e 2) ≤ cell z (e 0) + 2*h := by
    refine ⟨(abs (e 0)).1.trans (ok.2.2.1 _),?_⟩
    rcases min_le_iff.mp ok.2.2.2 with l|l
    · linarith [(abs (e 2)).2]
    linarith [(abs (e 3)).2,ok.2.1]
  have r (i : I) : cell z (e 0)-4*h ≤ cell z i ∧ cell z i ≤ cell z (e 0)+4*h := by
    rcases apportion ok i with d|d <;> constructor <;> linarith [abs i]
  have a := r 0
  have b := r 1
  have c := r 2
  have d := r 3
  change cell z (e 0)-4*h ≤ z 1-z 0 ∧ z 1-z 0 ≤ cell z (e 0)+4*h at a
  change cell z (e 0)-4*h ≤ z 2-z 1 ∧ z 2-z 1 ≤ cell z (e 0)+4*h at b
  change cell z (e 0)-4*h ≤ z 3-z 2 ∧ z 3-z 2 ≤ cell z (e 0)+4*h at c
  change cell z (e 0)-4*h ≤ z 4-z 3 ∧ z 4-z 3 ≤ cell z (e 0)+4*h at d
  intro i hi
  interval_cases i <;> norm_num <;> constructor <;> linarith only [a,b,c,d,z0,z4,p]

lemma rigid {S : Finset ℝ} {h : ℝ} (p : 0 < h) (sp : Sep S h)
    {z : ℕ → ℝ} (lim : ∀ i : ℕ, i ≤ 4 → (i:ℝ)-22*h ≤ z i ∧ z i ≤ (i:ℝ)+22*h)
    {a k b : ℕ} (la : a ≤ k) (lb : k ≤ b) (hi : b ≤ 4)
    (cut : frac S z a k b) :
    ((b:ℝ)-a)*(z k-z a) = ((k:ℝ)-a)*(z b-z a) := by
  obtain ⟨r,hr,r0,r1,hk⟩ := cut
  have ml := mul_le_mul_of_nonneg_right (show (b:ℝ)-a-44*h ≤ z b-z a by
    linarith [lim a (by omega),lim b hi]) r0
  have mu := mul_le_mul_of_nonneg_right (show z b-z a ≤ (b:ℝ)-a+44*h by
    linarith [lim a (by omega),lim b hi]) r0
  have rsmall := mul_le_mul_of_nonneg_left r1 p.le
  have eq : ((k:ℝ)-a) = ((b:ℝ)-a)*r := by
    have u := sp r hr (k-a) (b-a) (by omega) (by omega)
    rw [Nat.cast_sub la,Nat.cast_sub (la.trans lb)] at u
    apply u <;> linarith [lim a (by omega),lim k (by omega)]
  rw [hk,eq]
  ring

def Root (x y z h : ℝ) :=
  x = 1 ∨ y = 2 ∨ z = 3 ∨ x-2*h = 1 ∨ y-h = 2 ∨ z-2*h = 3

lemma root_force {z w : ℕ → ℝ} {e : I ≃ I} {h : ℝ} (p : 0 < h)
    (a : z 0 = 0) (b : z 4 = 4) (c : w 0 = 0) (d : w 4 = 4)
    (x : w 1 = z 1-2*h) (y : w 2 = z 2-h) (t : w 3 = z 3-2*h)
    (ok : Happy z w e) (root : Root (z 1) (z 2) (z 3) h) :
    z 1 = 1 ∧ z 2 = 2+h/2 ∧ z 3 = 3+h/2 := by
  let A := cell z (e 0)
  let B := cell w (e 2)
  have bnd (i : I) : cell w i ≤ cell z i+2*h := by
    fin_cases i <;> norm_num [cell] <;> linarith
  have cap : B ≤ A+2*h := by
    dsimp [B,A]
    rcases min_le_iff.mp ok.2.2.2 with m|m
    · linarith [bnd (e 2)]
    linarith [ok.2.1,bnd (e 3)]
  have notlast (i : I) (h0 : e i = 3) (hi : i = 0 ∨ i = 1) : False := by
    have big : B ≥ A+2*h := by
      have u : cell z 3 = A := by
        rw [←h0]
        rcases hi with rfl|rfl
        · rfl
        exact ok.1.symm
      have v : cell w 3 ≤ B := ok.2.2.1 _
      change z 4-z 3 = A at u
      change w 4-w 3 ≤ B at v
      linarith
    have lower (j : I) (nj : j ≠ i) (hj : cell w (e j) = B) : A < cell z (e j) := by
      have ne : e j ≠ 3 := by rw [←h0]; exact e.injective.ne nj
      have sm : ∀ k : I, k ≠ 3 → cell w k ≤ cell z k+h := by
        intro k hk
        fin_cases k <;> first | (exact (hk rfl).elim) | (norm_num [cell]; linarith)
      linarith [sm _ ne]
    have lo := lower 2 (by rcases hi with rfl|rfl <;> decide) rfl
    have hi' := lower 3 (by rcases hi with rfl|rfl <;> decide) ok.2.1.symm
    exact (lt_min lo hi').not_ge ok.2.2.2
  have en0 : e 0 ≠ 3 := fun hh => notlast _ hh (.inl rfl)
  have en1 : e 1 ≠ 3 := fun hh => notlast _ hh (.inr rfl)
  have diff : e 0 ≠ e 1 := e.injective.ne (by decide)
  have slots : (cell z 0 = A ∧ cell z 1 = A ∧ cell w 2 = B) ∨
      (cell z 0 = A ∧ cell z 2 = A ∧ cell w 1 = B) ∨
      (cell z 1 = A ∧ cell z 2 = A ∧ cell w 0 = B) := by
    have good (i : I) (g : e 0 = i ∨ e 1 = i) : cell z i = A := by
      rcases g with rfl|rfl
      · rfl
      exact ok.1.symm
    have other (i : I) (h0 : e 0 ≠ i) (h1 : e 1 ≠ i) : cell w i = B := by
      obtain ⟨j,rfl⟩ := e.surjective i
      fin_cases j
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · rfl
      exact ok.2.1.symm
    have cases : ((e 0=0 ∨ e 1=0) ∧ (e 0=1 ∨ e 1=1) ∧ e 0 ≠ 2 ∧ e 1 ≠ 2) ∨
        ((e 0=0 ∨ e 1=0) ∧ (e 0=2 ∨ e 1=2) ∧ e 0 ≠ 1 ∧ e 1 ≠ 1) ∨
        ((e 0=1 ∨ e 1=1) ∧ (e 0=2 ∨ e 1=2) ∧ e 0 ≠ 0 ∧ e 1 ≠ 0) := by
      revert en0 en1 diff
      generalize e 0 = i
      generalize e 1 = j
      fin_cases i <;> fin_cases j <;> decide
    rcases cases with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
    · exact .inl ⟨good _ h0,good _ h1,other _ h2 h3⟩
    · exact .inr (.inl ⟨good _ h0,good _ h1,other _ h2 h3⟩)
    exact .inr (.inr ⟨good _ h0,good _ h1,other _ h2 h3⟩)
  have last : cell w 3 = B := by
    obtain ⟨j,hj⟩ := e.surjective 3
    rw [←hj]
    fin_cases j
    · exact (en0 hj).elim
    · exact (en1 hj).elim
    · rfl
    exact ok.2.1.symm
  have max1 : cell w 1 ≤ B := ok.2.2.1 1
  have max2 : cell w 2 ≤ B := ok.2.2.1 2
  change w 4-w 3 = B at last
  change w 2-w 1 ≤ B at max1
  change w 3-w 2 ≤ B at max2
  change (z 1-z 0 = A ∧ z 2-z 1 = A ∧ w 3-w 2 = B) ∨
    (z 1-z 0 = A ∧ z 3-z 2 = A ∧ w 2-w 1 = B) ∨
    (z 2-z 1 = A ∧ z 3-z 2 = A ∧ w 1-w 0 = B) at slots
  have z1 : z 1 = 1 := by
    rcases slots with s|s|s <;>
      rcases root with r|r|r|r|r|r <;>
        linarith only [s,r,last,max1,max2,cap,a,b,c,d,x,y,t,p]
  refine ⟨z1,?_⟩
  rcases slots with s|s|s <;> constructor <;>
    linarith only [s,z1,last,max1,max2,cap,a,b,c,d,x,y,t,p]


lemma noTwo {S : Finset ℝ} {h : ℝ} (p : 0 < h) (s : h < 1/500) (sp : Sep S h)
    {z : ℕ → ℝ} (z0 : z 0 = 0) (z4 : z 4 = 4)
    (hz : ∀ i ≤ 4, 0 ≤ z i ∧ z i ≤ 4) (e : I ≃ I)
    (ok : Happy z (curve h ∘ z) e) (cuts : two S z (curve h ∘ z)) : False := by
  let w := curve h ∘ z
  obtain ⟨_,c0,c4,bnd,one,two',three⟩ := props p s
  have w0 : w 0 = 0 := by simp [w,z0,c0]
  have w4 : w 4 = 4 := by simp [w,z4,c4]
  have close (i : ℕ) (hi : i ≤ 4) : z i - 2*h ≤ w i ∧ w i ≤ z i :=
    bnd _ (hz i hi).1 (hz i hi).2
  have lim := near p z0 z4 ok close
  have l1 := lim 1 (by decide)
  have l2 := lim 2 (by decide)
  have l3 := lim 3 (by decide)
  norm_num at l1 l2 l3
  have w1 : w 1 = z 1-2*h := one _ (by linarith) (by linarith)
  have w2 : w 2 = z 2-h := two' _ (by linarith) (by linarith)
  have w3 : w 3 = z 3-2*h := three _ (by linarith) (by linarith)
  have rz := @rigid S h p sp z (by
    intro i hi
    constructor <;> linarith [lim i hi])
  have rw' := @rigid S h p sp w (by
    intro i hi
    constructor <;> linarith [lim i hi,close i hi])
  have first {i : ℕ} (hi : i ≤ 4) (f : frac S z 0 i 4 ∨ frac S w 0 i 4) :
      z i = (i:ℝ) ∨ w i = (i:ℝ) := by
    rcases f with f|f
    · have v := rz (Nat.zero_le _) hi le_rfl f
      norm_num [z0,z4] at v
      exact .inl (by linarith)
    have v := rw' (Nat.zero_le _) hi le_rfl f
    norm_num [w0,w4] at v
    exact .inr (by linarith)
  obtain ⟨k,l,lo,hi,lo',hi',ne,f,g⟩ := cuts
  have u := first hi.le f
  have rr : Root (z 1) (z 2) (z 3) h := by
    unfold Root
    interval_cases k <;> norm_num [w1,w2,w3] at u <;> tauto
  obtain ⟨a,b,c⟩ := root_force p z0 z4 w0 w4 w1 w2 w3 ok rr
  have ke : k = 1 := by
    interval_cases k <;> norm_num at u ⊢
    all_goals rcases u with u|u <;> linarith
  subst k
  have ll : 1 < l := by omega
  rcases g with g|⟨lt,_⟩|⟨_,g⟩
  · have v := first hi'.le g
    interval_cases l <;> norm_num at v <;> rcases v with v|v <;> linarith
  · omega
  rcases g with g|g
  · have v := rz ll.le hi'.le le_rfl g
    interval_cases l <;> norm_num at v <;> linarith
  have v := rw' ll.le hi'.le le_rfl g
  interval_cases l <;> norm_num at v <;> linarith


def Fside (q : ℝ) :=
  splice 4 (fun x => 0+1*x) <|
  splice 6 (fun x => (20-16*q)+(4*q-4)*x) <|
  splice 10 (fun x => (8*q-10)+1*x) <|
  splice 12 (fun x => -22*q+3*q*x) (fun x => 2*q+q*x)

def Gside (h q : ℝ) :=
  splice 4 (fun x => q * curve h x) <|
  splice 6 (fun x => -2*q+(3*q/2)*x) <|
  splice 10 (fun x => 7*q+q*curve h (x-6)) <|
  splice 12 (fun x => -14*q+(5*q/2)*x) (fun x => 4*q+q*x)

def body (h q : ℝ) :=
  splice 13 (Fside q) (fun x => 32*q-Gside h q (26-x))

def mirror (F : ℝ → ℝ) (x : ℝ) := 1 - F (1-x)

def model (h q : ℝ) (x : ℝ) := body h q (26*x)/(32*q)

lemma modelNice {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : 2 < q) :
    Nice (model h q) := by
  have qp : 0 < q := by linarith
  obtain ⟨hc,h0,h4,_⟩ := props hp hs
  have f : Nice (Fside q) := by
    unfold Fside
    repeat' first | apply join | apply line
    all_goals norm_num [splice] <;> first | ring1 | linarith
  have g : Nice (Gside h q) := by
    have g0 : Nice (fun x => q*curve h x) :=
      ⟨continuous_const.mul hc.1, fun _ _ lt => mul_lt_mul_of_pos_left (hc.2 lt) qp⟩
    have g1 : Nice (fun x => 7*q+q*curve h (x-6)) :=
      ⟨continuous_const.add (continuous_const.mul (hc.1.comp (continuous_id.sub continuous_const))),
       fun _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_left (hc.2 (by linarith)) qp) _⟩
    unfold Gside
    repeat' first | apply join | exact g0 | exact g1 | apply line
    all_goals norm_num [splice,h0,h4] <;> first | ring1 | linarith
  have bodyN : Nice (body h q) := by
    apply join f
    · refine ⟨continuous_const.sub (g.1.comp (continuous_const.sub continuous_id)),?_⟩
      intro x y lt
      exact sub_lt_sub_left (g.2 (sub_lt_sub_left lt _)) _
    · norm_num [Fside,Gside,splice]
      ring
  refine ⟨(bodyN.1.comp (continuous_const.mul continuous_id)).div_const _,?_⟩
  intro x y lt
  exact div_lt_div_of_pos_right (bodyN.2 (by linarith)) (by linarith)

lemma mirrorNice {F : ℝ → ℝ} (hf : Nice F) :
    Nice (mirror F) := by
  refine ⟨continuous_const.sub (hf.1.comp (continuous_const.sub continuous_id)),?_⟩
  intro x y lt
  exact sub_lt_sub_left (hf.2 (sub_lt_sub_left lt _)) _

lemma readings {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : 2 < q) (x : ℝ) (hx : x ≤ 13) :
    model h q (x/26) = Fside q x / (32*q) ∧
    mirror (model h q) (x/26) = Gside h q x / (32*q) := by
  have qp : q ≠ 0 := by linarith
  constructor
  · unfold model body splice
    rw [show (26:ℝ)*(x/26) = x by ring,if_pos hx]
  unfold mirror model body splice
  rw [show (26:ℝ)*(1-x/26) = 26-x by ring]
  split
  next e =>
    have r : x=13 := by linarith
    rw [r]
    norm_num [Fside,Gside,splice]
    field_simp
    ring
  simp only [show 26-(26-x)=x by ring]
  field_simp
  ring

def grid (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 10/26
  | 2 => 14/26
  | 3 => (19-2*h)/26
  | _ => 1

def Legal (F : ℝ → ℝ) (q : ℕ → ℝ) :=
  Nice F ∧ F 0 = 0 ∧ F 1 = 1 ∧ q 0 = 0 ∧ q 4 = 1 ∧
  ∀ i : I, cell (F ∘ q) i = 1/4 ∧
    cell (mirror F ∘ q) i = (if i=0 then 11/32 else 7/32)

lemma legal {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : q = 3-2*h) :
    Legal (model h q) (grid h) := by
  have hq2 : 2 < q := by linarith
  have qp : q ≠ 0 := by linarith
  let F := model h q
  let G := mirror F
  have r (x : ℝ) := readings hp hs hq2 x
  obtain ⟨_,c0,c4,_,f1,_⟩ := props hp hs
  have f0 : F 0 = 0 ∧ G 0 = 0 := by
    have t := r 0 (by norm_num)
    norm_num [Fside,Gside,splice,c0] at t
    exact t
  have f4 : F 1 = 1 ∧ G 1 = 1 := by
    have t : 1 - F (1 - 0) = 0 := f0.2
    change F 1 = 1 ∧ 1-F (1-1) = 1
    rw [sub_zero] at t
    rw [sub_self,f0.1,sub_zero]
    exact ⟨by linarith,rfl⟩
  have f : F (10/26) = 1/4 ∧ G (10/26) = 11/32 := by
    have t := r 10 (by norm_num)
    simp only [Fside,Gside,splice,if_neg (show ¬ (10:ℝ) ≤ 4 by norm_num),
      if_neg (show ¬ (10:ℝ) ≤ 6 by norm_num),if_pos le_rfl,show (10:ℝ)-6=4 by norm_num,c4] at t
    rw [show F (10/26)=_ from t.1,show G (10/26)=_ from t.2]
    constructor <;> field_simp <;> ring
  have m : F (14/26) = 1/2 ∧ G (14/26) = 18/32 := by
    have t := r 12 (by norm_num)
    simp only [Fside,Gside,splice,if_neg (show ¬ (12:ℝ) ≤ 4 by norm_num),
      if_neg (show ¬ (12:ℝ) ≤ 6 by norm_num),if_neg (show ¬ (12:ℝ) ≤ 10 by norm_num),
      if_pos le_rfl] at t
    have u : G (12/26)=_ := t.2
    have v : F (12/26)=_ := t.1
    change 1-F (1-12/26)=_ at u
    rw [show (1:ℝ)-12/26=14/26 by ring] at u
    change F (14/26)=_ ∧ 1-F (1-14/26)=_
    rw [show (1:ℝ)-14/26=12/26 by ring,v]
    constructor
    · rw [show F (14/26) = 1 - (1-F (14/26)) by ring,u]
      field_simp
      ring
    field_simp
    ring
  have g : F ((19-2*h)/26) = 3/4 ∧ G ((19-2*h)/26) = 25/32 := by
    have t := r (7+2*h) (by linarith)
    have u : G ((7+2*h)/26)=_ := t.2
    have v : F ((7+2*h)/26)=_ := t.1
    have p : curve h (7+2*h-6) = 1 := by
      rw [f1 _ (by linarith) (by linarith)]
      ring
    simp only [Fside,Gside,splice,if_neg (show ¬ 7+2*h ≤ 4 by linarith),
      if_neg (show ¬ 7+2*h ≤ 6 by linarith),if_pos (show 7+2*h ≤ 10 by linarith),p] at v u
    change 1-F (1-(7+2*h)/26)=_ at u
    rw [show 1-(7+2*h)/26=(19-2*h)/26 by ring] at u
    change F ((19-2*h)/26)=_ ∧ 1-F (1-(19-2*h)/26)=_
    rw [show 1-(19-2*h)/26=(7+2*h)/26 by ring,v]
    constructor
    · rw [show F ((19-2*h)/26) = 1 - (1-F ((19-2*h)/26)) by ring,u]
      field_simp
      ring
    field_simp
    linarith
  refine ⟨modelNice hp hs hq2,f0.1,f4.1,rfl,rfl,?_⟩
  change ∀ i : I, cell (F ∘ grid h) i = _ ∧ cell (G ∘ grid h) i = _
  intro i
  norm_num at f m
  fin_cases i <;> norm_num [cell,grid,f0.1,f0.2,f4.1,f4.2,f.1,f.2,m.1,m.2,g.1,g.2]


def EF (u v : I → ℝ) : Prop :=
    ∀ j, u j ≤ u 0 ∧ u j ≤ u 1 ∧ v j ≤ v 2 ∧ v j ≤ v 3

def whole (q : ℕ → ℝ) (e : I ≃ I) (l r : I → ℝ) (i : I) :=
  l i = q (e i).val ∧ r i = q ((e i).val+1)

def price (F : ℝ → ℝ) (l r : I → ℝ) (i : I) := F (r i) - F (l i)

lemma shrink {F : ℝ → ℝ} (h : StrictMono F) {x y l r : ℝ}
    (a : x ≤ l) (b : r ≤ y) :
    F r - F l ≤ F y - F x ∧ (F r - F l = F y - F x ↔ l=x ∧ r=y) := by
  refine ⟨sub_le_sub (h.monotone b) (h.monotone a),?_,?_⟩
  · intro eq
    constructor <;> apply h.injective <;> linarith [h.monotone a,h.monotone b]
  rintro ⟨rfl,rfl⟩
  rfl

lemma force {F : ℝ → ℝ} {q : ℕ → ℝ}
    (leg : Legal F q) (e : I ≃ I) (l r : I → ℝ)
    (sub : ∀ i, q (e i).val ≤ l i ∧ r i ≤ q ((e i).val+1))
    (intact : ∃ i, whole q e l r i)
    (env : EF (price F l r) (price (mirror F) l r)) :
    let k := e.symm 0
    (k=2 ∨ k=3) ∧ (∀ i, i ≠ k → whole q e l r i) ∧
    price (mirror F) l r k = 7/32 := by
  let k := e.symm 0
  let A := price F l r
  let B := price (mirror F) l r
  let W := whole q e l r
  have cap (i) : A i ≤ 1/4 ∧ (A i = 1/4 ↔ W i) := by
    rw [← (leg.2.2.2.2.2 (e i)).1]
    exact shrink leg.1.2 (sub i).1 (sub i).2
  have high : B k ≤ 11/32 ∧ (B k = 11/32 ↔ W k) := by
    have t := (leg.2.2.2.2.2 (e k)).2
    rw [if_pos (e.apply_symm_apply 0)] at t
    rw [←t]
    exact shrink (mirrorNice leg.1).2 (sub k).1 (sub k).2
  have low (i) (ne : i ≠ k) : B i ≤ 7/32 ∧ (B i = 7/32 ↔ W i) := by
    have t := (leg.2.2.2.2.2 (e i)).2
    rw [if_neg (show e i ≠ 0 from fun u => ne (e.eq_symm_apply.mpr u))] at t
    rw [←t]
    exact shrink (mirrorNice leg.1).2 (sub i).1 (sub i).2
  obtain ⟨j,hj⟩ := intact
  have ma : A j = 1/4 := (cap j).2.mpr hj
  have w0 : W 0 := (cap 0).2.mp ((cap 0).1.antisymm (ma.symm.trans_le (env j).1))
  have w1 : W 1 := (cap 1).2.mp ((cap 1).1.antisymm (ma.symm.trans_le (env j).2.1))
  have tie : B 2 = B 3 := (env 2).2.2.2.antisymm (env 3).2.2.1
  have notW : ¬ W k := by
    intro h
    have top := high.2.mpr h
    by_cases eq : k = 2
    · have off := (low 3 (by rw [eq]; decide)).1
      have v : B k ≤ B 3 := (env k).2.2.2
      linarith
    have v : B k ≤ B 2 := (env k).2.2.1
    linarith [(low 2 (Ne.symm eq)).1]
  have ne0 : k ≠ 0 := by intro h; rw [h] at notW; exact notW w0
  have ne1 : k ≠ 1 := by intro h; rw [h] at notW; exact notW w1
  have role : k=2 ∨ k=3 := by
    have hh : ∀ i : I, i ≠ 0 → i ≠ 1 → i = 2 ∨ i = 3 := by decide
    exact hh _ ne0 ne1
  have val0 : B 0 = 7/32 := (low 0 (Ne.symm ne0)).2.mpr w0
  have v2 : B 2 = 7/32 := by
    refine le_antisymm ?_ (val0.symm.trans_le (env 0).2.2.1)
    rcases role with eq|eq
    · exact tie.trans_le (low 3 (by rw [eq]; decide)).1
    exact (low 2 (by rw [eq]; decide)).1
  have v3 := tie.symm.trans v2
  refine ⟨role,?_,?_⟩
  · intro i hi
    fin_cases i
    · exact w0
    · exact w1
    · exact (low 2 hi).2.mp v2
    exact (low 3 hi).2.mp v3
  change B k = _
  rcases role with eq|eq
  · rwa [eq]
  rwa [eq]

lemma paid {A B : I → ℝ} {k : I} (role : k=2 ∨ k=3)
    (same : ∀ i, i ≠ k → A i = 1/4) (allB : ∀ i, B i = 7/32)
    {q : ℝ} (qp : 0 < q) (z w : ℕ → ℝ) (e : I ≃ I)
    (ok : EF (fun j => A j + cell z (e j)/(32*q))
             (fun j => B j + cell w (e j)/32)) : Happy z w e := by
  have o (i : I) : (i ≠ k → cell z (e i) ≤ cell z (e 0) ∧ cell z (e i) ≤ cell z (e 1)) ∧
      cell w (e i) ≤ cell w (e 2) ∧ cell w (e i) ≤ cell w (e 3) := by
    obtain ⟨a,b,c,d⟩ := ok i
    dsimp only at a b c d
    refine ⟨?_,?_⟩
    · intro ne
      rw [same i ne,same 0 (by rcases role with h|h <;> rw [h] <;> decide)] at a
      rw [same i ne,same 1 (by rcases role with h|h <;> rw [h] <;> decide)] at b
      constructor
      · exact (div_le_div_iff_of_pos_right (by positivity : 0 < 32*q)).mp (le_of_add_le_add_left a)
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < 32*q)).mp (le_of_add_le_add_left b)
    rw [allB,allB] at c d
    constructor <;> linarith
  refine ⟨((o 0).1 (by rcases role with h|h <;> rw [h] <;> decide)).2.antisymm ((o 1).1 (by rcases role with h|h <;> rw [h] <;> decide)).1,
    (o 2).2.2.antisymm (o 3).2.1,?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact (o i).2.1
  apply min_le_iff.mpr
  rcases role with h|h
  · exact .inr ((o 3).1 (by rw [h]; decide)).1
  exact .inl ((o 2).1 (by rw [h]; decide)).1


lemma strip {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : 2 < q)
    (v : ℝ) (hv : v=0 ∨ v=6) :
    let F := model h q
    let G := mirror F
    ∃ a b : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 4 →
      F ((v+x)/26) = a + x / (32*q) ∧ G ((v+x)/26) = b + curve h x / 32 := by
  have qp : q ≠ 0 := by linarith
  rcases hv with rfl|rfl
  · refine ⟨0,0,fun x l r => ?_⟩
    simp only [zero_add]
    rw [(readings hp hs hq x (by linarith)).1,(readings hp hs hq x (by linarith)).2]
    simp only [zero_add,Fside,Gside,splice,if_pos r,one_mul,true_and]
    field_simp
  refine ⟨(8*q-4)/(32*q),7/32,fun x l r => ?_⟩
  obtain ⟨f,g⟩ := readings hp hs hq (6+x) (by linarith)
  rw [f,g]
  simp only [Fside,Gside,splice,if_neg (show ¬6+x ≤ 4 by linarith),
    if_pos (show 6+x ≤ 10 by linarith)]
  by_cases eq : 6+x ≤ 6
  · have z : x=0 := by linarith
    rw [if_pos eq,if_pos eq,z,(props hp hs).2.1]
    constructor <;> field_simp <;> ring
  rw [if_neg eq,if_neg eq,show 6+x-6=x by ring]
  constructor <;> field_simp <;> ring

lemma residue {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : 2 < q)
    {l r : ℝ} (side : l=0 ∨ r=10/26)
    (priceG : mirror (model h q) r - mirror (model h q) l = 7/32) :
    (l=4/26 ∧ r=10/26) ∨ (l=0 ∧ r=6/26) := by
  let F := model h q
  let G := mirror F
  have gi := (mirrorNice (modelNice hp hs hq)).2.injective
  obtain ⟨_,u0,u4,_⟩ := props hp hs
  have t : G (10/26)=11/32 := by
    rw [show G (10/26) = _ from (readings hp hs hq 10 (by norm_num)).2]
    simp only [Gside,splice,if_neg (show ¬(10:ℝ) ≤ 4 by norm_num),
      if_neg (show ¬(10:ℝ) ≤ 6 by norm_num),if_pos le_rfl,show (10:ℝ)-6=4 by norm_num,u4]
    have qp : q ≠ 0 := by linarith
    field_simp
    ring
  have u (v : ℝ) (hv : v=0 ∨ v=6) : G ((v+4)/26) - G (v/26) = 4/32 := by
    obtain ⟨a,b,f⟩ := strip hp hs hq v hv
    have g := (f 0 le_rfl (by norm_num)).2
    rw [add_zero,u0] at g
    change G (v/26) = _ at g
    have k : G ((v+4)/26) = _ := (f 4 (by norm_num) le_rfl).2
    rw [k,u4,g]
    ring
  change G r-G l = _ at priceG
  rcases side with l0|r10
  · right
    refine ⟨l0,gi ?_⟩
    have m := u 6 (.inr rfl)
    rw [show (6:ℝ)+4=10 by norm_num] at m
    have s := u 0 (.inl rfl)
    rw [zero_add,zero_div] at s
    have zero : G 0 = 0 := by
      have w := (readings hp hs hq 0 (by norm_num)).2
      norm_num [Gside,splice,u0] at w
      exact w
    change G r = G (6/26)
    rw [l0] at priceG
    linarith
  left
  refine ⟨gi ?_,r10⟩
  have m := u 0 (.inl rfl)
  rw [zero_add,zero_div] at m
  have zero : G 0 = 0 := by
    have w := (readings hp hs hq 0 (by norm_num)).2
    norm_num [Gside,splice,u0] at w
    exact w
  change G l = G (4/26)
  rw [r10] at priceG
  linarith

lemma pushFrac {S : Finset ℝ} {x y : ℕ → ℝ} {C D : ℝ} (dp : 0 < D)
    (val : ∀ i ≤ 4, x i = C + y i / D)
    {a k b : ℕ} (ha : a ≤ 4) (hk : k ≤ 4) (hb : b ≤ 4) (f : frac S x a k b) :
    frac S y a k b := by
  obtain ⟨r,hr,r0,r1,g⟩ := f
  refine ⟨r,hr,r0,r1,?_⟩
  rw [val k hk,val a ha,val b hb] at g
  field_simp at g
  linarith

lemma pushTwo {S : Finset ℝ} {x y u w : ℕ → ℝ} {a b p q : ℝ}
    (pp : 0 < p) (qp : 0 < q)
    (f : ∀ i ≤ 4, x i = a + u i / p) (g : ∀ i ≤ 4, y i = b + w i / q)
    (t : two S x y) : two S u w := by
  have take (j k m : ℕ) (hj : j ≤ 4) (hk : k ≤ 4) (hm : m ≤ 4) :
      frac S x j k m ∨ frac S y j k m → frac S u j k m ∨ frac S w j k m :=
    Or.imp (pushFrac pp f hj hk hm) (pushFrac qp g hj hk hm)
  obtain ⟨k,l,hk,lk,hl,ll,ne,c,d⟩ := t
  refine ⟨k,l,hk,lk,hl,ll,ne,take _ _ _ (by decide) lk.le le_rfl c,?_⟩
  rcases d with d|⟨lt,d⟩|⟨gt,d⟩
  · exact .inl (take _ _ _ (by decide) ll.le le_rfl d)
  · exact .inr (.inl ⟨lt,take _ _ _ (by decide) ll.le lk.le d⟩)
  exact .inr (.inr ⟨gt,take _ _ _ lk.le ll.le le_rfl d⟩)

lemma scaled {x y : ℕ → ℝ} {a p : ℝ} (f : ∀ i ≤ 4, x i = a + y i / p) (i : I) :
    cell x i = cell y i / p := by
  unfold cell
  rw [f _ i.isLt,f _ i.isLt.le]
  ring

lemma blocked {S : Finset ℝ} {h q : ℝ} (hp : 0 < h) (hs : h < 1/500) (hq : 2 < q)
    (sp : Sep S h)
    {A B : I → ℝ} {k : I} (role : k=2 ∨ k=3)
    (same : ∀ i, i ≠ k → A i = 1/4) (allB : ∀ i, B i = 7/32)
    (v : ℝ) (hv : v=0 ∨ v=6) (z : ℕ → ℝ) (z0 : z 0 = v/26) (z4 : z 4 = (v+4)/26)
    (bounds : ∀ i ≤ 4, z 0 ≤ z i ∧ z i ≤ z 4) (e : I ≃ I) :
    let X := model h q ∘ z
    let Y := mirror (model h q) ∘ z
    EF (fun i => A i + cell X (e i)) (fun i => B i + cell Y (e i)) →
      ¬ two S X Y := by
  intro X Y ok t
  let u (i : ℕ) := 26*z i - v
  let w := curve h ∘ u
  have u0 : u 0 = 0 := by simp only [u,z0]; ring
  have u4 : u 4 = 4 := by simp only [u,z4]; ring
  have lim (i : ℕ) (hi : i ≤ 4) : 0 ≤ u i ∧ u i ≤ 4 := by
    unfold u
    constructor <;> linarith [bounds i hi]
  obtain ⟨a,b,val⟩ := strip hp hs hq v hv
  have both (i : ℕ) (hi : i ≤ 4) : X i = a + u i/(32*q) ∧ Y i = b + w i/32 := by
    have r := val (u i) (lim i hi).1 (lim i hi).2
    rwa [show (v+u i)/26 = z i by unfold u; ring] at r
  have f (i) (hi : i ≤ 4) := (both i hi).1
  have g (i) (hi : i ≤ 4) := (both i hi).2
  have hh : Happy u w e := by
    apply paid role same allB (by linarith : 0 < q)
    intro i
    simpa only [scaled f,scaled g] using ok i
  exact noTwo hp hs sp u0 u4 lim e hh
    (pushTwo (by linarith : 0 < 32*q) (by norm_num : (0:ℝ)<32) f g t)


lemma asTwo {F G : ℝ → ℝ} {z : ℕ → ℝ} {S : Finset ℝ} :
    let mark := fun a k b : ℕ =>
      ∃ H : ℝ → ℝ, (H = F ∨ H = G) ∧
      ∃ ρ ∈ S, 0 ≤ ρ ∧ ρ ≤ 1 ∧ H (z k) - H (z a) = (H (z b)-H (z a))*ρ
    (∃ k m : ℕ, 0 < k ∧ k < 4 ∧ 0 < m ∧ m < 4 ∧ k ≠ m ∧ mark 0 k 4 ∧
        (mark 0 m 4 ∨ (m < k ∧ mark 0 m k) ∨ (k < m ∧ mark k m 4))) →
    two S (F ∘ z) (G ∘ z) := by
  intro mark h
  have split (a k b : ℕ) (t : mark a k b) :
      frac S (F ∘ z) a k b ∨ frac S (G ∘ z) a k b := by
    obtain ⟨H,d,f⟩ := t
    rcases d with rfl|rfl
    · exact .inl f
    exact .inr f
  obtain ⟨k,m,u,v,r,s,n,h,d⟩ := h
  refine ⟨k,m,u,v,r,s,n,split _ _ _ h,?_⟩
  rcases d with a|⟨a,b⟩|⟨a,b⟩
  · exact .inl (split _ _ _ a)
  · exact .inr (.inl ⟨a,split _ _ _ b⟩)
  exact .inr (.inr ⟨a,split _ _ _ b⟩)

end
end CakeMenu

open CakeMenu
set_option maxHeartbeats 1500000

theorem cake_four_finite_bonus_menu_obstruction (S : Finset ℝ) :
    ∃ (F : ℝ → ℝ) (q : ℕ → ℝ),
      let G := fun x => 1 - F (1-x)
      Continuous F ∧ StrictMono F ∧ F 0 = 0 ∧ F 1 = 1 ∧
      Continuous G ∧ StrictMono G ∧ G 0 = 0 ∧ G 1 = 1 ∧
      q 0 = 0 ∧ q 4 = 1 ∧ (∀ j : Fin 4, F (q (j.val+1)) - F (q j.val) = 1/4) ∧
      ∀ (e : Fin 4 ≃ Fin 4) (l r : Fin 4 → ℝ),
        let whole := fun i => l i = q (e i).val ∧ r i = q ((e i).val+1)
        let A := fun i => F (r i) - F (l i)
        let B := fun i => G (r i) - G (l i)
        let fair := fun X Y : Fin 4 → ℝ =>
          ∀ j, X j ≤ X 0 ∧ X j ≤ X 1 ∧ Y j ≤ Y 2 ∧ Y j ≤ Y 3
        let t := e.symm 0
        (∀ i, q (e i).val ≤ l i ∧ l i ≤ r i ∧ r i ≤ q ((e i).val+1)) →
        (l t = 0 ∨ r t = q 1) → (∃ i, whole i) → fair A B →
        (t=2 ∨ t=3) ∧ (∀ i, i ≠ t → whole i) ∧
        ∃ u v : ℝ, u < v ∧
          ((l t = 0 ∧ u = r t ∧ v = q 1) ∨ (r t = q 1 ∧ u = 0 ∧ v = l t)) ∧
          ∀ (z : ℕ → ℝ) (p : Fin 4 ≃ Fin 4),
            z 0 = u → z 4 = v → (∀ i ≤ 4, u ≤ z i ∧ z i ≤ v) →
            (∀ i < 4, z i ≤ z (i+1)) →
            fair (fun i => A i + (F (z ((p i).val+1)) - F (z (p i).val)))
                 (fun i => B i + (G (z ((p i).val+1)) - G (z (p i).val))) →
            let mark := fun a k b : ℕ =>
              ∃ H : ℝ → ℝ, (H = F ∨ H = G) ∧
              ∃ ρ ∈ S, 0 ≤ ρ ∧ ρ ≤ 1 ∧ H (z k) - H (z a) = (H (z b)-H (z a))*ρ
            ¬ ∃ k m : ℕ, 0 < k ∧ k < 4 ∧ 0 < m ∧ m < 4 ∧ k ≠ m ∧ mark 0 k 4 ∧
                (mark 0 m 4 ∨ (m < k ∧ mark 0 m k) ∨ (k < m ∧ mark k m 4)) := by
  obtain ⟨h,p,s,sp⟩ := CakeMenu.small S (1/500) (by norm_num)
  let q := 3-2*h
  have hq : 2 < q := by dsimp [q]; linarith
  let F := model h q
  let G := mirror F
  let d := grid h
  have leg : Legal F d := legal p s rfl
  obtain ⟨nf,f0,f4,d0,d4,cells⟩ := leg
  have ng : Nice G := mirrorNice nf
  refine ⟨F,d,nf.1,nf.2,f0,f4,ng.1,ng.2,?_,?_,d0,d4,fun j => (cells j).1,?_⟩
  · change 1-F (1-0) = _
    rw [sub_zero,f4,sub_self]
  · change 1-F (1-1) = _
    rw [sub_self,f0,sub_zero]
  intro e l r W A B fair t sub side intact env
  obtain ⟨role,rest,paidG⟩ := force (show Legal F d from ⟨nf,f0,f4,d0,d4,cells⟩) e l r
    (fun i => ⟨(sub i).1,(sub i).2.2⟩) intact env
  have same (i) (hi : i ≠ t) : A i = 1/4 := by
    obtain ⟨a,b⟩ := rest i hi
    change F (r i) - F (l i) = 1/4
    rw [a,b]
    exact (cells (e i)).1
  have allB (i) : B i = 7/32 := by
    by_cases e' : i=t
    · subst i
      exact paidG
    obtain ⟨a,b⟩ := rest i e'
    change G (r i)-G (l i) = 7/32
    rw [a,b]
    have v := (cells (e i)).2
    rw [if_neg (show e i ≠ 0 from fun u => e' (e.eq_symm_apply.mpr u))] at v
    exact v
  refine ⟨role,rest,?_⟩
  have off : ∃ v : ℝ, (v=0 ∨ v=6) ∧
      ((l t=0 ∧ v/26=r t ∧ (v+4)/26=d 1) ∨ (r t=d 1 ∧ v/26=0 ∧ (v+4)/26=l t)) := by
    rcases residue p s hq (l:=l t) (r:=r t) side paidG with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨0,.inl rfl,.inr ⟨v,by norm_num,by rw [u]; norm_num⟩⟩
    exact ⟨6,.inr rfl,.inl ⟨u,v.symm,by norm_num [d,grid]⟩⟩
  obtain ⟨v,hv,w⟩ := off
  refine ⟨v/26,(v+4)/26,by linarith,w,?_⟩
  intro z b z0 z4 bounds _ win mark bad
  have inside (i) (hi : i ≤ 4) : z 0 ≤ z i ∧ z i ≤ z 4 := by
    rw [z0,z4]
    exact bounds i hi
  exact blocked p s hq sp (A:=A) (B:=B) (k:=t) role same allB v hv z z0 z4 inside b win
    (asTwo (F:=F) (G:=G) (S:=S) (z:=z) bad)
