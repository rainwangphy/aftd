import AFTD.Prelude

/-!
# condorcet_rank_two_reply_iff

Topic: social_choice   Node: d1333d0bcd9f

Provenance: original. Related work: OP-4157, IN-2651. Original result on the two sequential rank replies. The question concerns repeated uniform replies to four candidates, motivated by the four-seat opposition model in https://hexagonmath.org/pdf/2611.00898v1 and the independent-sampling upper bound in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/two_replies.md.

On any finite set U of n = 2d > 0 ballots let M and T be natural-valued ranks strictly below n there. For every integer cutoff t from 0 to n assume the fractions of U with M<t, T<t, and both are at least the fourth, third and seventh powers of t/n respectively. There exist natural-valued replies Y and Z, each uniform on U in the sense that exactly t ballots have rank below t for every such t, with Y ≥ M on at least d ballots and Z ≥ max(Y,T) on at least d ballots, if and only if for every pair of natural cutoffs a<b≤n, a+b is at most n plus the count with M<b plus the count with both T<a and M<a plus the count with T<a and M≥b.
-/

open Finset
namespace RankSlots
set_option maxHeartbeats 1000000
variable {α : Type} [DecidableEq α] {U : Finset α} {n d : ℕ} {R M T : α → ℕ}

def low (U : Finset α) (M : α → ℕ) (a : ℕ) := U.filter (fun x => M x < a)
@[simp] lemma mem {x : α} {a : ℕ} : x ∈ low U M a ↔ x ∈ U ∧ M x < a := mem_filter
lemma sub (U : Finset α) (M : α → ℕ) (a : ℕ) : low U M a ⊆ U := filter_subset _ _
lemma mono (U : Finset α) (M : α → ℕ) {a b : ℕ} (h : a ≤ b) :
    low U M a ⊆ low U M b := fun _ hx =>
  mem.mpr ⟨(mem.mp hx).1, lt_of_lt_of_le (mem.mp hx).2 h⟩
lemma whole (h : ∀ x ∈ U, M x < n) : low U M n = U :=
  Subset.antisymm (sub ..) fun x hx => mem.mpr ⟨hx,h x hx⟩

def Uniform (U : Finset α) (n : ℕ) (Y : α → ℕ) : Prop :=
  ∀ a ≤ n, (low U Y a).card = a

lemma put {i : α} (hi : i ∈ U) {Y : α → ℕ} {s : ℕ} (yi : n ≤ Y i) {t : ℕ}
    (ht : t ≤ n) :
    low U (Function.update Y i s) t =
      if s<t then insert i (low U Y t) else low U Y t := by
  ext x
  by_cases e : x=i
  · subst x
    have h : ¬ Y i<t := by omega
    split <;> simp_all <;> omega
  · split <;> simp [mem,e]

lemma schedule (_hn : U.card = n)
    (start : ∀ t ≤ n, t ≤ (low U R t).card)
    (both : ∀ t ≤ n, t ≤ (low U R t ∩ low U T t).card + d) :
    ∃ Y : α → ℕ, Uniform U n Y ∧ (∀ x ∈ U, R x ≤ Y x) ∧
      ∀ t ≤ n, t ≤ (low U Y t ∩ low U T t).card + d := by
  have step (s : ℕ) (hs : s ≤ n) :
      ∃ Y : α → ℕ, (∀ x ∈ U, R x ≤ Y x ∧ (Y x<s ∨ n ≤ Y x)) ∧
        (∀ t ≤ n, (low U Y t).card = min s t) ∧
        ∀ t ≤ n, min s t ≤ (low U Y t ∩ low U T t).card + d := by
    induction s with
    | zero =>
      refine ⟨fun x => max n (R x),fun x _ => ⟨le_max_right ..,Or.inr (le_max_left ..)⟩,
        fun t ht => ?_,fun t _ => by simp⟩
      have e : low U (fun x => max n (R x)) t = ∅ := by
        ext x
        simp [not_lt.mpr ht]
      simp [e]
    | succ s ih =>
      obtain ⟨Y,ok,cnt,safe⟩ := ih (by omega)
      have lt : (low U Y s).card < (low U R (s+1)).card := by
        rw [cnt s (by omega),min_self]
        exact start _ hs
      obtain ⟨i,hi,pick⟩ := exists_min_image _ T (sdiff_nonempty_of_card_lt_card lt)
      obtain ⟨ir,iy⟩ := mem_sdiff.mp hi
      obtain ⟨iu,r⟩ := mem.mp ir
      have z : n ≤ Y i := (ok i iu).2.resolve_left fun q => iy (mem.mpr ⟨iu,q⟩)
      refine ⟨Function.update Y i s,?_,?_,?_⟩
      · intro x xu
        by_cases e : x=i
        · subst x
          rw [Function.update_self]
          exact ⟨Nat.le_of_lt_succ r,Or.inl (Nat.lt_succ_self _)⟩
        rw [Function.update_of_ne e]
        exact ⟨(ok x xu).1,(ok x xu).2.imp_left (fun h => by omega)⟩
      · intro t ht
        rw [put iu z ht]
        split
        · rw [card_insert_of_notMem (fun h => (not_lt.mpr (ht.trans z)) (mem.mp h).2),cnt t ht]
          omega
        rw [cnt t ht]
        omega
      intro t ht
      rw [put iu z ht]
      have prior := safe t ht
      split
      next st =>
        by_cases e : T i < t
        · have q : insert i (low U Y t) ∩ low U T t = insert i (low U Y t ∩ low U T t) := by
            ext x
            by_cases xeq : x=i
            · subst x; simp [iu,e]
            simp [xeq]
          rw [q,card_insert_of_notMem (fun h =>
            (not_lt.mpr (ht.trans z)) (mem.mp (mem_inter.mp h).1).2)]
          omega
        have inc : low U R (s+1) ∩ low U T (s+1) ⊆ insert i (low U Y t) ∩ low U T t := by
          intro x hx
          obtain ⟨u,v⟩ := mem_inter.mp hx
          refine mem_inter.mpr ⟨mem_insert_of_mem ?_,mono U T st v⟩
          by_cases xy : x ∈ low U Y s
          · exact mono U Y st.le xy
          have a := pick x (mem_sdiff.mpr ⟨u,xy⟩)
          have b := (mem.mp v).2
          omega
        exact le_trans (min_le_left ..) ((both (s+1) hs).trans (Nat.add_le_add_right (card_le_card inc) _))
      omega
  obtain ⟨Y,a,b,c⟩ := step n le_rfl
  exact ⟨Y,fun t ht => (b t ht).trans (min_eq_right ht),fun x h => (a x h).1,
    fun t ht => by simpa [min_eq_right ht] using c t ht⟩

def Fits (U : Finset α) (M : α → ℕ) (n : ℕ) (B : ℕ → ℝ) (E : Finset α) :=
  ∀ b ≤ n, ((E ∩ low U M b).card:ℝ) ≤ B b

lemma grow
    {B : ℕ → ℝ} {E F : Finset α} {a k : ℕ} (prior : E ⊆ F) (fu : F ⊆ U)
    (fit : Fits U M n B E) (avail : k ≤ F.card + d)
    (cut : ∀ b, a < b → b ≤ n → B a + k ≤
       B b + d + (F ∩ low U M a).card + (F \ low U M b).card) :
    ∃ D : Finset α, E ⊆ D ∧ D ⊆ F ∧ Fits U M n B D ∧
      k ≤ (F ∩ (D ∪ low U M a)).card + d := by
  classical
  let options := F.powerset.filter (fun D => E ⊆ D ∧ Fits U M n B D)
  obtain ⟨D,hd,largest⟩ := exists_max_image options Finset.card
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr prior,Subset.rfl,fit⟩⟩
  obtain ⟨df,ed,h⟩ := mem_filter.mp hd
  have sf := mem_powerset.mp df
  refine ⟨D,ed,sf,h,?_⟩
  by_cases all : F ⊆ D ∪ low U M a
  · rwa [inter_eq_left.mpr all]
  obtain ⟨x,fx,nx⟩ := not_subset.mp all
  obtain ⟨y,hy,my⟩ := exists_max_image (F \ D) M
    ⟨x,mem_sdiff.mpr ⟨fx,fun u => nx (mem_union_left _ u)⟩⟩
  obtain ⟨fy,ny⟩ := mem_sdiff.mp hy
  have cant : ¬Fits U M n B (insert y D) := by
    intro q
    have l := largest (insert y D) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset fy sf),ed.trans (subset_insert ..),q⟩)
    rw [card_insert_of_notMem ny] at l
    omega
  unfold Fits at cant
  push Not at cant
  obtain ⟨b,bn,p⟩ := cant
  have yb : y ∈ low U M b := by
    by_contra u
    have eq : insert y D ∩ low U M b = D ∩ low U M b := by
      ext z
      by_cases e : z=y
      · subst z; simp [u]
      simp [e]
    rw [eq] at p
    exact (h b bn).not_gt p
  have xa : a ≤ M x := le_of_not_gt fun ax => nx (mem_union_right _ (mem.mpr ⟨fu fx,ax⟩))
  have ab : a < b := lt_of_le_of_lt (xa.trans
    (my x (mem_sdiff.mpr ⟨fx,fun u => nx (mem_union_left _ u)⟩))) (mem.mp yb).2
  have qb : F \ low U M b = D \ low U M b := by
    ext z
    simp only [mem_sdiff]
    constructor
    · rintro ⟨fz,v⟩
      refine ⟨?_,v⟩
      by_contra dz
      exact v (mem.mpr ⟨fu fz, lt_of_le_of_lt (my z (mem_sdiff.mpr ⟨fz,dz⟩)) (mem.mp yb).2⟩)
    exact fun e => ⟨sf e.1,e.2⟩
  have eq : insert y D ∩ low U M b = insert y (D ∩ low U M b) := by
    ext z
    by_cases e : z=y
    · subst z; simp [yb]
    simp [e]
  rw [eq,card_insert_of_notMem (fun v => ny (mem_inter.mp v).1),Nat.cast_add,Nat.cast_one] at p
  have cost := cut b ab bn
  rw [qb] at cost
  have c := h a (ab.le.trans bn)
  have q : k + (D ∩ low U M a).card < (D ∩ low U M b).card + 1 + d +
      (F ∩ low U M a).card + (D \ low U M b).card := by
    have v : (k:ℝ) + (D ∩ low U M a).card < (D ∩ low U M b).card + (1:ℝ) + d +
        (F ∩ low U M a).card + (D \ low U M b).card := by linarith only [p,cost,c]
    exact_mod_cast v
  have t := card_sdiff_add_card_inter D (low U M b)
  have v : F ∩ (D ∪ low U M a) = D ∪ (F ∩ low U M a) := by
    rw [inter_union_distrib_left, inter_eq_right.mpr sf]
  rw [v]
  have z := card_union_add_card_inter D (F ∩ low U M a)
  rw [← inter_assoc,inter_eq_left.mpr sf] at z
  omega
end RankSlots
open Finset
namespace RankSlots
set_option maxHeartbeats 1000000
variable {α : Type} [DecidableEq α] {U : Finset α} {n d : ℕ} {R M T : α → ℕ}

def cap (U : Finset α) (M : α → ℕ) (d t : ℕ) : ℝ :=
  min ((low U M t).card:ℝ) ((low U M t).card + (d:ℝ) - t)

def Success (U : Finset α) (d : ℕ) (M Y : α → ℕ) :=
  (U.filter (fun x => M x ≤ Y x)).card ≥ d

lemma fill (hn : U.card = n) (half : n=2*d)
    (top : ∀ x ∈ U, M x < n) {E : Finset α} (eu : E ⊆ U)
    (h : Fits U M n (cap U M d) E) :
    ∃ R : α → ℕ, Success U d M R ∧
      ∀ a ≤ n, a ≤ (low U R a).card ∧ E ∪ low U M a ⊆ low U R a ∨ a=0 := by
  have c (b : ℕ) (_ : 0 < b) (bn : b ≤ n) : cap U M d 0 + n ≤
      cap U M d b + d + (U ∩ low U M 0).card + (U \ low U M b).card := by
    have e : low U M 0 = ∅ := by ext; simp
    have l := card_sdiff_add_card_eq_card (sub U M b)
    have p : (b:ℝ) ≤ 2*d := by exact_mod_cast (show b ≤ 2*d by omega)
    have q : ((U \ low U M b).card:ℝ)+(low U M b).card=n := by exact_mod_cast l.trans hn
    unfold cap
    rw [e,card_empty,inter_empty,card_empty]
    push_cast
    rw [min_eq_left (show (0:ℝ) ≤ 0+(d:ℝ)-0 by simp)]
    rcases min_choice ((low U M b).card:ℝ) ((low U M b).card+(d:ℝ)-b) with m|m <;>
      rw [m] <;> linarith
  obtain ⟨D,ed,du,hD,k⟩ := grow eu (Subset.rfl : U ⊆ U) h (show n ≤ U.card+d by omega) c
  have e0 : low U M 0 = ∅ := by ext; simp
  rw [e0,union_empty,inter_eq_right.mpr du] at k
  have z := le_trans (hD n le_rfl) (min_le_right ..)
  rw [whole top,inter_eq_left.mpr du,hn] at z
  have dn : D.card ≤ d := by
    have l : (D.card:ℝ) ≤ d := by linarith
    exact_mod_cast l
  have ds : D.card=d := by omega
  let R := fun x => if x ∈ D then 0 else M x
  refine ⟨R,?_,?_⟩
  · have su : U \ D ⊆ U.filter (fun x => M x ≤ R x) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨a,by simp [R,b]⟩
    have l := card_le_card su
    have m := card_sdiff_add_card_eq_card du
    unfold Success
    omega
  intro a an
  by_cases az : a=0
  · exact Or.inr az
  have eq : low U R a = D ∪ low U M a := by
    ext x
    by_cases r : x ∈ D
    · simp [R,r,du r,Nat.pos_of_ne_zero az]
    simp [R,r]
  rw [eq]
  refine Or.inl ⟨?_,union_subset_union ed Subset.rfl⟩
  have l := (hD a an).trans (min_le_right ..)
  have lim : (D ∩ low U M a).card + a ≤ (low U M a).card + d := by
    have v : ((D ∩ low U M a).card:ℝ)+a ≤ (low U M a).card+d := by linarith
    exact_mod_cast v
  have s := card_union_add_card_inter D (low U M a)
  omega

lemma pass {Y : α → ℕ} (h : Success U d M R) (u : ∀ x ∈ U, R x ≤ Y x) :
    Success U d M Y := le_trans h (card_le_card fun x v => by
  obtain ⟨a,b⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨a,b.trans (u x a)⟩)

lemma one (hn : U.card = n) (half : n=2*d)
    (top : ∀ x ∈ U, M x < n) (h : ∀ a ≤ n, a ≤ (low U M a).card + d) :
    ∃ Z, Uniform U n Z ∧ Success U d M Z := by
  have e : Fits U M n (cap U M d) ∅ := by
    intro a an
    have w : (a:ℝ) ≤ (low U M a).card + d := by exact_mod_cast h a an
    simp only [empty_inter,card_empty,Nat.cast_zero,cap]
    exact le_min (by positivity) (sub_nonneg.mpr w)
  obtain ⟨R,win,s⟩ := fill hn half top (empty_subset U) e
  have l (t : ℕ) (ht : t ≤ n) : t ≤ (low U R t).card := by
    rcases s t ht with v|v
    · exact v.1
    omega
  have both (t : ℕ) (ht : t ≤ n) : t ≤ (low U R t ∩ low U R t).card + d := by
    rw [inter_self]
    exact (l t ht).trans (Nat.le_add_right _ _)
  obtain ⟨Z,flat,ok,_⟩ := schedule hn l both
  exact ⟨Z,flat,pass win ok⟩

def Two (U : Finset α) (n d : ℕ) (M T : α → ℕ) :=
  ∃ Y Z : α → ℕ, Uniform U n Y ∧ Uniform U n Z ∧
    Success U d M Y ∧ Success U d (fun x => max (Y x) (T x)) Z

lemma assign (hn : U.card = n) (half : n=2*d)
    (mt : ∀ x ∈ U, M x < n) (tt : ∀ x ∈ U, T x < n)
    (avail : ∀ t ≤ n, t ≤ (low U T t).card+d)
    (B : ℕ → ℝ) (bp : ∀ a ≤ n, 0 ≤ B a)
    (bc : ∀ a ≤ n, B a ≤ cap U M d a)
    (link : ∀ a b, a<b → b≤n → B a + a ≤
      B b + d + (low U T a ∩ low U M a).card + (low U T a \ low U M b).card) :
    Two U n d M T := by
  have seq (t : ℕ) (ht : t ≤ n) :
      ∃ D ⊆ low U T t, Fits U M n B D ∧ ∀ a ≤ t,
        a ≤ (low U T a ∩ (D ∪ low U M a)).card + d := by
    induction t with
    | zero =>
      refine ⟨∅,empty_subset _,fun b bn => ?_,by intros; omega⟩
      simpa using bp b bn
    | succ t ih =>
      obtain ⟨E,e,f,w⟩ := ih (by omega)
      obtain ⟨D,ed,du,h,g⟩ := grow (e.trans (mono U T (Nat.le_succ _))) (sub ..) f
        (avail (t+1) ht) (link (t+1))
      refine ⟨D,du,h,fun a ha => ?_⟩
      rcases ha.eq_or_lt with r|r
      · subst a; exact g
      exact le_trans (w a (by omega)) (Nat.add_le_add_right
        (card_le_card (inter_subset_inter Subset.rfl (union_subset_union ed Subset.rfl))) _)
  obtain ⟨D,du,h,e⟩ := seq n le_rfl
  obtain ⟨R,win,s⟩ := fill hn half mt (du.trans (sub ..)) (fun a ha => (h a ha).trans (bc a ha))
  have l (t : ℕ) (ht : t ≤ n) : t ≤ (low U R t).card := by
    rcases s t ht with v|v
    · exact v.1
    omega
  have both (t : ℕ) (ht : t ≤ n) : t ≤ (low U R t ∩ low U T t).card+d := by
    rw [inter_comm]
    rcases s t ht with v|v
    · exact le_trans (e t ht) (Nat.add_le_add_right
        (card_le_card (inter_subset_inter Subset.rfl v.2)) _)
    omega
  obtain ⟨Y,y,ok,b⟩ := schedule hn l both
  have m : low U Y n = U :=
    eq_of_subset_of_card_le (sub ..) (by rw [y n le_rfl,hn])
  have top (x : α) (xu : x ∈ U) : max (Y x) (T x) < n :=
    max_lt (mem.mp (show x ∈ low U Y n by rwa [m])).2 (tt x xu)
  have price (t : ℕ) (ht : t ≤ n) :
      t ≤ (low U (fun x => max (Y x) (T x)) t).card+d := by
    have eq : low U (fun x => max (Y x) (T x)) t = low U Y t ∩ low U T t := by
      ext x; simp;tauto
    rw [eq]; exact b t ht
  obtain ⟨Z,z,p⟩ := one hn half top price
  exact ⟨Y,Z,y,z,pass win ok,p⟩
end RankSlots
open Finset
namespace RankSlots
set_option maxHeartbeats 1800000

lemma tangent {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (r : ℝ) (hr : 0 < r) :
    r^d * (1 + (d:ℝ) * (x/r-1)) ≤ x^d := by
  have h := one_add_mul_sub_le_pow (a:=x/r)
    (le_trans (show (-1:ℝ) ≤ 0 by norm_num) (div_nonneg hx hr.le)) d
  have e := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le d)
  rwa [div_pow,mul_div_cancel₀ _ (pow_ne_zero d hr.ne')] at e

lemma cubic {x : ℝ} (h : 0 ≤ x) : x ≤ x^3+1/2 := by
  have a := tangent h 3 (55/100) (by norm_num)
  have b := tangent h 3 (60/100) (by norm_num)
  norm_num at a b
  linarith
lemma quartic {x : ℝ} (h : 0 ≤ x) : x ≤ x^4+1/2 := by
  have a := tangent h 4 (62/100) (by norm_num)
  have b := tangent h 4 (64/100) (by norm_num)
  norm_num at a b
  linarith
lemma left_price {x : ℝ} (h : 0 ≤ x) :
    98/1000 ≤ 11/20*(x^4+x^3)+9/20*x^7+1/2-x := by
  have a := tangent h 3 (559/1000) (by norm_num)
  have b := tangent h 3 (561/1000) (by norm_num)
  have c := tangent h 4 (560/1000) (by norm_num)
  have d := tangent h 7 (560/1000) (by norm_num)
  norm_num at a b c d
  linarith only [a,b,c,d]
lemma add_price {x : ℝ} (h : 0 ≤ x) :
    22/1000 ≤ 11/20*x^3+9/20*x^7+1/2-x := by
  have a := tangent h 3 (660/1000) (by norm_num)
  have b := tangent h 3 (669/1000) (by norm_num)
  have d := tangent h 7 (665/1000) (by norm_num)
  norm_num at a b d
  linarith only [a,b,d]
lemma right_price {x : ℝ} (h : 0 ≤ x) :
    x ≤ 9/20*x^4 + 1/2 + 12/100 := by
  have a := tangent h 4 (82/100) (by norm_num)
  have b := tangent h 4 (83/100) (by norm_num)
  norm_num at a b
  linarith only [a,b]

noncomputable def budget (a g : ℝ) : ℝ :=
  min (min g (g+1/2-a)) (max 0 (11/20*g-98/1000))

lemma source {a g : ℝ} (h : 0 ≤ a) (hg : a^4 ≤ g) : 0 ≤ budget a g :=
  le_min (le_min ((by positivity : 0 ≤ a^4).trans hg) (by linarith [quartic h])) (le_max_left ..)

lemma edge {x y g k h o : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (gx : x^4 ≤ g) (ky : y^4 ≤ k)
    (joint : x^7 ≤ h) (res : 0 ≤ o) (gap : g+x^3 ≤ k+h+o)
    (test : x+y ≤ 1+k+h+o) :
    budget x g + x ≤ budget y k + 1/2 + h + o := by
  have kp : 0 ≤ k := le_trans (by positivity) ky
  have b : budget x g ≤ 0 ∨ budget x g ≤ 11/20*g-98/1000 :=
    le_max_iff.mp (min_le_right ..)
  suffices w : budget x g + x - 1/2 - h - o ≤ budget y k by linarith
  unfold budget at *
  rcases b with b|b
  · have a : min (min g (g+1/2-x)) (max 0 (11/20*g-98/1000)) + x - 1/2 - h - o ≤
        11/20*k-98/1000 := by linarith only [left_price px,gap,joint,res,gx,b]
    exact le_min (le_min (by linarith only [kp,a]) (by linarith only [test,b]))
      (le_max_of_le_right a)
  have a : min (min g (g+1/2-x)) (max 0 (11/20*g-98/1000)) + x - 1/2 - h - o ≤
      11/20*k-12/100 := by linarith only [add_price px,gap,joint,res,b]
  exact le_min (le_min (by linarith only [kp,a]) (by linarith only [a,ky,right_price py]))
    (le_max_of_le_right (by linarith only [a]))

lemma share {x y g k h o : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (gx : x^4 ≤ g) (ky : y^4 ≤ k)
    (joint : x^6 ≤ h) (res : 0 ≤ o) (gap : g+x^3 ≤ k+h+o) :
    x+y ≤ 1+k+h+o := by
  have p : 57/1000 ≤ 3/8*(x^4+x^3)+5/8*x^6+1/2-x := by
    have a := tangent px 3 (59/100) (by norm_num)
    have b := tangent px 3 (60/100) (by norm_num)
    have c := tangent px 4 (596/1000) (by norm_num)
    have d := tangent px 6 (596/1000) (by norm_num)
    norm_num at a b c d
    linarith only [a,b,c,d]
  have q : y ≤ 5/8*y^4+1/2+57/1000 := by
    have a := tangent py 4 (73/100) (by norm_num)
    have b := tangent py 4 (74/100) (by norm_num)
    norm_num at a b
    linarith only [a,b]
  linarith only [p,q,gx,ky,joint,res,gap]

variable {α : Type} [DecidableEq α] {U : Finset α} {n d : ℕ} {M T : α → ℕ}

lemma union_bound (U : Finset α) (T M : α → ℕ) {a b : ℕ} (ab : a ≤ b) :
    (low U M a).card + (low U T a).card ≤ (low U M b).card +
      (low U T a ∩ low U M a).card + (low U T a \ low U M b).card := by
  have s := mono U M ab
  have f : low U T a ∩ low U M b ⊆
      (low U T a ∩ low U M a) ∪ (low U M b \ low U M a) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    by_cases e : x ∈ low U M a
    · exact mem_union_left _ (mem_inter.mpr ⟨u,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨v,e⟩)
  have l := (card_le_card f).trans (card_union_le ..)
  have e := card_sdiff_add_card_eq_card s
  have q := card_sdiff_add_card_inter (low U T a) (low U M b)
  omega

def Powers (U : Finset α) (n : ℕ) (M T : α → ℕ) (r : ℕ) :=
  ∀ t ≤ n, ((t:ℝ)/n)^4 ≤ ((low U M t).card:ℝ)/n ∧
    ((t:ℝ)/n)^3 ≤ ((low U T t).card:ℝ)/n ∧
    ((t:ℝ)/n)^r ≤ ((low U T t ∩ low U M t).card:ℝ)/n

def Cuts (U : Finset α) (n : ℕ) (M T : α → ℕ) :=
  ∀ a b, a<b → b≤n → a+b ≤ n + (low U M b).card +
    (low U T a ∩ low U M a).card + (low U T a \ low U M b).card

lemma gap {a b : ℕ} (np : 0<n) (ab : a<b) (bn : b≤n)
    {r : ℕ} (p : Powers U n M T r) :
    (low U M a).card/(n:ℝ) + ((a:ℝ)/n)^3 ≤ (low U M b).card/(n:ℝ) +
      (low U T a ∩ low U M a).card/(n:ℝ) + (low U T a \ low U M b).card/(n:ℝ) := by
  apply le_trans (add_le_add le_rfl (p a (ab.le.trans bn)).2.1)
  have h := union_bound U T M ab.le
  rw [← add_div,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

lemma enough (hn : U.card=n) (np : 0<n) (half : n=2*d)
    (mt : ∀ x ∈ U, M x < n) (tt : ∀ x ∈ U, T x < n)
    (p : Powers U n M T 7) (cut : Cuts U n M T) : Two U n d M T := by
  let B := fun a : ℕ => (n:ℝ)*budget ((a:ℝ)/n) ((low U M a).card/(n:ℝ))
  have h : (n:ℝ)=2*d := by exact_mod_cast half
  have nn : 0 < (n:ℝ) := by positivity
  apply assign hn half mt tt _ B
  · intro a an
    exact mul_nonneg nn.le (source (by positivity) (p a an).1)
  · intro a an
    have q := mul_le_mul_of_nonneg_left
      (show budget ((a:ℝ)/n) ((low U M a).card/(n:ℝ)) ≤
        min ((low U M a).card/(n:ℝ)) ((low U M a).card/(n:ℝ)+1/2-(a:ℝ)/n) from min_le_left ..) nn.le
    rw [mul_min_of_nonneg _ _ nn.le,mul_sub,mul_add,mul_div_cancel₀ _ nn.ne',
      mul_div_cancel₀ _ nn.ne',show (n:ℝ)*(1/2)=d by linarith] at q
    exact q
  · intro a b ab bn
    have t := cut a b ab bn
    have y : (a:ℝ)/n+(b:ℝ)/n ≤ 1+(low U M b).card/(n:ℝ)+
        (low U T a ∩ low U M a).card/(n:ℝ) + (low U T a \ low U M b).card/(n:ℝ) := by
      have tr : (a:ℝ)+b ≤ n + (low U M b).card + (low U T a ∩ low U M a).card +
          (low U T a \ low U M b).card := by exact_mod_cast t
      field_simp
      linarith only [tr]
    have r := p a (ab.le.trans bn)
    have v := edge (by positivity) (by positivity) r.1 (p b bn).1 r.2.2
      (by positivity) (gap np ab bn p) y
    have w := mul_le_mul_of_nonneg_left v nn.le
    simp only [mul_add,mul_div_cancel₀ _ nn.ne',show (n:ℝ)*(1/2)=d by linarith] at w
    exact w
  · intro a an
    have l := (cubic (show (0:ℝ) ≤ (a:ℝ)/n by positivity)).trans
      (add_le_add (p a an).2.1 le_rfl)
    have z := mul_le_mul_of_nonneg_left l nn.le
    rw [mul_add,mul_div_cancel₀ _ nn.ne',mul_div_cancel₀ _ nn.ne',
      show (n:ℝ)*(1/2)=d by linarith] at z
    exact_mod_cast z
end RankSlots
open Finset
namespace RankSlots
set_option maxHeartbeats 1000000
variable {α : Type} [DecidableEq α] {U : Finset α} {n d : ℕ} {M T : α → ℕ}

lemma need (hn : U.card=n) (np : 0<n) (half : n=2*d)
    (h : Two U n d M T) : Cuts U n M T := by
  obtain ⟨Y,Z,y,z,p,q⟩ := h
  intro a b ab bn
  let S := (U.filter (fun x => M x ≤ Y x)) ∩ low U Y b
  let D := (U.filter (fun x => max (Y x) (T x) ≤ Z x)) ∩ low U Z a
  have r : d+b ≤ n+S.card := by
    have i := card_union_add_card_inter (U.filter (fun x => M x ≤ Y x)) (low U Y b)
    have j := card_le_card (union_subset (filter_subset (fun x => M x ≤ Y x) U) (sub U Y b))
    rw [y b bn] at i
    unfold Success at p
    unfold S
    omega
  have s : d+a ≤ n+D.card := by
    have i := card_union_add_card_inter (U.filter (fun x => max (Y x) (T x) ≤ Z x)) (low U Z a)
    have j := card_le_card (union_subset (filter_subset (fun x => max (Y x) (T x) ≤ Z x) U) (sub U Z a))
    rw [z a (ab.le.trans bn)] at i
    unfold Success at q
    dsimp only at q
    unfold D
    omega
  have inc : S ∪ D ⊆ low U M b ∪ (low U T a \ low U M b) := by
    intro x hx
    rcases mem_union.mp hx with v|v
    · obtain ⟨e,f⟩ := mem_inter.mp v
      exact mem_union_left _ (mem.mpr ⟨(mem.mp f).1,
        lt_of_le_of_lt (mem_filter.mp e).2 (mem.mp f).2⟩)
    by_cases u : x ∈ low U M b
    · exact mem_union_left _ u
    obtain ⟨e,f⟩ := mem_inter.mp v
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem.mpr ⟨(mem.mp f).1,
      lt_of_le_of_lt (max_le_iff.mp (mem_filter.mp e).2).2 (mem.mp f).2⟩,u⟩)
  have sm : S ∩ D ⊆ low U T a ∩ low U M a := by
    intro x hx
    obtain ⟨e,f⟩ := mem_inter.mp hx
    have k := (mem_filter.mp (mem_inter.mp e).1).2
    have l := max_le_iff.mp (mem_filter.mp (mem_inter.mp f).1).2
    have w := mem.mp (mem_inter.mp f).2
    exact mem_inter.mpr ⟨mem.mpr ⟨w.1,lt_of_le_of_lt l.2 w.2⟩,
      mem.mpr ⟨w.1,lt_of_le_of_lt (k.trans l.1) w.2⟩⟩
  have h₁ := (card_le_card inc).trans (card_union_le ..)
  have h₂ := card_le_card sm
  have h₃ := card_union_add_card_inter S D
  omega

lemma overlap (np : 0<n) (p : Powers U n M T 6) : Cuts U n M T := by
  intro a b ab bn
  have t := p a (ab.le.trans bn)
  have h := share (by positivity) (by positivity) t.1 (p b bn).1 t.2.2
    (by positivity) (gap np ab bn p)
  have v := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  simp only [mul_add,mul_one,mul_div_cancel₀ _ (show (n:ℝ)≠0 by positivity)] at v
  exact_mod_cast v

lemma relax (np : 0<n) (p : Powers U n M T 6) : Powers U n M T 7 := by
  intro a an
  obtain ⟨x,y,z⟩ := p a an
  refine ⟨x,y,le_trans ?_ z⟩
  have l : (a:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast an)
  rw [show 7=6+1 by rfl,pow_succ]
  exact mul_le_of_le_one_right (by positivity) l
end RankSlots

open RankSlots

theorem condorcet_rank_two_reply_iff {α : Type} [DecidableEq α]
    (U : Finset α) (n d : ℕ) (hn : U.card=n) (np : 0<n) (half : n=2*d)
    (M T : α → ℕ) (mt : ∀ x ∈ U, M x < n) (tt : ∀ x ∈ U, T x < n)
    (p : RankSlots.Powers U n M T 7) :
    RankSlots.Two U n d M T ↔ RankSlots.Cuts U n M T := by
  exact ⟨RankSlots.need hn np half,RankSlots.enough hn np half mt tt p⟩
