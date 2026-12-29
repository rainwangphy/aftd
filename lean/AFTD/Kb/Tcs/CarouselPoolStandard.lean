import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_pool_standard

Topic: combinatorics   Node: aeb28a962d9b

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

Under the same equality conditions, every regular m-set together with the light outsiders forms the canonical carousel at its order. Its vertices admit a ranking from zero with earlier vertices beating later ones exactly at equal rank parity.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X Y U : Finset V}
  {a b c e u v z : V} {m : ℕ}

def alt (i j : ℕ) : ℤ := if i % 2 = j % 2 then 1 else -1

structure Rank (U : Finset V) (f : V → ℕ) : Prop where
  image : U.image f = range U.card

structure StdAt (S : V → V → ℤ) (U : Finset V) (f : V → ℕ) : Prop extends Rank U f where
  edge : ∀ i ∈ U, ∀ j ∈ U, f i < f j → S i j = alt (f i) (f j)

def Std (S : V → V → ℤ) (U : Finset V) : Prop := ∃ f, StdAt S U f

variable {f : V → ℕ}

omit [DecidableEq V]

theorem Rank.inj (r : Rank U f) {i j : V} (hi : i ∈ U) (hj : j ∈ U) (he : f i = f j) :
    i = j := by
  have h : Set.InjOn f (U : Set V) := card_image_iff.mp (by rw [r.image,card_range])
  exact h hi hj he

theorem Rank.lt (r : Rank U f) {i : V} (hi : i ∈ U) : f i < U.card := by
  apply mem_range.mp
  rw [← r.image]
  exact mem_image_of_mem _ hi

theorem Rank.atIdx (r : Rank U f) (k : ℕ) (hk : k < U.card) : ∃ i ∈ U, f i = k :=
  mem_image.mp (by rw [r.image]; exact mem_range.mpr hk)

theorem Rank.ne (r : Rank U f) {i j : V} (hi : i ∈ U) (hj : j ∈ U)
    (hne : i ≠ j) : f i ≠ f j := fun e => hne (r.inj hi hj e)

theorem Clean.sub (h : Clean S U) (hx : X ⊆ U) : Clean S X :=
  fun _ ha _ hb _ hc _ hd => h _ (hx ha) _ (hx hb) _ (hx hc) _ (hx hd)

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U : Finset V} {a b c e u v z : V} {m : ℕ}

def Same (S : V → V → ℤ) (U : Finset V) (a b : V) : Prop :=
  ∀ i ∈ U, i ≠ a → i ≠ b → S i b = S i a

structure Twin (S : V → V → ℤ) (U : Finset V) (a b : V) : Prop where
  l : a ∈ U
  r : b ∈ U
  win : S a b = 1
  same : Same S U a b

omit [Fintype V] in
theorem Reg.apart (hr : Reg S X) (hs : Skew S) (ha : a ∈ X) (hb : b ∈ X)
    (ne : a ≠ b) (he : Same S X a b) : False := by
  have card : b ∈ X.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have h : d S ((X.erase a).erase b) b = d S ((X.erase a).erase b) a := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ib,hi⟩ := mem_erase.mp hi
    obtain ⟨ia,hi⟩ := mem_erase.mp hi
    exact he i hi ia ib
  rw [d_erase S card,d_erase S card,d_erase S ha,d_erase S ha,hr b hb,hr a ha,
    hs.diag,hs.diag,hs.skew b a] at h
  rcases hs.unit a b ne with t|t <;> omega

theorem On.left (hx : On S m U X) (hs : Skew S) (t : Twin S U a b) (ha : a ∈ X) :
    Dup S X a b := by
  have bo : b ∉ X := fun hb => hx.2.1.apart hs ha hb (hs.ne t.win)
    (fun _ hy => t.same _ (hx.sub hy))
  exact ⟨ha,bo,fun _ hy hya => t.same _ (hx.sub hy) hya (ne_of_mem_of_not_mem hy bo)⟩

theorem On.right (hx : On S m U X) (hs : Skew S) (t : Twin S U a b) (hb : b ∈ X) :
    Dup S X b a := by
  have ao : a ∉ X := fun ha => (hx.left hs t ha).2.1 hb
  exact ⟨hb,ao,fun _ hy hyb => (t.same _ (hx.sub hy) (ne_of_mem_of_not_mem hy ao) hyb).symm⟩

theorem Law.lower (h : Law S m) (hx : On S m U X) (hu : Dup S X a u) (hp : S a u = 1)
    (hd : ∀ z ∈ U, z ≠ a → z ≠ u → S u z ≤ S a z) : H S X = 1 ∧ H S (changeAt X a u) = -1 := by
  let Y := changeAt X a u
  have hy : On S m U Y := hx.change h hu
  have one (z : V) :
      (if a = z then (1:ℤ) else 0) + (if u = z then 1 else 0) ≤
        Int.sign (d S X z) - Int.sign (d S Y z) := by
    by_cases za : z = a
    · subst z
      have x := hx.2.1 a hu.1
      have y := hu.rev.delta h.s hy.2.1
      change d S Y a = S u a at y
      rw [h.s.skew u a,hp] at y
      rw [x,y,if_pos rfl,if_neg (h.s.ne hp).symm]; decide
    by_cases zu : z = u
    · subst z
      rw [hu.delta h.s hx.2.1,hp,hy.2.1 u hu.rev.1,if_neg (h.s.ne hp),if_pos rfl]; decide
    rw [if_neg (Ne.symm za),if_neg (Ne.symm zu)]
    have ox := sign_cases (d S X z)
    have oy := sign_cases (d S Y z)
    by_cases hz : z ∈ U
    · have e : d S Y z = d S X z + S u z - S a z := d_change S hu.1 hu.2.1 z
      have := hd z hz za zu
      omega
    have hh : heav (d S Y z) = heav (d S X z) := h.fix hx.1 hx.2.1 hu z
    have outside : z ∉ pool S X := by rw [hx.2.2]; exact hz
    have nn : heav (d S X z) ≠ 0 := by simpa [pool] using outside
    have p := heav_spec (d S X z)
    have q := heav_spec (d S Y z)
    omega
  have tot := sum_le_sum (s := univ) fun z _ => one z
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at tot
  change (1:ℤ) + 1 ≤ H S X - H S Y at tot
  have sx := abs_le.mp (h.sharp hx.1 hx.2.1)
  have sy := abs_le.mp (h.sharp hy.1 hy.2.1)
  change _ ∧ H S Y = -1
  omega

theorem Law.high_left (h : Law S m) (hx : On S m U X) (t : Twin S U a b) (ha : a ∈ X) :
    H S X = 1 := by
  refine (h.lower hx (hx.left h.s t ha) t.win ?_).1
  intro i hi ia ib
  rw [h.s.skew b i,h.s.skew a i,t.same i hi ia ib]

theorem Law.low_right (h : Law S m) (hx : On S m U X) (t : Twin S U a b) (hb : b ∈ X) :
    H S X = -1 := by
  have hu := hx.right h.s t hb
  have hy := hx.change h hu
  have eq := h.lower hy hu.rev t.win (by
    intro i hi ia ib
    rw [h.s.skew b i,h.s.skew a i,t.same i hi ia ib])
  rw [change_back hu.1 hu.2.1] at eq
  exact eq.2

theorem Law.forced (h : Law S m) (hx : On S m U X) (p : Twin S U a b)
    (q : Twin S U c e) (hb : b ∈ X) : Dup S X b c := by
  have ban (Y : Finset V) (hy : On S m U Y) (by' : b ∈ Y) (cy : c ∈ Y) : False := by
    have low := h.low_right hy p by'
    have high := h.high_left hy q cy
    omega
  obtain ⟨i,hi⟩ := hx.root h q.l (ban X hx hb)
  by_cases eq : b = i
  · subst i; exact hi
  exact (ban _ (hx.change h hi) (mem_insert_of_mem (mem_erase.mpr ⟨eq,hb⟩)) hi.rev.1).elim

theorem Law.separate (h : Law S m) (hx : On S m U X) (p : Twin S U a b)
    (q : Twin S U c e) : S b c = -1 := by
  obtain ⟨Y,hy,by'⟩ := h.hit hx p.r
  have du := h.forced hy p q by'
  have bc := ne_of_mem_of_not_mem du.1 du.2.1
  rcases h.s.unit b c bc with t|t
  · have le (z : V) (hz : z ∈ U) (zb : z ≠ b) (zc : z ≠ c) : S c z ≤ S b z := by
      have cmp {Z : Finset V} (hz' : On S m U Z) (bz : b ∈ Z) (zz : z ∈ Z) :
          S c z ≤ S b z := by
        rw [h.s.skew c z,h.s.skew b z,(h.forced hz' p q bz).2.2 z zz zb]
      by_cases zy : z ∈ Y
      · exact cmp hy by' zy
      obtain ⟨i,hi⟩ := hy.root h hz zy
      by_cases bi : b = i
      · subst i
        rcases h.s.unit c z zc.symm with r|r
        · rw [h.trans hy.1 hy.2.1 (.inl rfl) (.inr du) (.inr hi) t r,r]
        rcases h.s.unit b z zb.symm with l|l <;> omega
      exact cmp (hy.change h hi) (mem_insert_of_mem (mem_erase.mpr ⟨bi,by'⟩)) hi.rev.1
    have lo := h.low_right hy p by'
    have hi := (h.lower hy du t le).1
    omega
  exact t

theorem Law.unique (h : Law S m) (hx : On S m U X) (p : Twin S U a b)
    (q : Twin S U c e) : a = c ∧ b = e := by
  have bc := h.separate hx p q
  have ea := h.separate hx q p
  have be : b = e := by
    by_contra ne
    have bn : b ≠ c := by intro f; rw [f,h.s.diag] at bc; omega
    have an : e ≠ a := by intro f; rw [f,h.s.diag] at ea; omega
    have pe := p.same e q.r an (Ne.symm ne)
    have qb := q.same b p.r bn ne
    rw [h.s.skew e b] at pe
    omega
  subst e
  refine ⟨?_,rfl⟩
  by_contra ne
  have qa := q.same a p.l ne (h.s.ne p.win)
  have pc := p.same c q.l (Ne.symm ne) (h.s.ne q.win)
  rw [h.s.skew c a] at pc
  have := p.win
  have := q.win
  omega

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X Y U : Finset V}
  {a b c e u v z : V} {m : ℕ} {f : V → ℕ}

theorem alt_rev (i j : ℕ) : alt i j = alt j i := by
  unfold alt
  split_ifs <;> omega

theorem alt_pair (i j : ℕ) : alt i (j+1) = -alt i j := by
  unfold alt
  split_ifs <;> omega

theorem alt_trans (i j k : ℕ) : alt i j * alt j k = alt i k := by
  unfold alt
  split_ifs <;> omega

theorem alt_abs (i j : ℕ) : |alt i j| = 1 := by
  unfold alt
  split <;> decide

theorem alt_shift (i j k : ℕ) : alt (i+k) (j+k) = alt i j := by
  unfold alt
  split_ifs <;> omega

omit [DecidableEq V] in
theorem StdAt.last (r : StdAt S U f) (hs : Skew S)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
    (q : Bad S a b c e) (ab : f a < f b) (bc : f b < f c) (be : f b < f e) : False := by
  have ordered (i j : V) (hi : i ∈ U) (hj : j ∈ U) (bi : f b < f i) (ij : f i < f j)
      (t : Bad S a b i j) : False := by
    apply t.fail
    have h : pf S a b i j = alt (f a) (f b) * alt (f i) (f j) := by
      rw [pf,r.edge a ha b hb ab,r.edge i hi j hj ij,r.edge a ha i hi (ab.trans bi),
        r.edge b hb j hj (bi.trans ij),r.edge a ha j hj (ab.trans (bi.trans ij)),
        r.edge b hb i hi bi, ← alt_trans (f a) (f i) (f j),← alt_trans (f b) (f i) (f j)]
      ring
    rw [h,abs_mul,alt_abs,alt_abs,one_mul]
  rcases lt_or_gt_of_ne (r.toRank.ne hc he q.ce) with l|l
  · exact ordered c e hc he bc l q
  exact ordered e c he hc be l (q.three hs)

omit [DecidableEq V] in
theorem StdAt.first (r : StdAt S U f) (hs : Skew S)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
    (q : Bad S a b c e) (ab : f a < f b) (ac : f a < f c) (ae : f a < f e) : False := by
  rcases lt_or_gt_of_ne (r.toRank.ne hb hc q.bc) with bc|cb
  · rcases lt_or_gt_of_ne (r.toRank.ne hb he q.be) with be|eb
    · exact r.last hs ha hb hc he q ab bc be
    exact r.last hs ha he hb hc ((q.three hs).two hs) ae eb (eb.trans bc)
  rcases lt_or_gt_of_ne (r.toRank.ne hc he q.ce) with ce|ec
  · exact r.last hs ha hc hb he (q.two hs) ac cb ce
  exact r.last hs ha he hb hc ((q.three hs).two hs) ae (ec.trans cb) ec

theorem Std.clean (r : Std S U) (hs : Skew S) : Clean S U := by
  obtain ⟨f,r⟩ := r
  intro a ha b hb c hc e he ab ac ae bc be ce
  by_contra t
  have q : Bad S a b c e := ⟨ab,ac,ae,bc,be,ce,t⟩
  have sub : four a b c e ⊆ U := by
    intro z hz
    simp only [four,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨x,hx,min⟩ := exists_min_image (four a b c e) f ⟨a,by simp [four]⟩
  obtain ⟨i,j,k,w,eq⟩ := q.front hs hx
  rw [← eq] at sub min
  have aux (z : V) (h : z ∈ four x i j k) (ht : x ≠ z) :=
    lt_of_le_of_ne (min z h) (r.toRank.ne (show x ∈ U from by rw [eq] at sub; exact sub hx)
      (sub h) ht)
  exact r.first hs (sub (by simp [four])) (sub (by simp [four]))
    (sub (by simp [four])) (sub (by simp [four])) w
    (aux i (by simp [four]) w.ab) (aux j (by simp [four]) w.ac) (aux k (by simp [four]) w.ae)

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X Y U : Finset V}
  {a b c e u v z : V} {m : ℕ} {f : V → ℕ} {s : V → ℤ}

structure Signed (S : V → V → ℤ) (U : Finset V) (f : V → ℕ) (s : V → ℤ) :
    Prop extends Rank U f where
  sign : ∀ i ∈ U, s i = 1 ∨ s i = -1
  val : ∀ i ∈ U, ∀ j ∈ U, f i < f j → S i j = s i * s j

omit [DecidableEq V] in
theorem Signed.twin (r : Signed S U f s) (hs : Skew S) (ha : a ∈ U) (hb : b ∈ U)
    (eq : f b = f a + 1) (same : s a = s b) : Twin S U a b := by
  have ab : f a < f b := by omega
  refine ⟨ha,hb,?_,?_⟩
  · rw [r.val _ ha _ hb ab,same]
    rcases r.sign b hb with l|l <;> rw [l] <;> decide
  intro i hi ia ib
  have ax := r.toRank.ne hi ha ia
  have bx := r.toRank.ne hi hb ib
  by_cases l : f i < f a
  · rw [r.val _ hi _ hb (l.trans ab),r.val _ hi _ ha l,same]
  rw [hs.skew i b,hs.skew i a,r.val _ hb _ hi (by omega),r.val _ ha _ hi (by omega),same]

omit [DecidableEq V] in
theorem Signed.stdAt (r : Signed S U f s)
    (h : ∀ a ∈ U, ∀ b ∈ U, f b = f a+1 → s a ≠ s b) : StdAt S U f := by
  refine ⟨r.toRank,?_⟩
  intro i hi j hj hij
  rw [r.val _ hi _ hj hij]
  have ind (n : ℕ) (le : f i ≤ n) :
      ∀ a ∈ U, f a = n → s i * s a = alt (f i) n := by
    induction n, le using Nat.le_induction with
    | base =>
      intro a ha eq
      have e := r.toRank.inj ha hi eq
      subst a
      rcases r.sign i hi with l|l <;> simp [l,alt]
    | succ k _ ih =>
      intro b hb eq
      obtain ⟨a,ha,ak⟩ := r.toRank.atIdx k (by have := r.toRank.lt hb; omega)
      have ne := h a ha b hb (by omega)
      have sn : s b = -s a := by
        have u := r.sign a ha
        have v := r.sign b hb
        omega
      rw [sn,mul_neg,ih a ha ak,alt_pair]
  exact ind _ hij.le j hj rfl

theorem Clean.start (c : Clean S U) (hs : Skew S) (ha : a ∈ U) :
    ∃ f s, Signed S U f s ∧ f a = 0 := by
  let s := fun i => if i = a then (1:ℤ) else S a i
  have sa : s a = 1 := if_pos rfl
  have row (i) (h : a ≠ i) : S a i = s i := (if_neg h.symm).symm
  have sign (i) : s i = 1 ∨ s i = -1 := by
    by_cases e : i = a
    · exact .inl (by rw [e,sa])
    rw [← row i (Ne.symm e)]
    exact hs.unit a i (Ne.symm e)
  obtain ⟨f,fi,edges⟩ := CrLine.through_source hs c ha s sa row sign
  have r : Rank U f := ⟨fi⟩
  refine ⟨f,s,⟨r,fun i _ => sign i,edges⟩,?_⟩
  by_contra e
  obtain ⟨i,hi,ix⟩ := r.atIdx 0 (card_pos.mpr ⟨a,ha⟩)
  have ne : a ≠ i := fun t => e ((congrArg f t).trans ix)
  have eq := edges i hi a ha (by omega)
  rw [hs.skew i a,row i ne,sa,mul_one] at eq
  rcases sign i with t|t <;> omega

def Single (S : V → V → ℤ) (U : Finset V) : Prop :=
  ∀ ⦃a b c e⦄, Twin S U a b → Twin S U c e → a = c ∧ b = e

theorem Clean.std (c : Clean S U) (hs : Skew S) (hu : U.Nonempty)
    (ht : Single S U) : Std S U := by
  obtain ⟨a,ha,h⟩ : ∃ a ∈ U, ∀ ⦃i j⦄, Twin S U i j → j = a := by
    by_cases p : ∃ i j, Twin S U i j
    · obtain ⟨i,j,t⟩ := p
      exact ⟨j,t.r,fun _ _ q => (ht q t).2⟩
    obtain ⟨a,ha⟩ := hu
    exact ⟨a,ha,fun i j t => (p ⟨i,j,t⟩).elim⟩
  obtain ⟨f,s,r,fa⟩ := c.start hs ha
  refine ⟨f,r.stdAt ?_⟩
  intro i hi j hj eq e
  have w := h (r.twin hs hi hj eq e)
  rw [w,fa] at eq
  omega

theorem Reg.stdAt (hr : Reg S U) (hs : Skew S) (r : Signed S U f s) : StdAt S U f := by
  apply r.stdAt
  intro i hi j hj eq same
  have t := r.twin hs hi hj eq same
  exact hr.apart hs hi hj (hs.ne t.win) t.same

theorem Reg.std (hr : Reg S U) (hs : Skew S) (hu : U.Nonempty) (cl : Clean S U) :
    Std S U := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨f,s,r,_⟩ := cl.start hs ha
  exact ⟨f,hr.stdAt hs r⟩

end Cr

theorem carousel_pool_standard {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
    {m : ℕ} (h : Cr.Law S m) (cl : ∀ X : Finset V, X.card = m → Cr.Reg S X → Cr.Clean S X)
    {X : Finset V} (hc : X.card = m) (hr : Cr.Reg S X) : Cr.Std S (Cr.pool S X) := by
  have y : Cr.On S m (Cr.pool S X) X := ⟨hc,hr,rfl⟩
  have xne : X.Nonempty := Finset.card_pos.mp (by have := h.big; omega)
  exact (h.clean cl y).std h.s (xne.mono hr.sub) (fun _ _ _ _ p q => h.unique y p q)
