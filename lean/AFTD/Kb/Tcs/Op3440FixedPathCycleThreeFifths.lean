import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# op3440_fixed_path_cycle_three_fifths

Topic: graphs   Node: 95f5eeadc80a

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Adapts the type (0,0) exchange for two cycles of arXiv:2508.17438, Lemma 3.2, to a longest cycle and a path longest for prescribed endpoints, with an explicit triple count.

Let k be a natural number at least 2. In a finite simple k-connected graph, let P be a simple path with at least k vertices and of maximum length between its own prescribed endpoints. Let C be a longest simple cycle, maximizing length over all base vertices. Write t for the number of vertices common to P and C and r for max(k−t,0). Then r (r−(t+1)) (r−2(t+1)) ≤ 6 (t+1)² t (t−1) (t−2), with every subtraction truncated at zero.
-/

namespace OP3440.Grid
open Finset
def fall (n : ℕ) := n * (n - 1) * (n - 2)

variable {ι : Type*} [DecidableEq ι]

def triples (s : Finset ι) : Finset (ι × ι × ι) :=
  (s ×ˢ s ×ˢ s).filter fun e => e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

lemma card_triples (s : Finset ι) : (triples s).card = fall s.card := by
  have h : (triples s).card =
      ∑ x ∈ s, ∑ y ∈ s.erase x, ((s.erase x).erase y).card := by
    unfold triples
    rw [card_filter,sum_product]
    refine sum_congr rfl ?_
    intro x hx
    have he : s.erase x = s.filter fun z => z ≠ x := by ext; simp [and_comm]
    rw [sum_product,he,sum_filter]
    refine sum_congr rfl ?_
    intro y hy
    by_cases hn : y = x
    · simp [hn]
    rw [if_pos hn]
    have he : ((s.filter fun z => z ≠ x).erase y) =
        s.filter fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      ext z
      simp only [mem_erase,mem_filter]
      grind
    rw [he,card_filter]
  rw [h]
  have eq (x) (hx : x ∈ s) :
      (∑ y ∈ s.erase x, ((s.erase x).erase y).card) = (s.card - 1) * (s.card - 2) := by
    calc
      _ = ∑ _y ∈ s.erase x, (s.card - 2) := sum_congr rfl (fun y hy => by
        rw [card_erase_of_mem hy,card_erase_of_mem hx,Nat.sub_sub])
      _ = _ := by simp [card_erase_of_mem hx]
  rw [sum_congr rfl eq]
  simp [fall,mul_assoc]

def orient (a b c : ℕ) : Fin 6 :=
  if a < b then if b < c then 0 else if a < c then 1 else 2
  else if a < c then 3 else if b < c then 4 else 5

lemma orient_inj {a b c d e f : ℕ}
    (h : orient a b c = orient d e f) :
    (a < b ↔ d < e) ∧ (a < c ↔ d < f) ∧ (b < c ↔ e < f) := by
  unfold orient at h
  split_ifs at h <;> first | contradiction | omega

variable {J : Type*} [Fintype J] [Fintype ι]

def Forbidden (N : J → Finset ι) (X Y : J → ι → ℕ) : Prop :=
  ∀ j l, j ≠ l → ∀ a ∈ N j, a ∈ N l → ∀ b ∈ N j, b ∈ N l → a ≠ b →
    (X j a < X l a ↔ X j b < X l b) → (Y j a < Y j b ↔ Y l a < Y l b) → False

lemma bound_cols {N : J → Finset ι} {X Y : J → ι → ℕ}
    (h : Forbidden N X Y) (e : ι × ι × ι) :
    #{j | e ∈ triples (N j)} ≤ 6 := by
  classical
  obtain ⟨a,b,c⟩ := e
  let f := fun j => orient (Y j a) (Y j b) (Y j c)
  have hi : Set.InjOn f ↑(univ.filter fun j => (a,b,c) ∈ triples (N j)) := by
    intro j hj l hl he
    simp only [mem_coe,mem_filter,mem_univ,triples,mem_product,true_and] at hj hl
    obtain ⟨⟨ha,hb,hc⟩,hab,hac,hbc⟩ := hj
    obtain ⟨⟨ha',hb',hc'⟩,-⟩ := hl
    obtain ⟨e1,e2,e3⟩ := orient_inj he
    by_contra hn
    have t1 := fun ht => h j l hn _ ha ha' _ hb hb' hab ht e1
    have t2 := fun ht => h j l hn _ ha ha' _ hc hc' hac ht e2
    have t3 := fun ht => h j l hn _ hb hb' _ hc hc' hbc ht e3
    tauto
  rw [← card_image_of_injOn hi]
  simpa using card_le_univ (image f (univ.filter fun j => (a,b,c) ∈ triples (N j)))

lemma by_triples {N : J → Finset ι} {X Y : J → ι → ℕ}
    (h : Forbidden N X Y) :
    ∑ j, fall (N j).card ≤ 6 * fall (Fintype.card ι) := by
  classical
  let T := triples (univ : Finset ι)
  have he : ∀ j, T.filter (fun e => e ∈ triples (N j)) = triples (N j) := by
    intro j
    ext e
    simp only [T,triples,mem_filter,mem_product,mem_univ]
    tauto
  calc
    _ = ∑ j, ∑ e ∈ T, if e ∈ triples (N j) then 1 else 0 :=
      sum_congr rfl (fun j _ => by rw [← card_filter,he,card_triples])
    _ = ∑ e ∈ T, #{j | e ∈ triples (N j)} := by
      rw [sum_comm]
      exact sum_congr rfl (fun e _ => (card_filter _ _).symm)
    _ ≤ ∑ _e ∈ T, 6 := sum_le_sum (fun e _ => bound_cols h e)
    _ = _ := by simp [T,card_triples,mul_comm]
end OP3440.Grid

namespace OP3440.Grid
open Finset

lemma fall_cast (d : ℕ) : (fall d : ℤ) = d * (d - 1 : ℤ) * (d - 2 : ℤ) := by
  by_cases h : d < 2
  · interval_cases d <;> norm_num [fall]
  unfold fall
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  simp

lemma tangent (d : ℕ) (s n : ℤ) (hn : 0 ≤ n) (hs : 2 * n ≤ s) :
    s * (s-n) * (s-2*n) + (3*s^2 - 6*s*n + 2*n^2) * (n*d - s) ≤
      n^3 * (fall d : ℤ) := by
  rw [fall_cast]
  have h : 0 ≤ (n*d-s)^2 * (n*d+2*s-3*n) :=
    mul_nonneg (sq_nonneg _) (by linarith [mul_nonneg hn (Int.natCast_nonneg d)])
  linarith only [h]

lemma fall_average {J : Type*} [Fintype J] (d : J → ℕ) {n s : ℕ}
    (hn : Fintype.card J = n) (he : ∑ j, d j = s) :
    s * (s - n) * (s - 2*n) ≤ n^2 * ∑ j, fall (d j) := by
  by_cases hs : s ≤ 2*n
  · rw [Nat.sub_eq_zero_of_le hs,mul_zero]
    exact Nat.zero_le _
  have hpos : 0 < n := by
    by_contra! hz
    have ht : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    simp at he
    omega
  have hsum : (∑ j, (d j : ℤ)) = s := by exact_mod_cast he
  have h := sum_le_sum (s := (univ : Finset J)) (fun j _ =>
    tangent (d j) (s : ℤ) (n : ℤ) (by omega) (by omega))
  have hz : ∑ j, ((n : ℤ)*d j - s) = 0 := by
    rw [sum_sub_distrib,← mul_sum,hsum,sum_const,card_univ,hn,nsmul_eq_mul,sub_self]
  rw [sum_add_distrib,sum_const,card_univ,hn,nsmul_eq_mul,← mul_sum,hz,
    mul_zero,add_zero,← mul_sum] at h
  have h1 : (s : ℤ) * (s - n : ℤ) * (s - 2*n : ℤ) ≤
      (n : ℤ)^2 * (∑ j, (fall (d j) : ℤ)) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < n by omega)
    linarith only [h]
  exact_mod_cast (show ((s * (s - n) * (s - 2*n) : ℕ) : ℤ) ≤
      ((n^2 * ∑ j, fall (d j) : ℕ) : ℤ) by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    exact h1)

lemma grid_bound {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    {N : J → Finset I} {X Y : J → I → ℕ}
    (h : Forbidden N X Y) {m n s : ℕ}
    (hm : Fintype.card I = m) (hn : Fintype.card J = n) (he : ∑ j, (N j).card = s) :
    s * (s - n) * (s - 2*n) ≤ 6*n^2*m*(m-1)*(m-2) := by
  have h1 := fall_average (fun j => (N j).card) hn he
  have h2 := by_triples h
  rw [hm] at h2
  refine h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq ?_)
  unfold fall
  ring
end OP3440.Grid

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {i j : ℕ}

def pos (P : G.Walk a b) (x : V) := P.support.idxOf x

lemma idx (hx : x ∈ P.support) (hy : y ∈ P.support) (he : pos P x = pos P y) : x = y :=
  (P.getVert_support_idxOf hx).symm.trans
    ((congrArg P.getVert he).trans (P.getVert_support_idxOf hy))

lemma pos_prefix (l : G.Walk a x) (r : G.Walk x b) (h : l.IsPath) :
    pos (l.append r) x = l.length := by
  unfold pos
  rw [← length_takeUntil _ (support_subset_support_append_left l r l.end_mem_support),
    takeUntil_append_of_mem_left _ _ l.end_mem_support,take_end h]

lemma pos_first (P : G.Walk a b) : pos P a = 0 := by
  simpa using pos_prefix (.nil : G.Walk a a) P IsPath.nil

lemma pos_last (h : P.IsPath) : pos P b = P.length := by
  simpa using pos_prefix P .nil h

lemma pos_middle {l : G.Walk a x} {m : G.Walk x y} {r : G.Walk y b}
    (h : ((l.append m).append r).IsPath) :
    pos ((l.append m).append r) x + m.length = pos ((l.append m).append r) y := by
  rw [pos_prefix _ _ h.of_append_left,length_append,← append_assoc,
    pos_prefix l _ h.of_append_left.of_append_left]

lemma ordered (h : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (he : pos P x ≤ pos P y) :
    ∃ (l : G.Walk a x) (m : G.Walk x y) (r : G.Walk y b), P = (l.append m).append r := by
  by_cases hn : x = y
  · subst y
    obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hx
    exact ⟨l,.nil,r,by rw [append_nil]⟩
  rcases order_paths hx hy with h0|⟨l,m,r,rfl⟩
  · exact h0
  have hl := pos_middle h
  exact (hn (idx hx hy (by omega))).elim

def Slice (P : G.Walk a b) (m : G.Walk x y) : Prop :=
  m.IsPath ∧ pos P x + m.length = pos P y ∧
    ∀ z ∈ m.support, z ∈ P.support ∧ pos P x ≤ pos P z ∧ pos P z ≤ pos P y

lemma slice (h : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (he : pos P x ≤ pos P y) : ∃ m : G.Walk x y, Slice P m := by
  obtain ⟨l,m,r,rfl⟩ := ordered h hx hy he
  refine ⟨m,h.of_append_left.of_append_right,pos_middle h,?_⟩
  intro z hz
  obtain ⟨f,g,rfl⟩ := mem_support_iff_exists_append.mp hz
  refine ⟨support_subset_support_append_left _ _
    (support_subset_support_append_right _ _ hz),?_⟩
  rw [append_assoc] at h ⊢
  have h1 := pos_middle h
  rw [← append_assoc (l.append f)] at h ⊢ h1
  have h2 := pos_middle h
  omega

def Site (P : G.Walk a b) (S : Finset V) (i : ℕ) (x : V) : Prop :=
  ∃ hx : x ∈ P.support, x ∉ S ∧ (marks P S x hx).card = i

lemma Site.mem (h : Site P S i x) : x ∈ P.support := h.choose
lemma Site.out (h : Site P S i x) : x ∉ S := h.choose_spec.1
lemma Site.eq (h : Site P S i x) (hx : x ∈ P.support) : (marks P S x hx).card = i :=
  h.choose_spec.2
lemma Site.in_zone (h : Site P S i x) : x ∈ zone P S i := h.eq h.mem ▸ rank_zone h.mem S

lemma mono (h : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (he : pos P x ≤ pos P y) (S : Finset V) : marks P S x hx ⊆ marks P S y hy := by
  by_cases hn : x = y
  · subst y
    exact Finset.Subset.refl _
  obtain ⟨l,m,r,rfl⟩ := ordered h hx hy he
  exact (marks_order h hn S hx hy).1.trans (Finset.erase_subset _ _)

lemma Site.before (hx : Site P S i x) (hy : Site P S j y) (h : P.IsPath) (hij : i < j) :
    pos P x < pos P y := by
  by_contra! hn
  have hh := Finset.card_le_card (mono h hy.mem hx.mem hn S)
  rw [hx.eq,hy.eq] at hh
  omega

lemma Site.between (hx : Site P S i x) (hy : Site P S i y) (h : P.IsPath)
    (hz : z ∈ P.support) (hl : pos P x ≤ pos P z) (hr : pos P z ≤ pos P y) :
    Site P S i z := by
  have h1 := mono h hx.mem hz hl S
  have h2 := mono h hz hy.mem hr S
  have heq : marks P S x hx.mem = marks P S z hz :=
    Finset.eq_of_subset_of_card_le h1 ((Finset.card_le_card h2).trans_eq
      ((hy.eq _).trans (hx.eq _).symm))
  refine ⟨hz,?_,heq ▸ hx.eq _⟩
  intro hs
  have hn : x ≠ z := fun e => hx.out (e.symm ▸ hs)
  obtain ⟨l,m,r,rfl⟩ := ordered h hx.mem hz hl
  exact (Finset.notMem_erase _ _) ((marks_order h hn S hx.mem hz).1
    (heq.symm ▸ rank_mem hz hs))
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {i j : ℕ}

def Shortcut (P : G.Walk a b) (m : G.Walk x y) : Prop :=
  m.IsPath ∧ ∀ v ∈ m.support, v ∈ P.support → v = x ∨ v = y

lemma Shortcut.rev {m : G.Walk x y} (h : Shortcut P m) : Shortcut P m.reverse :=
  ⟨h.1.reverse,fun v hv hw => (h.2 v (by simpa using hv) hw).symm⟩

lemma turn (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ P.support) (hw : w ∈ P.support)
    (hxy : pos P x < pos P y) (hyz : pos P y < pos P z) (hzw : pos P z < pos P w)
    {L : G.Walk x z} {M : G.Walk y w}
    (hL : Shortcut P L) (hM : Shortcut P M) (hd : L.support.Disjoint M.support) :
    L.length + M.length ≤ (pos P y - pos P x) + (pos P w - pos P z) := by
  obtain ⟨l,h1,h2,h3⟩ := slice h P.start_mem_support hx (by rw [pos_first]; omega)
  obtain ⟨m,g1,g2,g3⟩ := slice h hy hz hyz.le
  obtain ⟨r,k1,k2,k3⟩ := slice h hw P.end_mem_support (by
    rw [pos_last h]
    rw [pos,← length_takeUntil _ hw]
    exact length_takeUntil_le_length _ _)
  have hl : (l.append L).IsPath := by
    apply join h1 hL.1
    intro v hv hv'
    obtain ⟨hv0,-,hle⟩ := h3 v hv
    rcases hL.2 v hv' hv0 with he|rfl
    · exact he
    · omega
  have hmid : ((l.append L).append m.reverse).IsPath := by
    apply join hl g1.reverse
    intro v hv hv'
    rw [support_reverse,List.mem_reverse] at hv'
    obtain ⟨hv0,hge,hle⟩ := g3 v hv'
    rcases (mem_support_append_iff _ _).mp hv with hv|hv
    · have := (h3 v hv).2.2
      omega
    rcases hL.2 v hv hv0 with rfl|he
    · omega
    · exact he
  have hright : (((l.append L).append m.reverse).append M).IsPath := by
    apply join hmid hM.1
    intro v hv hv'
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    rcases hv with (hv|hv)|hv
    · obtain ⟨hv0,-,hle⟩ := h3 v hv
      rcases hM.2 v hv' hv0 with rfl|rfl <;> omega
    · exact (hd hv hv').elim
    · obtain ⟨hv0,-,hle⟩ := g3 v hv
      rcases hM.2 v hv' hv0 with he|rfl
      · exact he
      · omega
  have hall : ((((l.append L).append m.reverse).append M).append r).IsPath := by
    apply join hright k1
    intro v hv hv'
    obtain ⟨hv0,hge,-⟩ := k3 v hv'
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    rcases hv with ((hv|hv)|hv)|hv
    · have := (h3 v hv).2.2
      omega
    · rcases hL.2 v hv hv0 with rfl|rfl <;> omega
    · have := (g3 v hv).2.2
      omega
    · rcases hM.2 v hv hv0 with rfl|he
      · omega
      · exact he
  have := hm _ hall
  simp only [length_append,length_reverse] at this
  rw [pos_first] at h2
  rw [pos_last h] at k2
  omega

def dist (P : G.Walk a b) (x y : V) := (pos P x - pos P y) + (pos P y - pos P x)

lemma dist_comm (P : G.Walk a b) (x y : V) : dist P x y = dist P y x := Nat.add_comm _ _

lemma turn_sorted (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hx : Site P S i x) (hy : Site P S i y) (hz : Site P S j z) (hw : Site P S j w)
    (hij : i ≠ j) (hxy : pos P x < pos P y) (hzw : pos P z < pos P w)
    {L : G.Walk x z} {M : G.Walk y w}
    (hL : Shortcut P L) (hM : Shortcut P M) (hd : L.support.Disjoint M.support) :
    L.length + M.length ≤ dist P x y + dist P z w := by
  unfold dist
  rcases hij.lt_or_gt with hl|hl
  · have := turn h hm hx.mem hy.mem hz.mem hw.mem hxy (hy.before hz h hl) hzw hL hM hd
    omega
  · have hh := turn h hm hz.mem hw.mem hx.mem hy.mem hzw (hw.before hx h hl) hxy
      hL.rev hM.rev (by simpa using hd)
    rw [length_reverse,length_reverse] at hh
    omega

end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {i j k l : ℕ}

lemma site_segment (h : P.IsPath) (hx : Site P S i x) (hy : Site P S i y) :
    ∃ m : G.Walk x y, m.IsPath ∧ m.length = dist P x y ∧
      ∀ v ∈ m.support, Site P S i v := by
  rcases le_total (pos P x) (pos P y) with hxy|hyx
  · obtain ⟨m,hm,he,hv⟩ := slice h hx.mem hy.mem hxy
    refine ⟨m,hm,by unfold dist; omega,?_⟩
    intro v hw
    obtain ⟨h0,h1,h2⟩ := hv _ hw
    exact hx.between hy h h0 h1 h2
  · obtain ⟨m,hm,he,hv⟩ := slice h hy.mem hx.mem hyx
    refine ⟨m.reverse,hm.reverse,by rw [length_reverse]; unfold dist; omega,?_⟩
    intro v hw
    obtain ⟨h0,h1,h2⟩ := hv v (by simpa using hw)
    exact hy.between hx h h0 h1 h2

structure Bridge (P : G.Walk a b) (R : G.Walk c d) (S : Finset V) (i j : ℕ) where
  x : V
  y : V
  p : G.Walk x y
  left : Site P S i x
  right : Site R S j y
  clean : Clean P R p

def Bridge.flip (e : Bridge P R S i j) : Bridge R P S j i :=
  ⟨e.y,e.x,e.p.reverse,e.right,e.left,e.clean.rev⟩

lemma Bridge.end_site (e : Bridge P R S i j) {v : V} (hv : v ∈ e.p.support)
    (h : Site R S l v) : j = l := by
  obtain rfl := e.clean.2.2 _ hv h.mem
  exact (e.right.eq e.right.mem).symm.trans (h.eq h.mem)

lemma Bridge.ne (e : Bridge P R S i j) (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) :
    e.x ≠ e.y := fun he => e.left.out (hs _ e.left.mem (he.symm ▸ e.right.mem))

lemma connect (g : R.IsPath) (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (e : Bridge P R S i k) (f : Bridge P R S j k)
    (hd : e.p.support.Disjoint f.p.support) :
    ∃ L : G.Walk e.x f.x, Shortcut P L ∧ dist R e.y f.y < L.length ∧
      ∀ v ∈ L.support, v ∈ e.p.support ∨ v ∈ f.p.support ∨ Site R S k v := by
  obtain ⟨m,hm,he,hv⟩ := site_segment g e.right f.right
  have h1 := join e.clean.1 hm (fun v hu hw => e.clean.2.2 v hu (hv _ hw).mem)
  have h2 : ((e.p.append m).append f.p.reverse).IsPath := by
    apply join h1 f.clean.1.reverse
    intro v hu hw
    rw [support_reverse,List.mem_reverse] at hw
    rcases (mem_support_append_iff _ _).mp hu with hu|hu
    · exact (hd hu hw).elim
    exact f.clean.2.2 v hw (hv _ hu).mem
  have h3 : ∀ v ∈ ((e.p.append m).append f.p.reverse).support,
      v ∈ e.p.support ∨ v ∈ f.p.support ∨ Site R S k v := by
    intro v ht
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at ht
    exact ht.elim (fun h => h.elim Or.inl (fun hw => .inr (.inr (hv _ hw))))
      (fun hw => .inr (.inl hw))
  refine ⟨_,⟨h2,?_⟩,?_,h3⟩
  · intro v ht hw
    rcases h3 v ht with h|h|h
    · exact .inl (e.clean.2.1 _ h hw)
    · exact .inr (f.clean.2.1 _ h hw)
    · exact (h.out (hs _ hw h.mem)).elim
  · have hn : e.p.length ≠ 0 := fun h => e.ne hs (eq_of_length_eq_zero (p := e.p) h)
    rw [length_append,length_append,length_reverse]
    omega

lemma cross (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (A : Bridge P R S i k) (B : Bridge P R S i l)
    (C : Bridge P R S j k) (D : Bridge P R S j l)
    (hi : i ≠ j) (hk : k ≠ l)
    (hab : A.p.support.Disjoint B.p.support) (hac : A.p.support.Disjoint C.p.support)
    (had : A.p.support.Disjoint D.p.support) (hbc : B.p.support.Disjoint C.p.support)
    (hbd : B.p.support.Disjoint D.p.support) (hcd : C.p.support.Disjoint D.p.support)
    (he : pos P A.x < pos P B.x ↔ pos P C.x < pos P D.x) :
    dist R A.y C.y + dist R B.y D.y < dist P A.x B.x + dist P C.x D.x := by
  obtain ⟨L,hL,hl,h1⟩ := connect g hs A C hac
  obtain ⟨M,hM,hm',h2⟩ := connect g hs B D hbd
  have hd : L.support.Disjoint M.support := by
    intro v hv hw
    rcases h1 _ hv with ha|hc|h0 <;> rcases h2 _ hw with hb|hd|h4
    · exact hab ha hb
    · exact had ha hd
    · exact hk (A.end_site ha h4)
    · exact hbc hb hc
    · exact hcd hc hd
    · exact hk (C.end_site hc h4)
    · exact hk (B.end_site hb h0).symm
    · exact hk (D.end_site hd h0).symm
    · exact hk ((h0.eq h0.mem).symm.trans (h4.eq h4.mem))
  rcases lt_or_ge (pos P A.x) (pos P B.x) with h0|h0
  · exact (Nat.add_lt_add hl hm').trans_le
      (turn_sorted h hm A.left B.left C.left D.left hi h0 (he.mp h0) hL hM hd)
  have hne : pos P A.x ≠ pos P B.x := by
    intro he
    have he' := idx A.left.mem B.left.mem he
    exact hab A.p.start_mem_support (he'.symm ▸ B.p.start_mem_support)
  have hne' : pos P C.x ≠ pos P D.x := by
    intro he
    have he' := idx C.left.mem D.left.mem he
    exact hcd C.p.start_mem_support (he'.symm ▸ D.p.start_mem_support)
  have hh := turn_sorted h hm B.left A.left D.left C.left hi (by omega) (by omega) hM hL hd.symm
  rw [dist_comm P B.x,dist_comm P D.x] at hh
  omega

lemma no_rectangle (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (A : Bridge P R S i k) (B : Bridge P R S i l)
    (C : Bridge P R S j k) (D : Bridge P R S j l)
    (hi : i ≠ j) (hk : k ≠ l)
    (hab : A.p.support.Disjoint B.p.support) (hac : A.p.support.Disjoint C.p.support)
    (had : A.p.support.Disjoint D.p.support) (hbc : B.p.support.Disjoint C.p.support)
    (hbd : B.p.support.Disjoint D.p.support) (hcd : C.p.support.Disjoint D.p.support)
    (he : pos P A.x < pos P B.x ↔ pos P C.x < pos P D.x)
    (hf : pos R A.y < pos R C.y ↔ pos R B.y < pos R D.y) : False := by
  have h1 := cross h hm g hs A B C D hi hk hab hac had hbc hbd hcd he
  have h2 := cross g gm h (fun v a b => hs v b a) A.flip C.flip B.flip D.flip hk hi
    (by simpa [Bridge.flip] using hac) (by simpa [Bridge.flip] using hab)
    (by simpa [Bridge.flip] using had) (by simpa [Bridge.flip] using hbc.symm)
    (by simpa [Bridge.flip] using hcd) (by simpa [Bridge.flip] using hbd) hf
  exact h1.asymm h2
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V} {a b c d : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {i j k l m n s : ℕ}

def Bridge.relabel (e : Bridge P R S i j) (hi : i = k) (hj : j = l) : Bridge P R S k l :=
  ⟨e.x,e.y,e.p,hi ▸ e.left,hj ▸ e.right,e.clean⟩

lemma table_bound (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (row : Fin s → Fin m) (col : Fin s → Fin n)
    (e : ∀ u, Bridge P R S ((row u).val+1) (col u).val)
    (hd : ∀ u v, u ≠ v → (e u).p.support.Disjoint (e v).p.support) :
    s * (s - n) * (s - 2*n) ≤ 6*n^2*m*(m-1)*(m-2) := by
  classical
  let T := fun j => univ.filter fun u => col u = j
  let N := fun j => (T j).image row
  have hinj (j) : Set.InjOn row ↑(T j) := by
    intro u hu v hv he
    have hc := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    by_contra hn
    exact no_two h hm g gm hs (e u).left.in_zone (he.symm ▸ (e v).left.in_zone)
      (e u).right.in_zone (hc.symm ▸ (e v).right.in_zone)
      (e u).clean (e v).clean (hd _ _ hn) ((e u).ne hs)
  have hcard : ∑ j, (N j).card = s := by
    calc
      _ = ∑ j, ∑ u, if col u = j then 1 else 0 := by
        refine sum_congr rfl ?_
        intro j _
        rw [← card_filter]
        exact card_image_of_injOn (hinj j)
      _ = s := by rw [sum_comm]; simp
  have hex : ∀ j, ∀ i ∈ N j, ∃ u, row u = i ∧ col u = j := by
    intro j i hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hi
    exact ⟨_,he,(mem_filter.mp hu).2⟩
  choose f hf using hex
  let A := fun j i (hi : i ∈ N j) =>
    (e (f j i hi)).relabel (congrArg (fun r : Fin m => r.val+1) (hf j i hi).1)
      (congrArg Fin.val (hf j i hi).2)
  let X := fun j i => if hi : i ∈ N j then pos P (A j i hi).x else 0
  let Y := fun j i => if hi : i ∈ N j then pos R (A j i hi).y else 0
  have sep : ∀ j i hi l a ha, i ≠ a ∨ j ≠ l →
      (A j i hi).p.support.Disjoint (A l a ha).p.support := by
    intro j i hi l a ha hn
    apply hd
    intro he
    have h1 := (hf j i hi).1.symm.trans ((congrArg row he).trans (hf l a ha).1)
    have h2 := (hf j i hi).2.symm.trans ((congrArg col he).trans (hf l a ha).2)
    exact hn.elim (fun h => h h1) (fun h => h h2)
  refine Grid.grid_bound (N := N) (X := X) (Y := Y) ?_ (Fintype.card_fin m)
    (Fintype.card_fin n) hcard
  intro j l hj u hu hu' v hv hv' hn he hq
  simp only [X,Y,dif_pos hu,dif_pos hu',dif_pos hv,dif_pos hv'] at he hq
  exact no_rectangle h hm g gm hs (A j u hu) (A l u hu') (A j v hv) (A l v hv')
    (fun he => hn (Fin.ext (Nat.add_right_cancel he))) (fun h => hj (Fin.ext h))
    (sep _ _ _ _ _ _ (.inr hj)) (sep _ _ _ _ _ _ (.inl hn))
    (sep _ _ _ _ _ _ (.inl hn)) (sep _ _ _ _ _ _ (.inl hn))
    (sep _ _ _ _ _ _ (.inl hn)) (sep _ _ _ _ _ _ (.inr hj)) he hq
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c d : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {k : ℕ}

lemma link_family (hG : simple_graph_is_k_connected G k)
    (hp : k ≤ P.support.toFinset.card) (hr : k ≤ R.support.toFinset.card)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) :
    ∃ (x y : Fin (k - S.card) → V) (q : ∀ i, G.Walk (x i) (y i)),
      (∀ i, x i ∈ P.support ∧ y i ∈ R.support ∧ x i ∉ S ∧ y i ∉ S ∧ Clean P R (q i)) ∧
      ∀ i j, i ≠ j → (q i).support.Disjoint (q j).support := by
  let A := {x | x ∈ P.support}
  let B := {x | x ∈ R.support}
  have hl : ∀ D : Finset V, D.card < k-S.card → ∃ x ∈ A, ∃ y ∈ B, ∃ p : G.Walk x y,
      ∀ v ∈ p.support, v ∈ (S : Set V)ᶜ ∧ v ∉ D := by
    intro D hD
    have hn : (D ∪ S).card < k := by have := Finset.card_union_le D S; omega
    have exist : ∀ l : List V, k ≤ l.toFinset.card → ∃ x ∈ l, x ∉ D ∪ S := by
      intro l hl
      by_contra! h
      have : l.toFinset ⊆ D ∪ S := fun v hv => h v (List.mem_toFinset.mp hv)
      exact hn.not_ge (hl.trans (Finset.card_le_card this))
    obtain ⟨x,hx,hx'⟩ := exist _ hp
    obtain ⟨y,hy,hy'⟩ := exist _ hr
    obtain ⟨p,h⟩ := within_cut hG hn x hx' y hy'
    exact ⟨x,hx,y,hy,p,fun v hv =>
      ⟨fun h0 => h _ hv (Finset.mem_union_right _ h0), fun h0 => h _ hv (Finset.mem_union_left _ h0)⟩⟩
  obtain ⟨f,g,p,hm,hd⟩ := disjoint_paths_avoiding_small_cuts G _ _ _ _ hl
  have hex : ∀ i, ∃ x ∈ A, ∃ y ∈ B, ∃ q : G.Walk x y, q.support ⊆ (p i).support ∧ Clean P R q := by
    intro i
    obtain ⟨hx,hy,-,ht⟩ := hm i
    obtain ⟨x,hu,y,hv,q,hq,hq',-,h1,h2⟩ := time_to_hit (p := p i) hx hy
      (fun v hv h0 h1 => ht v hv (hs _ h0 h1))
    exact ⟨x,hu,y,hv,q,hq,hq',h1,h2⟩
  choose x hx y hy q hq using hex
  exact ⟨x,y,q,fun i => ⟨hx i,hy i,
    (hm i).2.2.2 _ ((hq i).1 (q i).start_mem_support),
    (hm i).2.2.2 _ ((hq i).1 (q i).end_mem_support),(hq i).2⟩,
    fun i j hn _ hu hv => hd i j hn ((hq i).1 hu) ((hq j).1 hv)⟩

lemma collect (hG : simple_graph_is_k_connected G k)
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hp : k ≤ P.support.toFinset.card) (hr : k ≤ R.support.toFinset.card)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) (ha : a ∈ S) :
    let m := S.card
    let s := k - m
    s * (s - (m+1)) * (s - 2*(m+1)) ≤ 6*(m+1)^2*m*(m-1)*(m-2) := by
  obtain ⟨x,y,p,hp,hd⟩ := link_family hG hp hr hs
  have hpos (i) : 1 ≤ (marks P S (x i) (hp i).1).card := by
    have hh := rank_mem P.start_mem_support ha
    have hle : pos P a ≤ pos P (x i) := by rw [pos_first]; omega
    exact Finset.card_pos.mpr ⟨a,mono h P.start_mem_support (hp i).1 hle S hh⟩
  let row : Fin (k - S.card) → Fin S.card := fun i =>
    ⟨(marks P S (x i) (hp i).1).card - 1,by
      have := hpos i
      have := rank_bound (hp i).1 S
      omega⟩
  let col : Fin (k - S.card) → Fin (S.card+1) := fun i =>
    ⟨(marks R S (y i) (hp i).2.1).card,Nat.lt_succ_of_le (rank_bound _ _)⟩
  have hrow (i) : Site P S ((row i).val+1) (x i) :=
    ⟨(hp i).1,(hp i).2.2.1,(Nat.sub_add_cancel (hpos i)).symm⟩
  have hcol (i) : Site R S (col i).val (y i) :=
    ⟨(hp i).2.1,(hp i).2.2.2.1,rfl⟩
  exact table_bound h hm g gm hs row col
    (fun i => ⟨_,_,p i,hrow i,hcol i,(hp i).2.2.2.2⟩) hd

end OP3440.Rect

theorem op3440_fixed_path_cycle_three_fifths {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ D : G.Walk u v, D.IsPath → D.length ≤ P.length)
    (hp : k ≤ P.length + 1)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    let t := {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard
    let r := k - t
    r * (r - (t+1)) * (r - 2*(t+1)) ≤ 6*(t+1)^2*t*(t-1)*(t-2) := by
  classical
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hs]
  have hl := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have hp' : k ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hP.support_nodup,SimpleGraph.Walk.length_support]
    exact hp
  have hc' : k ≤ C.support.toFinset.card := by
    have he : C.support.toFinset = C.dropLast.support.toFinset := by
      ext x
      simp only [List.mem_toFinset,OP3440.mem_dl hC]
    rw [he,List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,
      SimpleGraph.Walk.length_support,SimpleGraph.Walk.length_dropLast_add_one hC.not_nil]
    omega
  have ht := OP3440.not_empty hk hG hp' hc' hP hPmax hC hCmax (by omega) hs

  obtain ⟨z,hz⟩ := Finset.card_pos.mp ht
  have hzc := ((hs z).mp hz).2
  let Q := C.rotate z hzc
  have hq : Q.IsCycle := hC.rotate hzc
  have eq : Q.length = C.length := SimpleGraph.Walk.length_rotate _ _ _
  have hmem : ∀ v, v ∈ Q.dropLast.support ↔ v ∈ C.support := fun v =>
    (OP3440.mem_dl hq v).trans (SimpleGraph.Walk.mem_support_rotate_iff _ _ _)
  have hql : k ≤ Q.dropLast.support.toFinset.card := by
    have he : Q.dropLast.support.toFinset = C.support.toFinset := by ext v; simp [hmem]
    rw [he]
    exact hc'
  have hm := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hq.not_nil)
    (SimpleGraph.Walk.length_dropLast_add_one hq.not_nil) (by omega)
    (fun x D hd => (hCmax x D hd).trans_eq eq.symm)
  dsimp only
  rw [heq]
  exact OP3440.Rect.collect hG hq.isPath_dropLast hm hP hPmax hql hp'
    (fun v ha hb => (hs v).mpr ⟨hb,(hmem _).mp ha⟩) hz
