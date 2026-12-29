import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteTilingOfFourLinkRepair
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bipartite_two_contact_reduction

Topic: graphs   Node: efe1609e4fec

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425, two-row transfers with a pinned rectangle. See the session 5 campaign note.

Fix dimensions m,n. In each column of a half-true Boolean matrix match opposite entries vertically by an involution and orient each match from true to false. Pin both matches on a given alternating rectangle. Discrepancy is the number of oriented matches on each ordered row pair minus the reverse count. Suppose the discrepancy equals the signed sum of the arrows of a directed square a→b→c→d→a on rows, allowing repeated vertices. Repair means that every such input can reach zero discrepancy by a finite sequence of exchanges of partners of two matches in one column, preserving the pins and keeping the sum of positive discrepancies at most six after each exchange. Then repair is equivalent to its restriction to the following inputs. For contact tests write +1 for true, −1 for false, and 0 at each of the four pinned entries. A contact at b is a column where a and c have different values in this convention and either an unpinned a→b or an unpinned b→c occurs. Require a contact at b and a contact at d, using c→d or d→a for the latter. The two columns need not be specified in advance.
-/

namespace LinkSquare.Flow
open Finset DistantSwitch
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {r s : Fin m → Fin n → Fin m}
  {i k a b c d : Fin m} {p q : Fin n}

def box (a b c d u v : Fin m) : ℤ :=
  edge a b u v + edge c d u v - edge a d u v - edge c b u v

def Form (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) (a b c d : Fin m) :=
  ∀ u v, gap A r u v = box a b c d u v

def Step (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n) (B : ℕ)
    (r s : Fin m → Fin n → Fin m) :=
  (∃ u v t, A u t ≠ A v t ∧ s = patchColumn r u v t) ∧
    s i p = k ∧ s i q = k ∧ cost A s ≤ B

def State (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (r : Fin m → Fin n → Fin m) := Vertical A r ∧ r i p = k ∧ r i q = k

def wt (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n) (a : Fin m) (t : Fin n) : ℤ :=
  if (t = p ∨ t = q) ∧ (a = i ∨ a = k) then 0 else sign (A a t)

def Contact (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (r : Fin m → Fin n → Fin m) (a b c : Fin m) :=
  ∃ t, wt A i k p q a t ≠ wt A i k p q c t ∧
    ((wt A i k p q a t = 1 ∧ r a t = b) ∨ (wt A i k p q c t = -1 ∧ r c t = b))

lemma box_cost (h : Form A r a b c d) : cost A r ≤ 4 := by
  let e (x y u v : Fin m) : ℕ := if u = x ∧ v = y then 1 else 0
  have one (x y : Fin m) : ∑ u, ∑ v, e x y u v = 1 := by
    simp [e,ite_and]
  have le (u v : Fin m) : (gap A r u v).toNat ≤
      e a b u v + e c d u v + e d a u v + e b c u v := by
    have mul (x y : Fin m) : unit u x * unit v y = (e x y u v : ℤ) := by
      by_cases hx : u = x <;> by_cases hy : v = y <;> simp [unit,e,hx,hy]
    rw [h]
    simp only [box,edge,mul]
    omega
  unfold cost
  refine le_trans (sum_le_sum (fun u _ => sum_le_sum (fun v _ => le u v))) ?_
  simp only [sum_add_distrib,one]
  decide

lemma wt_gap (z : State A i k p q r) (h : Alt A i k p q) (u v : Fin m) :
    ∑ t, wt A i k p q u t * unit v (r u t) = gap A r u v := by
  have pq := h.ne.2.1
  by_cases hu : u = i ∨ u = k
  · have eq : line A r u v p = -line A r u v q := by
      have x : r k p = i := by rw [← z.2.1, (z.1 i p).1]
      have y : r k q = i := by rw [← z.2.2, (z.1 i q).1]
      rcases hu with rfl|rfl
      · simp only [line,z.2.1,z.2.2,sign_ne h.2.2,neg_mul]
      · simp only [line,x,y,sign_ne h.1.symm,sign_ne h.2.1.symm,sign_ne h.2.2,neg_mul,neg_neg]
    have eq' (t : Fin n) : wt A i k p q u t * unit v (r u t) =
        line A r u v t - (if t = p then line A r u v p else 0) -
          (if t = q then line A r u v q else 0) := by
      by_cases tp : t = p
      · subst t
        simp [wt,hu,pq]
      by_cases tq : t = q
      · subst t
        simp [wt,hu,pq.symm]
      simp [wt,line,tp,tq]
    simp_rw [eq']
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true,gap]
    omega
  · simp [wt,hu,gap,line]

lemma box_rev (h : Form A r a b c d) : Form A r c d a b := by
  intro u v
  rw [h]
  unfold box
  ring

lemma box_zero (h : Form A r a b c d) (e : a = c ∨ b = d) : ∀ u v, gap A r u v = 0 := by
  intro u v
  rw [h]
  unfold box
  rcases e with rfl|rfl <;> ring

lemma box_out (h : Form A r a b c d) (ac : a ≠ c) (v : Fin m) :
    gap A r a v - gap A r c v = 2 * (unit v b - unit v d) -
      (unit a b - unit a d - (unit c b - unit c d)) * (unit v a - unit v c) := by
  rw [h,h]
  simp only [box,edge,show unit a a = 1 by simp [unit],show unit c c = 1 by simp [unit],
    show unit a c = 0 by simp [unit,ac],show unit c a = 0 by simp [unit,ac.symm]]
  ring

lemma wt_same {t : Fin n} (e : wt A i k p q a t = wt A i k p q c t)
    (ne : wt A i k p q a t ≠ 0) : A a t = A c t := by
  unfold wt sign at e ne
  split_ifs at e ne <;> grind

lemma move (z : State A i k p q r) (f : Form A r a b c d) {t : Fin n}
    (e : wt A i k p q a t = wt A i k p q c t) (ne : wt A i k p q a t ≠ 0)
    {y : Fin m} (go : (A a t = true ∧ r a t = b ∧ r c t = y) ∨
      (A a t = false ∧ r c t = b ∧ r a t = y)) :
    ∃ s, State A i k p q s ∧ Step A i k p q 4 r s ∧ Form A s a y c d ∧
      ∀ u v, v ≠ t → s u v = r u v := by
  have same := wt_same e ne
  have diff : A a t ≠ A (r c t) t := by rw [same]; exact (z.1 c t).2.symm
  let g := patchColumn r a (r c t) t
  have f' : Form A g a y c d := by
    intro u v
    dsimp [g]
    rw [delta z.1 diff, f, (z.1 c t).1]
    rcases go with ⟨ef,hb,hy⟩|⟨ef,hb,hy⟩ <;>
      simp only [hb,hy,ef,sign,if_true,Bool.false_eq_true,if_false,box] <;> ring
  have pin' (j : Fin n) (jt : j = p ∨ j = q) (hj : r i j = k) : g i j = k := by
    by_cases et : j = t
    · subst j
      have nc : wt A i k p q c t ≠ 0 := by rwa [← e]
      have ha : a ≠ i ∧ a ≠ k := by unfold wt at ne; split at ne <;> grind
      have hc : c ≠ i ∧ c ≠ k := by unfold wt at nc; split at nc <;> grind
      have r1 := (z.1 a t).1
      have r2 := (z.1 c t).1
      simp only [g,patchColumn,if_true,r2]
      split_ifs <;> grind
    · simp [g,patchColumn,et,hj]
  have pp := pin' p (.inl rfl) z.2.1
  have qq := pin' q (.inr rfl) z.2.2
  exact ⟨g,⟨vertical_change z.1 diff,pp,qq⟩,⟨⟨a,_,t,diff,rfl⟩,pp,qq,box_cost f'⟩,f',
    fun u v nv => by simp [g,patchColumn,nv]⟩

def Ready (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (r : Fin m → Fin n → Fin m) (a b c d : Fin m) (R : Finset (Fin m)) : Prop :=
  b ∈ R ∧ ∀ x ∈ R, ∃ s, State A i k p q s ∧ Relation.ReflTransGen (Step A i k p q 4) r s ∧
    Form A s a x c d ∧ ∀ u t, s u t ≠ r u t →
      wt A i k p q a t = wt A i k p q c t ∧ r a t ∈ R ∧ r c t ∈ R

lemma maximize (z : State A i k p q r) (f : Form A r a b c d) :
    ∃ R, Ready A i k p q r a b c d R ∧ ∀ t,
      wt A i k p q a t = wt A i k p q c t → wt A i k p q a t ≠ 0 →
      ((A a t = true → r a t ∈ R → r c t ∈ R) ∧
       (A a t = false → r c t ∈ R → r a t ∈ R)) := by
  classical
  let U := univ.filter (Ready A i k p q r a b c d)
  have init : ({b} : Finset (Fin m)) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨r,z,.refl,f,fun _ _ ne => False.elim (ne rfl)⟩
  obtain ⟨R,hr,mx⟩ := exists_max_image U card ⟨_,init⟩
  have rd := (mem_filter.mp hr).2
  refine ⟨R,rd,?_⟩
  intro t eq ne
  have grow (x y : Fin m) (hx : x ∈ R)
      (go : (A a t = true ∧ r a t = x ∧ r c t = y) ∨
        (A a t = false ∧ r c t = x ∧ r a t = y)) : y ∈ R := by
    by_contra hy
    obtain ⟨s,zs,rs,fs,hs⟩ := rd.2 x hx
    have untouched (u : Fin m) : s u t = r u t := by
      by_contra hu
      have h := hs u t hu
      grind
    obtain ⟨g,zg,st,fg,hg⟩ := move (y := y) zs fs eq ne (by simp_rw [untouched]; exact go)
    have ins : insert y R ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem rd.1,?_⟩
      intro w hw
      rcases mem_insert.mp hw with ew|hw
      · subst w
        refine ⟨g,zg,rs.tail st,fg,?_⟩
        intro u v h
        by_cases vt : v = t
        · subst v
          exact ⟨eq,by grind,by grind⟩
        rw [hg u v vt] at h
        obtain ⟨e,h1,h2⟩ := hs u v h
        exact ⟨e,mem_insert_of_mem h1,mem_insert_of_mem h2⟩
      · obtain ⟨g',zg',rg',fg',hg'⟩ := rd.2 w hw
        refine ⟨g',zg',rg',fg',?_⟩
        intro u v h
        obtain ⟨e,h1,h2⟩ := hg' u v h
        exact ⟨e,mem_insert_of_mem h1,mem_insert_of_mem h2⟩
    have bad := mx _ ins
    rw [card_insert_of_notMem hy] at bad
    omega
  exact ⟨fun ht hx => grow _ _ hx (.inl ⟨ht,rfl,rfl⟩),
    fun ht hx => grow _ _ hx (.inr ⟨ht,rfl,rfl⟩)⟩

lemma cut_pos (f : Form A r a b c d) (bad : ¬ ∀ u v, gap A r u v = 0)
    {R : Finset (Fin m)} (hb : b ∈ R) (hd : d ∉ R) :
    0 < ∑ v ∈ R, (gap A r a v - gap A r c v) := by
  have ac : a ≠ c := fun h => bad (box_zero f (.inl h))
  have b1 : ¬ (a = b ∧ c = d) := by
    rintro ⟨rfl,rfl⟩
    apply bad
    intro u v
    rw [f]
    unfold box edge
    ring
  have b2 : ¬ (a = d ∧ c = b) := by
    rintro ⟨rfl,rfl⟩
    apply bad
    intro u v
    rw [f]
    unfold box edge
    ring
  have bnd : -1 ≤ unit a b - unit a d - (unit c b - unit c d) ∧
      unit a b - unit a d - (unit c b - unit c d) ≤ 1 := by
    unfold unit
    split_ifs <;> grind
  have su (x : Fin m) : ∑ v ∈ R, unit v x = if x ∈ R then 1 else 0 := by simp [unit]
  simp_rw [box_out f ac]
  simp only [sum_sub_distrib,← mul_sum,su,if_pos hb,if_neg hd]
  split_ifs <;> norm_num <;> omega

lemma cut_hit (z : State A i k p q r) (h : Alt A i k p q) {R : Finset (Fin m)}
    (pos : 0 < ∑ v ∈ R, (gap A r a v - gap A r c v)) :
    ∃ t, 0 < wt A i k p q a t * (if r a t ∈ R then 1 else 0) -
      wt A i k p q c t * (if r c t ∈ R then 1 else 0) := by
  have proj (x : Fin m) : ∑ v ∈ R, gap A r x v =
      ∑ t, wt A i k p q x t * (if r x t ∈ R then 1 else 0) := by
    simp_rw [← wt_gap z h]
    rw [sum_comm]
    simp [unit]
  rw [sum_sub_distrib,proj,proj,← sum_sub_distrib] at pos
  by_contra! bad
  exact (not_le.mpr pos) (sum_nonpos (fun t _ => bad t))

lemma mixed_hit {R : Finset (Fin m)} {t : Fin n}
    (closed : wt A i k p q a t = wt A i k p q c t → wt A i k p q a t ≠ 0 →
      ((A a t = true → r a t ∈ R → r c t ∈ R) ∧
       (A a t = false → r c t ∈ R → r a t ∈ R)))
    (hit : 0 < wt A i k p q a t * (if r a t ∈ R then 1 else 0) -
      wt A i k p q c t * (if r c t ∈ R then 1 else 0)) :
    wt A i k p q a t ≠ wt A i k p q c t ∧
      ((wt A i k p q a t = 1 ∧ r a t ∈ R) ∨ (wt A i k p q c t = -1 ∧ r c t ∈ R)) := by
  have range (x : Fin m) : wt A i k p q x t = 0 ∨
      (wt A i k p q x t = 1 ∧ A x t = true) ∨ (wt A i k p q x t = -1 ∧ A x t = false) := by
    unfold wt sign
    split_ifs <;> grind
  have ra := range a
  have rc := range c
  by_cases ha : r a t ∈ R <;> by_cases hc : r c t ∈ R <;>
    simp only [ha,hc,if_true,if_false,mul_one,mul_zero] at hit <;> grind

lemma first_contact (z : State A i k p q r) (h : Alt A i k p q)
    (f : Form A r a b c d) :
    ∃ s, State A i k p q s ∧ Relation.ReflTransGen (Step A i k p q 4) r s ∧
      (∀ u t, wt A i k p q a t ≠ wt A i k p q c t → s u t = r u t) ∧
      ((∀ u v, gap A s u v = 0) ∨ ∃ x, Form A s a x c d ∧ Contact A i k p q s a x c) := by
  by_cases solved : ∀ u v, gap A r u v = 0
  · exact ⟨r,z,.refl,fun _ _ _ => rfl,.inl solved⟩
  obtain ⟨R,rd,cl⟩ := maximize z f
  have reach (x : Fin m) (hx : x ∈ R) :
      ∃ s, State A i k p q s ∧ Relation.ReflTransGen (Step A i k p q 4) r s ∧
        (∀ u t, wt A i k p q a t ≠ wt A i k p q c t → s u t = r u t) ∧ Form A s a x c d := by
    obtain ⟨s,zs,rs,fs,hs⟩ := rd.2 x hx
    exact ⟨s,zs,rs,fun u t ne => Classical.byContradiction fun h1 => ne (hs u t h1).1,fs⟩
  by_cases hd : d ∈ R
  · obtain ⟨s,zs,rs,keep,fs⟩ := reach d hd
    exact ⟨s,zs,rs,keep,.inl (box_zero fs (.inr rfl))⟩
  obtain ⟨t,hit⟩ := cut_hit z h (cut_pos f solved rd.1 hd)
  obtain ⟨ne,hh⟩ := mixed_hit (cl t) hit
  rcases hh with ⟨wt1,ha⟩|⟨wt2,hc⟩
  · obtain ⟨s,zs,rs,keep,fs⟩ := reach _ ha
    exact ⟨s,zs,rs,keep,.inr ⟨_,fs,t,ne,.inl ⟨wt1,keep _ _ ne⟩⟩⟩
  · obtain ⟨s,zs,rs,keep,fs⟩ := reach _ hc
    exact ⟨s,zs,rs,keep,.inr ⟨_,fs,t,ne,.inr ⟨wt2,keep _ _ ne⟩⟩⟩

lemma both (z : State A i k p q r) (h : Alt A i k p q) (f : Form A r a b c d) :
    ∃ s, State A i k p q s ∧ Relation.ReflTransGen (Step A i k p q 4) r s ∧
      ((∀ u v, gap A s u v = 0) ∨ ∃ x y, Form A s a x c y ∧
        Contact A i k p q s a x c ∧ Contact A i k p q s c y a) := by
  obtain ⟨s,zs,rs,_,zero|⟨x,fs,t,ne,ht⟩⟩ := first_contact z h f
  · exact ⟨s,zs,rs,.inl zero⟩
  obtain ⟨g,zg,sg,keep,zero|⟨y,fg,hy⟩⟩ := first_contact zs h (box_rev fs)
  · exact ⟨g,zg,rs.trans sg,.inl zero⟩
  refine ⟨g,zg,rs.trans sg,.inr ⟨x,y,box_rev fg,⟨t,ne,?_⟩,hy⟩⟩
  rwa [keep a t ne.symm,keep c t ne.symm]

def ContactRepair (m n : ℕ) : Prop :=
  ∀ A : Fin m → Fin n → Bool, Regular A → ∀ i k p q, Alt A i k p q →
    ∀ r, State A i k p q r → ∀ a b c d, Form A r a b c d →
      Contact A i k p q r a b c → Contact A i k p q r c d a →
        ∃ s, Relation.ReflTransGen (Step A i k p q 6) r s ∧ (∀ u v, gap A s u v = 0)

lemma weaken (h : Relation.ReflTransGen (Step A i k p q 4) r s) :
    Relation.ReflTransGen (Step A i k p q 6) r s := by
  induction h with
  | refl => exact .refl
  | tail _ st ih =>
    obtain ⟨e,pp,qq,le⟩ := st
    exact ih.tail ⟨e,pp,qq,le.trans (by decide)⟩

lemma to_form (sq : Square A r) : ∃ a b c d, Form A r a b c d := by
  obtain ⟨a,b,c,d,l,rfl|rfl,h⟩ := sq
  · exact ⟨a,b,c,d,fun u v => by rw [h,one_mul]; rfl⟩
  · refine ⟨a,d,c,b,fun u v => ?_⟩
    rw [h]
    unfold box
    ring

end LinkSquare.Flow

open LinkSquare LinkSquare.Flow in
theorem bipartite_two_contact_reduction {m n : ℕ} :
    Repair m n ↔ ContactRepair m n := by
  constructor
  · intro rep A reg i k p q alt r z a b c d f _ _
    apply rep A reg i k p q alt r z.1 z.2.1 z.2.2
    exact ⟨a,b,c,d,1,.inl rfl,fun u v => by rw [one_mul]; exact f u v⟩
  intro rep A reg i k p q alt r vr pp qq sq
  obtain ⟨a,b,c,d,f⟩ := to_form sq
  obtain ⟨s,zs,rs,zero|⟨x,y,fs,hx,hy⟩⟩ := both ⟨vr,pp,qq⟩ alt f
  · exact ⟨s,weaken rs,zero⟩
  obtain ⟨g,sg,zero⟩ := rep A reg i k p q alt s zs a x c y fs hx hy
  exact ⟨g,(weaken rs).trans sg,zero⟩
