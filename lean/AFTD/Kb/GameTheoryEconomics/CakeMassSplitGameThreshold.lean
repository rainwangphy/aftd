import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameClosed
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_mass_split_game_threshold

Topic: fair_division   Node: 52e5004da421

Provenance: helper lemma. step towards cake_cut_minimax_threshold

For every positive natural n, natural budget B, and cap C ≥ 1, the discrete mass split game cake_mass_split_game starting from the all-ones column has a rational minimax threshold v between 0 and 1 inclusive, with reduced denominator at most 2^(2^(nB+2)), such that for every nonnegative real ε, the game is won if and only if v ≤ ε.
-/

namespace CakeRational
noncomputable section
open CakeBack (Agrees Close)
abbrev Point := ℝ × ℝ

def grow (h : ℕ) := 8*h^2
def height : ℕ → ℕ
  | 0 => 1
  | k+1 => grow (height k)

lemma grow_ge (h : ℕ) : h ≤ grow h := by
  unfold grow
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) h]

lemma height_pos (k : ℕ) : 1 ≤ height k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (grow_ge _)

lemma height_bound (k : ℕ) : 2*height k ≤ 2 ^ (2 ^ (k+2) : ℕ) := by
  have aux : 8 * height k = 2 ^ (3 * 2 ^ k : ℕ) := by
    induction k with
    | zero => norm_num [height]
    | succ k ih =>
      rw [pow_succ (2:ℕ) k, ← mul_assoc, pow_mul, ← ih, height, grow]
      ring
  calc
    _ ≤ 8 * height k := by omega
    _ = _ := aux
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [pow_add, mul_comm (2^k)]; exact Nat.mul_le_mul_right _ (by decide))

def box (h : ℕ) := Set.Icc (-(h:ℤ)) (h:ℤ)

lemma box_mono {h k : ℕ} (h₁ : h ≤ k) : box h ⊆ box k := by
  intro a ha
  rcases ha with ⟨ha,hb⟩
  exact ⟨by omega,by omega⟩

lemma box_mix {h c : ℕ} {a b x y : ℤ}
    (ha : a ∈ box (4*h)) (hb : b ∈ box (4*h))
    (hx : x ∈ box (c*h)) (hy : y ∈ box (c*h)) :
    a*x + b*y ∈ box (c * grow h) := by
  change -(↑(c * grow h) : ℤ) ≤ _ ∧ _ ≤ _
  rw [← abs_le]
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul,abs_mul]
    _ ≤ ((↑(4*h) : ℤ) * ↑(c*h)) + ((↑(4*h) : ℤ) * ↑(c*h)) := by
      have h₁ := abs_le.mpr ha
      have h₂ := abs_le.mpr hb
      have h₃ := abs_le.mpr hx
      have h₄ := abs_le.mpr hy
      gcongr
    _ = _ := by simp [grow]; ring

structure Frame where
  forms : ℕ → Set Point
  fin : ∀ h, (forms h).Finite
  zero : ∀ h, 0 ∈ forms h
  mono : Monotone forms
  mix : ∀ {h x y a b}, x ∈ forms h → y ∈ forms h →
    a ∈ box (4*h) → b ∈ box (4*h) → a • x + b • y ∈ forms (grow h)

def join (F G : Frame) : Frame where
  forms h := Set.image2 (·+·) (F.forms h) (G.forms h)
  fin h := Set.Finite.image2 _ (F.fin h) (G.fin h)
  zero h := ⟨_,F.zero h,_,G.zero h,add_zero _⟩
  mono := by
    rintro h k hk _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,F.mono hk hx,_,G.mono hk hy,rfl⟩
  mix := by
    rintro h _ _ a b ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩ ha hb
    refine ⟨_,F.mix hx hu ha hb,_,G.mix hy hv ha hb,?_⟩
    rw [smul_add, smul_add]
    exact add_add_add_comm _ _ _ _

lemma join_left {F G : Frame} {h : ℕ} : F.forms h ⊆ (join F G).forms h :=
  fun x hx => ⟨x,hx,0,G.zero _,add_zero _⟩
lemma join_right {F G : Frame} {h : ℕ} : G.forms h ⊆ (join F G).forms h :=
  fun x hx => ⟨0,F.zero _,x,hx,zero_add _⟩

def scalar (p : Point) : Frame where
  forms h := (fun a : ℤ => a • p) '' box h
  fin _ := (Set.finite_Icc _ _).image _
  zero _ := ⟨0,⟨by simp,by simp⟩,zero_smul _ _⟩
  mono := by
    rintro h k hk _ ⟨a,ha,rfl⟩
    exact ⟨a,box_mono hk ha,rfl⟩
  mix := by
    rintro h _ _ a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ha hb
    have := box_mix (c := 1) ha hb (x := x) (y := y) (by simpa using hx) (by simpa using hy)
    exact ⟨_,by simpa using this,by simp only [add_smul,mul_smul]⟩

variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → Point

def vector (I : Finset (Fin n)) (u : Row n) (c : ℕ) : Frame where
  forms h := (fun a : Fin n → ℤ => ∑ i ∈ I, a i • u i) '' {a | ∀ i, a i ∈ box (c*h)}
  fin h := by
    have : (box (c*h)).Finite := Set.finite_Icc _ _
    letI := this.fintype
    apply Set.Finite.image
    apply (Set.finite_range (fun f : Fin n → box (c*h) => fun i => (f i).val)).subset
    intro a ha
    exact ⟨fun i => ⟨a i,ha i⟩,rfl⟩
  zero h := ⟨fun _ => 0,fun _ => ⟨by simp; positivity,by simp; positivity⟩,by simp⟩
  mono := by
    rintro h k hk _ ⟨a,ha,rfl⟩
    exact ⟨a,fun i => box_mono (Nat.mul_le_mul_left c hk) (ha i),rfl⟩
  mix := by
    rintro h _ _ a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ha hb
    refine ⟨fun i => a*x i + b*y i, fun i => box_mix ha hb (hx i) (hy i),?_⟩
    simp only [Finset.smul_sum,← Finset.sum_add_distrib,add_smul,mul_smul]

def ratios (F : Frame) (h : ℕ) : Set Point :=
  Set.image2 (fun k : ℤ => fun p : Point => (p.1/k,p.2/k))
    (Set.Icc 1 (↑(4*h) : ℤ)) (Set.image2 (·-·) (F.forms h) (F.forms h))

lemma ratios_fin (F : Frame) (h : ℕ) : (ratios F h).Finite :=
  Set.Finite.image2 _ (Set.finite_Icc _ _) (Set.Finite.image2 _ (F.fin h) (F.fin h))

lemma cross {p q r s : ℝ} {k l : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (p-q)/k ≤ (r-s)/l ↔ (l:ℝ)*p + k*s ≤ (k:ℝ)*r + l*q := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl' : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [div_le_div_iff₀ hk' hl']
  constructor <;> intro w <;> linarith only [w]

lemma ratios_agree {F : Frame} {h : ℕ} (e : Agrees (F.forms (grow h))) :
    Agrees (ratios F h) := by
  rintro _ ⟨k,⟨hk,ku⟩,_,⟨p,hp,q,hq,rfl⟩,rfl⟩ _ ⟨l,⟨hl,lu⟩,_,⟨r,hr,s,hs,rfl⟩,rfl⟩
  have bk : k ∈ box (4*h) := ⟨by omega,ku⟩
  have bl : l ∈ box (4*h) := ⟨by omega,lu⟩
  have g := e _ (F.mix hp hs bl bk) _ (F.mix hr hq bk bl)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, zsmul_eq_mul (α := ℝ)] at g
  simp only [Prod.fst_sub, Prod.snd_sub, cross hk hl]
  exact g

lemma ratio_mem {F : Frame} {h : ℕ} {p q : Point} {a b : ℤ}
    (hp : p ∈ F.forms h) (hq : q ∈ F.forms h)
    (ha : a ∈ box (2*h)) (hb : b ∈ box (2*h)) (lt : b < a) :
    ((p.1-q.1)/((a:ℝ)-b),(p.2-q.2)/((a:ℝ)-b)) ∈ ratios F h := by
  obtain ⟨h₁,h₂⟩ := ha
  obtain ⟨h₃,h₄⟩ := hb
  exact ⟨a-b,⟨by omega,by omega⟩,_,⟨p,hp,q,hq,rfl⟩,by simp⟩

lemma cmp_more (p q z : ℝ) {a b : ℤ} (lt : b < a) :
    p + (a:ℝ)*z ≤ q + b*z ↔ z ≤ (q-p)/((a:ℝ)-b) := by
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast lt))]
  constructor <;> intro w <;> linarith only [w]

lemma cmp_less (p q z : ℝ) {a b : ℤ} (lt : a < b) :
    p + (a:ℝ)*z ≤ q + b*z ↔ (p-q)/((b:ℝ)-a) ≤ z := by
  rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast lt))]
  constructor <;> intro w <;> linarith only [w]

def extForms (F : Frame) (h : ℕ) (z : Point) : Set Point :=
  Set.image2 (fun p : Point => fun a : ℤ => p + a • z) (F.forms h) (box (2*h))

lemma push {F : Frame} {h : ℕ} {z : Point}
    (e : Agrees (F.forms (grow h))) (cl : Close (ratios F h) z) :
    Agrees (extForms F h z) := by
  rintro _ ⟨p,hp,a,ha,rfl⟩ _ ⟨q,hq,b,hb,rfl⟩
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α := ℝ)]
  rcases lt_trichotomy a b with lt | rfl | gt
  · rw [cmp_less _ _ _ lt,cmp_less _ _ _ lt]
    exact (cl _ (ratio_mem hp hq hb ha lt)).2
  · rw [add_le_add_iff_right,add_le_add_iff_right]
    exact e _ (F.mono (grow_ge h) hp) _ (F.mono (grow_ge h) hq)
  rw [cmp_more _ _ _ gt,cmp_more _ _ _ gt]
  exact (cl _ (ratio_mem hq hp ha hb gt)).1

lemma pushL {F : Frame} {h : ℕ} (e : Agrees (F.forms (grow h))) (x : ℝ) :
    ∃ y, Agrees (extForms F h (x,y)) := by
  obtain ⟨y,hy⟩ := CakeBack.insert_left (ratios_fin F h) (ratios_agree e) x
  exact ⟨y,push e hy⟩

lemma pushR {F : Frame} {h : ℕ} (e : Agrees (F.forms (grow h))) (y : ℝ) :
    ∃ x, Agrees (extForms F h (x,y)) := by
  obtain ⟨x,hx⟩ := CakeBack.insert_right (ratios_fin F h) (ratios_agree e) y
  exact ⟨x,push e hx⟩

def aux (F : Frame) (I : Finset (Fin n)) (v : Row n) :=
  join F (vector I v 2)

lemma agreessub {S T : Set Point} (h : Agrees T) (sub : S ⊆ T) : Agrees S :=
  fun _ hx _ hy => h _ (sub hx) _ (sub hy)

lemma extend_step {F : Frame} {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I)
    {v u : Row n} {h : ℕ} (hv : ∀ j ∈ I, u j = v j)
    (e : Agrees (extForms (aux F I v) h (u i))) :
    Agrees ((aux F (insert i I) u).forms h) := by
  apply agreessub e
  rintro _ ⟨x,hx,_,⟨a,ha,rfl⟩,rfl⟩
  refine ⟨_,⟨x,hx,_,⟨a,ha,rfl⟩,rfl⟩,a i,ha i,?_⟩
  dsimp only
  rw [Finset.sum_insert hi]
  have eq : ∑ j ∈ I, a j • u j = ∑ j ∈ I, a j • v j :=
    Finset.sum_congr rfl (fun j hj => by rw [hv j hj])
  rw [eq]
  abel

lemma extend_rest {F : Frame} {I J : Finset (Fin n)} (dis : Disjoint I J)
    {v : Row n} {d : ℕ} (e : Agrees ((aux F I v).forms (height (d+J.card))))
    (w : Fin n → ℝ) :
    ∃ u : Row n, (∀ j ∈ I, u j = v j) ∧ (∀ j ∈ J, (u j).2 = w j) ∧
      Agrees ((aux F (I ∪ J) u).forms (height d)) := by
  classical
  induction J using Finset.induction_on generalizing I v with
  | empty => exact ⟨v,fun _ _ => rfl,by simp,by simpa using e⟩
  | @insert i J hi ih =>
    have hnot : i ∉ I :=
      fun h => Finset.disjoint_left.mp dis h (Finset.mem_insert_self _ _)
    have dis' : Disjoint (insert i I) J := by
      refine Finset.disjoint_left.mpr ?_
      rintro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi hj'
      · exact Finset.disjoint_left.mp dis h (Finset.mem_insert_of_mem hj')
    rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc,height] at e
    obtain ⟨x,hx⟩ := pushR e (w i)
    let t := Function.update v i (x,w i)
    have ti : t i = (x,w i) := Function.update_self _ _ _
    have tv : ∀ j ∈ I, t j = v j := by
      intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hnot hj) _ _
    have et := extend_step (u := t) hnot tv (by rw [ti]; exact hx)
    obtain ⟨u,hu,hw,he⟩ := ih dis' et
    refine ⟨u,fun j hj => (hu j (Finset.mem_insert_of_mem hj)).trans (tv j hj),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [hu _ (Finset.mem_insert_self _ _),ti]
      · exact hw _ h
    · simpa using he

lemma extend {F : Frame} {d : ℕ} (e : Agrees (F.forms (height (d+n))))
    (i : Fin n) (x : ℝ) :
    ∃ y : ℝ, ∀ w : Fin n → ℝ, w i = y →
      ∃ v : Row n, v i = (x,y) ∧ (∀ j, (v j).2 = w j) ∧
      Agrees ((aux F Finset.univ v).forms (height d)) := by
  classical
  let J := Finset.univ.erase i
  have je : J.card + 1 = n := by
    simpa [J] using Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ i)
  rw [← je,← Nat.add_assoc,height] at e
  obtain ⟨y,hy⟩ := pushL e x
  refine ⟨y,?_⟩
  intro w hw
  let v : Row n := fun _ => (x,y)
  have t : Agrees ((aux F {i} v).forms (height (d+J.card))) := by
    apply agreessub hy
    rintro _ ⟨p,hp,_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨p,hp,a i,ha i,by simp [v]⟩
  obtain ⟨u,hu,uw,he⟩ := extend_rest (J := J) (by simp [J]) t w
  have ui := hu i (Finset.mem_singleton_self _)
  refine ⟨u,ui,?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [ui,hw]
    exact uw _ (by simp [J,h])
  · simpa [J] using he

def seq : List (Row n) → Frame
  | [] => scalar 0
  | u :: t => join (vector Finset.univ u 1) (seq t)

def config (a : Point) (s : List (Row n)) := join (scalar a) (seq s)

lemma at_col {h : ℕ} (hh : 1 ≤ h) (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I)
    (u : Row n) (c : ℕ) (hc : 1 ≤ c) : u i ∈ (vector I u c).forms h := by
  refine ⟨fun j => if j = i then (1:ℤ) else 0,?_,?_⟩
  · intro j
    have hch := Nat.mul_pos hc hh
    dsimp only
    split <;> constructor <;> omega
  · simp [ite_smul,hi]

lemma at_seq {h : ℕ} (hh : 1 ≤ h) {s : List (Row n)} {u : Row n} (hu : u ∈ s)
    (i : Fin n) : u i ∈ (seq s).forms h := by
  induction s with
  | nil => simp at hu
  | cons v t ih =>
    rw [seq]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact join_left (at_col hh _ i (Finset.mem_univ i) _ 1 le_rfl)
    exact join_right (ih hu)

lemma coord_sum {h : ℕ} (hh : 1 ≤ h) (s : List (Row n)) (i : Fin n) (w : Fin s.length → Fin n)
    (j : Fin n) :
    (∑ l : Fin s.length, if w l = j then s.get l i else (0 : Point)) ∈ (seq s).forms h := by
  induction s with
  | nil => simpa using (seq ([] : List (Row n))).zero h
  | cons u t ih =>
    rw [seq]
    change (∑ l : Fin (t.length + 1), if w l = j then (u :: t).get l i else (0 : Point)) ∈ _
    rw [Fin.sum_univ_succ]
    have h₁ : (if w 0 = j then u i else (0 : Point)) ∈ (vector Finset.univ u 1).forms h := by
      split
      · exact at_col hh _ i (Finset.mem_univ i) _ 1 le_rfl
      · exact (vector Finset.univ u 1).zero h
    exact ⟨_,h₁,_,ih (fun l => w l.succ),rfl⟩

lemma child_col {h : ℕ} (u v : Row n) {x y : Point}
    (hx : x ∈ (vector Finset.univ v 1).forms h)
    (hy : y ∈ (vector Finset.univ (u-v) 1).forms h) :
    x+y ∈ (join (vector Finset.univ u 1) (vector Finset.univ v 2)).forms h := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  refine ⟨_,⟨b,hb,rfl⟩,_,⟨fun i => a i - b i,?_,rfl⟩,?_⟩
  · intro i
    obtain ⟨p,q⟩ := ha i
    obtain ⟨r,s⟩ := hb i
    dsimp only
    constructor <;> omega
  · dsimp only
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,sub_smul,smul_sub]
    abel

lemma child_seq (h : ℕ) (L R : List (Row n)) (u v : Row n) :
    (seq (L ++ v :: (u-v) :: R)).forms h ⊆
      (aux (seq (L ++ u :: R)) Finset.univ v).forms h := by
  induction L with
  | nil =>
    simp only [List.nil_append,seq]
    rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
    obtain ⟨p,hp,q,hq,pq⟩ := child_col u v hx hy
    refine ⟨_,⟨p,hp,z,hz,rfl⟩,q,hq,?_⟩
    dsimp only at pq ⊢
    rw [add_right_comm,pq,add_assoc]
  | cons t L ih =>
    simp only [List.cons_append,seq]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := ih hy
    exact ⟨_,⟨x,hx,p,hp,rfl⟩,q,hq,add_assoc _ _ _⟩

lemma child_config (a : Point) (h : ℕ) (L R : List (Row n)) (u v : Row n) :
    (config a (L ++ v :: (u-v) :: R)).forms h ⊆
      (aux (config a (L ++ u :: R)) Finset.univ v).forms h := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := child_seq h L R u v hy
  exact ⟨_,⟨x,hx,p,hp,rfl⟩,q,hq,add_assoc _ _ _⟩

def left (u : Row n) (i : Fin n) := (u i).1
def right (u : Row n) (i : Fin n) := (u i).2

lemma stop_map (e : ℝ) (C : WithTop ℕ) (s : List (Row n)) (f : Row n → Fin n → ℝ) :
    cake_mass_stop e C (s.map f) ↔
      ∃ (k : ℕ) (g : Fin s.length → Fin k) (o : Fin k → Fin n), Monotone g ∧
        (∀ i, ((Finset.univ.filter fun r => o r = i).card : WithTop ℕ) ≤ C) ∧
        ∀ i j, (∑ l : Fin s.length, if o (g l) = j then f (s.get l) i else 0) ≤
        (∑ l : Fin s.length, if o (g l) = i then f (s.get l) i else 0) + e := by
  simp only [cake_mass_stop,List.get_eq_getElem,List.getElem_map,List.getElem_eq_getD (0 : Row n)]
  rw [List.length_map]

lemma stop_shift {a : Point} {h : ℕ} (hh : 1 ≤ h) {s : List (Row n)} {C : WithTop ℕ}
    (e : Agrees ((config a s).forms h)) (w : cake_mass_stop a.1 C (s.map left)) :
    cake_mass_stop a.2 C (s.map right) := by
  rw [stop_map] at w ⊢
  obtain ⟨k,g,o,mg,cap,ok⟩ := w
  refine ⟨k,g,o,mg,cap,?_⟩
  intro i j
  have ha : a ∈ (scalar a).forms h :=
    ⟨1,⟨by omega,by omega⟩,one_smul _ _⟩
  have h₁ := coord_sum hh s i (o ∘ g) j
  have h₂ := coord_sum hh s i (o ∘ g) i
  have h₃ := e _ (join_right h₁) _ ⟨a,ha,_,h₂,rfl⟩
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,apply_ite,
    Prod.fst_zero,Prod.snd_zero,Function.comp_apply] at h₃
  simp only [left] at ok
  simp only [right]
  rw [add_comm _ a.2]
  exact h₃.mp (by rw [add_comm a.1]; exact ok i j)

lemma game_succ {ε : ℝ} {C : WithTop ℕ} {d : ℕ} {s : List (Fin n → ℝ)} :
    cake_mass_split_game ε C (d+1) s ↔ cake_mass_stop ε C s ∨
      ∃ (L : List (Fin n → ℝ)) (u : Fin n → ℝ) (R : List (Fin n → ℝ)),
        s = L ++ (u :: R) ∧ ∃ (i : Fin n) (x : ℝ), 0 ≤ x ∧ x ≤ u i ∧
          ∀ v : Fin n → ℝ, v i = x → (∀ j, 0 ≤ v j ∧ v j ≤ u j) →
            cake_mass_split_game ε C d (L ++ (v :: (u - v) :: R)) := Iff.rfl

lemma bounds {a : Point} {h : ℕ} (hh : 1 ≤ h) {s : List (Row n)} {u v : Row n}
    (hu : u ∈ s) (e : Agrees ((aux (config a s) Finset.univ v).forms h)) (i : Fin n) :
    (0 ≤ left v i ∧ left v i ≤ left u i) ↔ (0 ≤ right v i ∧ right v i ≤ right u i) := by
  have hv : v i ∈ (aux (config a s) Finset.univ v).forms h :=
    join_right (at_col hh _ i (Finset.mem_univ i) _ 2 (by decide))
  have hp : u i ∈ (aux (config a s) Finset.univ v).forms h :=
    join_left (join_right (at_seq hh hu i))
  exact and_congr (e _ ((aux (config a s) Finset.univ v).zero h) _ hv) (e _ hv _ hp)

lemma game_shift {a : Point} {s : List (Row n)} {C : WithTop ℕ} {d : ℕ}
    (e : Agrees ((config a s).forms (height (n*d))))
    (w : cake_mass_split_game a.1 C d (s.map left)) :
    cake_mass_split_game a.2 C d (s.map right) := by
  induction d generalizing s with
  | zero => exact stop_shift (height_pos _) e w
  | succ d ih =>
    rw [game_succ] at w ⊢
    rcases w with win | ⟨l,b,r,h,i,x,hx,hb,go⟩
    · exact Or.inl (stop_shift (height_pos _) e win)
    obtain ⟨L,t,rfl,rfl,h'⟩ := List.map_eq_append_iff.mp h
    obtain ⟨u,R,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp h'
    rw [Nat.mul_succ] at e
    obtain ⟨y,matchv⟩ := extend e i x
    have hu : u ∈ L ++ u :: R := by simp
    have hy : 0 ≤ y ∧ y ≤ right u i := by
      obtain ⟨v,vi,hw,he⟩ := matchv (fun _ => y) rfl
      have hs := bounds (height_pos _) hu he i
      simp only [left,right,vi] at hs
      exact hs.mp ⟨hx,hb⟩
    refine Or.inr ⟨L.map right,right u,R.map right,by simp,i,y,hy.1,hy.2,?_⟩
    intro w wi hw
    obtain ⟨v,vi,vw,he⟩ := matchv w wi
    have eqw : right v = w := funext vw
    have vx : left v i = x := by simp [left,vi]
    have hv : ∀ j, 0 ≤ left v j ∧ left v j ≤ left u j := by
      intro j
      apply (bounds (height_pos _) hu he j).mpr
      rw [eqw]
      exact hw j
    have g := go _ vx hv
    have win : cake_mass_split_game a.1 C d ((L ++ v :: (u-v) :: R).map left) := by
      rw [List.map_append,List.map_cons,List.map_cons]
      exact g
    have win' := ih (agreessub he (child_config _ _ _ _ _ _)) win
    rw [List.map_append,List.map_cons,List.map_cons] at win'
    rw [← eqw]
    exact win'

lemma stop_mono {s : List (Fin n → ℝ)} {C : WithTop ℕ} {a b : ℝ}
    (hab : a ≤ b) (w : cake_mass_stop a C s) : cake_mass_stop b C s := by
  obtain ⟨k,g,o,h,cap,go⟩ := w
  exact ⟨k,g,o,h,cap,fun i j => (go i j).trans (by gcongr)⟩

lemma game_mono {s : List (Fin n → ℝ)} {C : WithTop ℕ} {a b : ℝ} {d : ℕ}
    (hab : a ≤ b) (w : cake_mass_split_game a C d s) : cake_mass_split_game b C d s := by
  induction d generalizing s with
  | zero => exact stop_mono hab w
  | succ d ih =>
    rw [game_succ] at w ⊢
    rcases w with win | ⟨L,u,R,h,i,x,hx,hu,go⟩
    · exact Or.inl (stop_mono hab win)
    exact Or.inr ⟨L,u,R,h,i,x,hx,hu,fun v hv hv' => ih (go v hv hv')⟩

lemma one_wins (hn : 0 < n) {C : WithTop ℕ} (hc : 1 ≤ C) (d : ℕ) :
    cake_mass_split_game 1 C d [fun _ : Fin n => (1:ℝ)] := by
  let t : Fin n := ⟨0,hn⟩
  have hs : cake_mass_stop 1 C [fun _ : Fin n => (1:ℝ)] := by
    refine ⟨1,fun _ => 0,fun _ => t,monotone_const,?_,?_⟩
    · intro i
      by_cases h : t = i
      · simpa [h] using hc
      · simp [h]
    · intro i j
      simp
      split_ifs <;> norm_num
  cases d with
  | zero => exact hs
  | succ d => exact game_succ.mpr (Or.inl hs)

def marks (m : ℕ) : Set ℝ :=
  Set.image2 (fun a b : ℤ => (a:ℝ) / b)
    (Set.Icc 0 (m:ℤ)) (Set.Icc 1 (m:ℤ))

lemma marksub {m : ℕ} {a b : ℤ} (hb : b ∈ Set.Icc 1 (m:ℤ))
    (hlo : (0:ℝ) ≤ (a:ℝ)/b) (hhi : (a:ℝ)/b ≤ 1) : (a:ℝ)/b ∈ marks m := by
  have pos : (0:ℝ) < b := by exact_mod_cast (by have := hb.1; omega : 0 < b)
  have r : (0:ℝ) ≤ a := by simpa using (le_div_iff₀ pos).mp hlo
  have s : (a:ℝ) ≤ b := by simpa using (div_le_iff₀ pos).mp hhi
  exact ⟨a,⟨by exact_mod_cast r,(by exact_mod_cast s : a ≤ b).trans hb.2⟩,b,hb,rfl⟩

lemma markrat {m : ℕ} {x : ℝ} (h : x ∈ marks m) :
    ∃ v : ℚ, (v : ℝ) = x ∧ v.den ≤ m := by
  obtain ⟨a,_,b,⟨hb,hb'⟩,rfl⟩ := h
  refine ⟨Rat.divInt a b,Rat.cast_divInt _ _,?_⟩
  rw [Rat.den_divInt,if_neg (by omega)]
  exact (Nat.div_le_self _ _).trans (by omega)

lemma small_gap {m : ℕ} {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (hm : x ∉ marks m) :
    ∃ y : ℝ, 0 < y ∧ y < x ∧ ∀ a b : ℤ, b ∈ Set.Icc 1 (m:ℤ) →
      ¬ (y ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ x) := by
  let S := {p ∈ marks m | p < x}
  have f : (marks m).Finite := Set.Finite.image2 _ (Set.finite_Icc _ _) (Set.finite_Icc _ _)
  have fs : S.Finite := f.sep _
  have lt : ∀ z ∈ insert (0:ℝ) S, ∀ q ∈ ({x} : Set ℝ), z < q := by
    rintro z (rfl|hz) q (rfl : q = x)
    · exact hx
    · exact hz.2
  obtain ⟨y,ly,ry⟩ := CakeBack.gap (fs.insert 0) (Set.finite_singleton x) lt
  have hy := ly 0 (Set.mem_insert _ _)
  refine ⟨y,hy,ry x rfl,?_⟩
  rintro a b hb ⟨lower,upper⟩
  have h := marksub hb (hy.le.trans lower) (upper.trans h1)
  have neq : (a:ℝ)/b ≠ x := fun e => hm (e ▸ h)
  exact (ly _ (Or.inr ⟨h,lt_of_le_of_ne upper neq⟩)).not_ge lower

lemma initial_form {x y : ℝ} {h : ℕ} {p : Point}
    (hp : p ∈ (config (x,y) [fun _ : Fin n => ((1:ℝ),(1:ℝ))]).forms h) :
    ∃ a ∈ box h, ∃ k : ℤ, p = ((k:ℝ) + a*x,(k:ℝ) + a*y) := by
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨_,⟨b,_,rfl⟩,_,⟨j,_,rfl⟩,rfl⟩,rfl⟩ := hp
  refine ⟨a,ha,∑ i, b i,?_⟩
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,zsmul_eq_mul (α := ℝ),add_comm]

lemma initial_agree {x y : ℝ} {h : ℕ} (yx : y < x)
    (gap : ∀ a b : ℤ, b ∈ Set.Icc 1 (↑(2*h) : ℤ) →
      ¬ (y ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ x)) :
    Agrees ((config (x,y) [fun _ : Fin n => ((1:ℝ),(1:ℝ))]).forms h) := by
  intro p hp q hq
  obtain ⟨a,⟨ha,ha'⟩,k,rfl⟩ := initial_form hp
  obtain ⟨b,⟨hb,hb'⟩,l,rfl⟩ := initial_form hq
  change (k:ℝ) + a*x ≤ l + b*x ↔ (k:ℝ) + a*y ≤ l + b*y
  rcases lt_trichotomy a b with lt | rfl | gt
  · rw [cmp_less _ _ _ lt,cmp_less _ _ _ lt]
    have nh := gap (k-l) (b-a) ⟨by omega,by omega⟩
    push_cast at nh
    exact ⟨fun h₁ => le_of_not_ge (fun h₂ => nh ⟨h₂,h₁⟩),fun h₁ => h₁.trans yx.le⟩
  · simp only [add_le_add_iff_right]
  rw [cmp_more _ _ _ gt,cmp_more _ _ _ gt]
  have nh := gap (l-k) (a-b) ⟨by omega,by omega⟩
  push_cast at nh
  exact ⟨fun h₁ => yx.le.trans h₁,fun h₁ => le_of_not_ge (fun h₂ => nh ⟨h₁,h₂⟩)⟩

lemma point_rational {C : WithTop ℕ} {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (win : cake_mass_split_game x C d [fun _ : Fin n => (1:ℝ)])
    (low : ∀ y : ℝ, 0 ≤ y → cake_mass_split_game y C d [fun _ : Fin n => (1:ℝ)] → x ≤ y) :
    ∃ v : ℚ, (v : ℝ) = x ∧ v.den ≤ 2 ^ (2 ^ (n*d+2) : ℕ) := by
  have hm : x ∈ marks (2*height (n*d)) := by
    by_contra h
    have pos : 0 < x := by
      refine lt_of_le_of_ne hx ?_
      intro eq
      apply h
      have hh := height_pos (n*d)
      exact ⟨0,⟨le_rfl,by omega⟩,1,⟨le_rfl,by omega⟩,by simp [← eq]⟩
    obtain ⟨y,hy,yx,g⟩ := small_gap pos hx' h
    have w := game_shift (initial_agree (n := n) yx g) win
    exact yx.not_ge (low y hy.le w)
  obtain ⟨v,hv,hden⟩ := markrat hm
  exact ⟨v,hv,hden.trans (height_bound _)⟩

end
end CakeRational

open CakeRational in
theorem cake_mass_split_game_rational (n B : ℕ) (hn : 0 < n) (C : WithTop ℕ) (hc : 1 ≤ C)
    (hclosed : IsClosed {ε : ℝ | cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]}) :
    ∃ v : ℚ, 0 ≤ v ∧ v ≤ 1 ∧ v.den ≤ 2 ^ (2 ^ (n*B+2) : ℕ) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((v : ℝ) ≤ ε ↔ cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]) := by
  let W := {ε : ℝ | cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]}
  have k : IsCompact (Set.Icc (0:ℝ) 1 ∩ W) := isCompact_Icc.inter_right hclosed
  obtain ⟨x,⟨⟨hx,h₁⟩,hw⟩,hl⟩ := k.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,one_wins hn hc B⟩
  have low : ∀ y : ℝ, 0 ≤ y → y ∈ W → x ≤ y := by
    intro y hy hy'
    rcases le_total y 1 with h|h
    · exact hl ⟨⟨hy,h⟩,hy'⟩
    exact h₁.trans h
  obtain ⟨v,rfl,hden⟩ := point_rational (n := n) (C := C) (d := B) hx h₁ hw low
  exact ⟨v,by exact_mod_cast hx,by exact_mod_cast h₁,hden,
    fun ε he => ⟨fun h => game_mono h hw,low ε he⟩⟩

/-- The discrete mass split game starting from the all-ones column has a rational minimax threshold v in [0, 1] with denominator at most 2^(2^(nB+2)), deciding winning for all ε ≥ 0. -/
theorem cake_mass_split_game_threshold (n B : ℕ) (hn : 0 < n) (C : WithTop ℕ) (hc : 1 ≤ C) :
    ∃ v : ℚ, 0 ≤ v ∧ v ≤ 1 ∧ v.den ≤ 2 ^ (2 ^ (n*B+2) : ℕ) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((v : ℝ) ≤ ε ↔ cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]) := by
  exact cake_mass_split_game_rational n B hn C hc (cake_mass_split_game_closed C B)
