import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.G

/-!
# split_sides_run_compatibility

Topic: combinatorics   Node: d760023908cd

Provenance: helper lemma. OP-3554, a follow-up to the quadratic bound on the problem of arXiv:2612.01710 §6. The forbidden pattern and empty-split convention are those of arXiv:2608.23275 §2. The construction specializes AFTD experiment 60280 to two labels in its short run. Experiments 67448–67450 motivated the six-label description and the lift tests.

For any n at least six, a finite family S of subsets of Fin n is 2-weakly compatible if each member is a SplitRun.plot for some row r of SplitRun.rows and natural endpoints a,b satisfying SplitRun.limits for its shape and run length n−6. Each row specifies the membership mask on labels 0 to 5 and an interval, gap, prefix, suffix, constant or initial segment of length at most one on the remaining labels. The row and endpoints may vary by member.
-/

namespace SplitRun

inductive Shape
  | seg | gap | pre | suf | zero | full | tip
deriving DecidableEq

open Shape
def rows : List (ℕ × Shape) :=
  [(0,seg), (32,suf), (16,pre), (48,suf), (24,pre), (56,full),
   (52,suf), (28,pre), (42,zero), (38,zero), (54,suf), (14,zero),
   (46,tip), (30,pre), (62,gap)]

def band (v : Bool) (m a b : ℕ) : List Bool :=
  List.replicate a v ++ List.replicate (b-a) (!v) ++ List.replicate (m-b) v

def vary (s : Shape) (m : ℕ) : List (List Bool) :=
  match s with
  | seg | gap => (List.range (m+1)).flatMap fun a =>
      (List.range (m+1)).map fun b => band (s == gap) m a b
  | pre => (List.range (m+1)).map fun b => band false m 0 b
  | suf => (List.range (m+1)).map fun a => band false m a m
  | tip => [band false m 0 0, band false m 0 1]
  | zero => [band false m 0 0]
  | full => [band false m 0 m]

def words (L : List ℕ) : List (List Bool) :=
  rows.flatMap fun r => (vary r.2 (6-L.length)).map fun w => L.map r.1.testBit ++ w

def code (w : List Bool) : ℕ :=
  w.foldr (fun b j => 2*j+b.toNat) 0

def bits (W : List (List Bool)) : ℕ :=
  W.foldr (fun w b => 2^(code w) ||| b) 0

def target (p q k : ℕ) (v : Bool) : List Bool :=
  (List.range 6).map (fun i => ((i == p || i == q || i == k) == v))

def check (s : ℕ) : Bool :=
  (List.range 6).all fun p => (List.range 6).all fun q =>
    p == q || (List.range 6).any fun k =>
      k != p && k != q &&
      !(s.testBit (code (target p q k false))) &&
      !(s.testBit (code (target p q k true)))

def certify (L : List ℕ) : Bool := check (bits (words L))

end SplitRun

namespace SplitRun

set_option maxHeartbeats 2400000 in
theorem finiteCheck : (List.range 6).sublists.all certify = true := by decide +kernel

end SplitRun

namespace SplitRun

lemma include_bit {W : List (List Bool)} {w : List Bool} (h : w ∈ W) :
    (bits W).testBit (code w) = true := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    change (2^code a ||| bits W).testBit _ = _
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp h with h|h
    · simp [h]
    · simp [ih h]

lemma missing (L : List ℕ) (hL : L.Sublist (List.range 6)) (p q : ℕ)
    (hp : p < 6) (hq : q < 6) (hpq : p ≠ q) :
    ∃ k : ℕ, k < 6 ∧ k ≠ p ∧ k ≠ q ∧ ∀ v, target p q k v ∉ words L := by
  have h := List.all_eq_true.mp finiteCheck L (List.mem_sublists.mpr hL)
  unfold certify check at h
  have z := List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp)) q
    (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, beq_iff_eq, hpq, false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at z
  obtain ⟨k,hk,⟨⟨a,b⟩,c⟩,d⟩ := z
  refine ⟨k,hk,a,b,?_⟩
  intro v hv
  have e := include_bit hv
  cases v
  · simp [c] at e
  · simp [d] at e

end SplitRun

namespace SplitRun
open Shape

def charAt (r : ℕ × Shape) (a b x : ℕ) : Bool :=
  if x < 6 then r.1.testBit x else
    if a+6 ≤ x ∧ x < b+6 then !(r.2 == gap) else (r.2 == gap)

def limits (s : Shape) (m a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ m ∧ match s with
  | seg | gap => True
  | pre => a = 0
  | suf => b = m
  | zero => a = 0 ∧ b = 0
  | full => a = 0 ∧ b = m
  | tip => a = 0 ∧ b ≤ 1

def plot (n : ℕ) (r : ℕ × Shape) (a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => charAt r a b i.val)

lemma mem_plot {n : ℕ} {r : ℕ × Shape} {a b : ℕ} {x : Fin n} :
    x ∈ plot n r a b ↔ charAt r a b x.val = true := by simp [plot]

lemma cut (c : ℕ) (V : List ℕ) (hs : V.Pairwise (· < ·)) :
    ∃ X Y : List ℕ, V = X ++ Y ∧ (∀ x ∈ X, x < c) ∧ (∀ x ∈ Y, c ≤ x) := by
  induction V with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    by_cases h : x < c
    · obtain ⟨X,Y,hxys,hX,hY⟩ := ih hxs
      exact ⟨x::X,Y,by simp [hxys],by simpa [h] using hX,hY⟩
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact le_trans (by omega) (hx z hz).le

lemma vanish (X : List ℕ) (h : ∀ x ∈ X, False) : X.length = 0 := by
  cases X with
  | nil => rfl
  | cons z zs => exact (h z (by simp)).elim

lemma little (X : List ℕ) (h : ∀ x ∈ X, x = 6) (u : X.Pairwise (· < ·)) :
    X.length ≤ 1 := by
  match X with
  | [] | [_] => simp
  | x::y::zs =>
    have a := (List.pairwise_cons.mp u).1 y (by simp)
    have b := h x (by simp)
    have c := h y (by simp)
    omega

lemma vary_band (s : Shape) (m a b : ℕ) (h : limits s m a b) :
    band (s == gap) m a b ∈ vary s m := by
  cases s <;> simp [limits] at h <;> simp [vary]
  · exact ⟨a,by omega,b,by omega,rfl⟩
  · exact ⟨a,by omega,b,by omega,rfl⟩
  · exact ⟨b,by omega,by rw [h.2.2]; rfl⟩
  · exact ⟨a,by omega,by rw [h.2.2]; rfl⟩
  · rw [h.2.2.1,h.2.2.2]; rfl
  · rw [h.2.2.1,h.2.2.2]; rfl
  · rw [h.2.2.1]
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end SplitRun

namespace SplitRun
open Shape

lemma restricted (r : ℕ × Shape) (hr : r ∈ rows) (m a b : ℕ) (hl : limits r.2 m a b)
    (L V : List ℕ) (hL : L.Sublist (List.range 6))
    (hV : ∀ x ∈ V, 6 ≤ x ∧ x < m+6) (hs : V.Pairwise (· < ·))
    (len : (L++V).length = 6) :
    (L++V).map (charAt r a b) ∈ words L := by
  have left : L.map (charAt r a b) = L.map r.1.testBit := by
    apply List.map_congr_left
    intro x hx
    simp [charAt,List.mem_range.mp (hL.subset hx)]
  rw [List.map_append, left]
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_map.mpr ⟨V.map (charAt r a b),?_,rfl⟩⟩
  obtain ⟨X,W,e,hX,hW⟩ := cut (a+6) V hs
  subst V
  obtain ⟨Y,Z,f,hY,hZ⟩ := cut (b+6) W (List.pairwise_append.mp hs).2.1
  subst W
  have u : ∀ x ∈ X, 6 ≤ x ∧ x < a+6 :=
    fun x hx => ⟨(hV x (by simp [hx])).1,hX x hx⟩
  have v : ∀ x ∈ Y, a+6 ≤ x ∧ x < b+6 :=
    fun x hx => ⟨hW x (by simp [hx]),hY x hx⟩
  have w : ∀ x ∈ Z, b+6 ≤ x ∧ x < m+6 :=
    fun x hx => ⟨hZ x hx,(hV x (by simp [hx])).2⟩
  have eX : X.map (charAt r a b) = List.replicate X.length (r.2 == gap) := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    simp [charAt,not_lt.mpr (u x hx).1, not_le.mpr (u x hx).2]
  have eY : Y.map (charAt r a b) = List.replicate Y.length (!(r.2 == gap)) := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    have h := v x hx
    simp [charAt,show ¬x < 6 by omega,h]
  have eZ : Z.map (charAt r a b) = List.replicate Z.length (r.2 == gap) := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    have h := w x hx
    simp [charAt,show ¬x < 6 by omega,not_lt.mpr h.1]
  simp only [List.length_append] at len
  have ht : limits r.2 (6-L.length) X.length (X.length+Y.length) := by
    have ha : a = 0 → X.length = 0 := by
      intro ha
      apply vanish
      intro x hx
      have := u x hx
      omega
    have hb : b = m → Z.length = 0 := by
      intro hb
      apply vanish
      intro x hx
      have := w x hx
      omega
    have hc : b = 0 → Y.length = 0 := by
      intro hc
      apply vanish
      intro x hx
      have := v x hx
      omega
    have hd : b ≤ 1 → Y.length ≤ 1 := by
      intro hd
      refine little _ ?_ (List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).1
      intro x hx
      have := v x hx
      omega
    cases g : r.2 <;> simp only [limits,g,and_true] at hl ⊢ <;> omega
  have hh := vary_band _ _ _ _ ht
  simp only [List.map_append,eX,eY,eZ]
  simpa only [band,Nat.add_sub_cancel_left,show 6-L.length-(X.length+Y.length)=Z.length by omega,
    List.append_assoc] using hh
end SplitRun

namespace SplitRun

lemma pack {n : ℕ} (T : Finset (Fin n)) (ht : T.card = 6) :
    ∃ L V : List ℕ, L.Sublist (List.range 6) ∧ (∀ x ∈ V, 6 ≤ x ∧ x < n) ∧
      V.Pairwise (· < ·) ∧ (L++V).length = 6 ∧ (L++V).Nodup ∧
      (∀ x ∈ T, (x:Fin n).val ∈ L++V) ∧ (∀ i ∈ L++V, ∃ x ∈ T, (x:Fin n).val = i) := by
  let Z := T.image Fin.val
  let L := (List.range 6).filter (fun x => decide (x ∈ Z))
  let V := (Z.filter (fun x => 6 ≤ x)).sort
  have l : ∀ i, i ∈ L ↔ i < 6 ∧ i ∈ Z := by simp [L]
  have v : ∀ i, i ∈ V ↔ i ∈ Z ∧ 6 ≤ i := by simp [V]
  have h : ∀ i, i ∈ L++V ↔ i ∈ Z := by
    intro i
    rw [List.mem_append,l,v]
    rcases lt_or_ge i 6 with a|a <;> tauto
  have d : (L++V).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range.filter _, Finset.sort_nodup _ _,?_⟩
    exact fun i hi j hj => ne_of_lt (lt_of_lt_of_le ((l i).mp hi).1 ((v j).mp hj).2)
  have e : (L++V).toFinset = Z := by ext; simp only [List.mem_toFinset,h]
  refine ⟨L,V,List.filter_sublist,?_,(Finset.sortedLT_sort _).pairwise,?_,d,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hh⟩ := (v i).mp hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hh,x.isLt⟩
  · rw [← List.toFinset_card_of_nodup d,e]
    exact (Finset.card_image_of_injective T Fin.val_injective).trans ht
  · intro x hx
    exact (h x.val).mpr (Finset.mem_image_of_mem _ hx)
  · exact fun i hi => Finset.mem_image.mp ((h i).mp hi)

lemma realize {n : ℕ} {T : Finset (Fin n)} {H : List ℕ} {p q a : Fin n}
    (hT : ∀ i ∈ H, ∃ x ∈ T, (x:Fin n).val = i) (hd : H.Nodup) (hl : H.length = 6)
    {i j k : ℕ} (hi : i < H.length) (hj : j < H.length) (hk : k < H.length)
    (ei : H[i] = p.val) (ej : H[j] = q.val) (ek : H[k] = a.val)
    (f : ℕ → Bool)
    (h : ∀ x ∈ T, (f (x:Fin n).val = f p.val ↔ x = p ∨ x = q ∨ x = a)) :
    H.map f = target i j k (f p.val) := by
  apply List.ext_getElem (by simp [target,hl])
  intro z hz hz'
  have hz0 : z < H.length := by simpa using hz
  obtain ⟨x,hx,ex⟩ := hT _ (List.getElem_mem hz0)
  have eq (y : Fin n) (u : ℕ) (hu : u < H.length) (ey : H[u] = y.val) :
      x = y ↔ z = u := by
    rw [← Fin.val_inj,ex,← ey,List.getElem_inj hd]
  have ht := h x hx
  rw [eq p i hi ei,eq q j hj ej,eq a k hk ek] at ht
  simp only [List.getElem_map,target,List.getElem_range,← ex]
  have hh : ((z == i || z == j || z == k) = true) ↔ z = i ∨ z = j ∨ z = k := by
    simp [or_assoc]
  rw [← hh] at ht
  cases e : f x.val <;> cases g : f p.val <;> cases t : (z == i || z == j || z == k) <;>
    simp [e,g,t] at ht ⊢
end SplitRun

namespace SplitRun

lemma compatible {n : ℕ} (hn : 6 ≤ n) (S : Finset (Finset (Fin n)))
    (hs : ∀ B ∈ S, ∃ r ∈ rows, ∃ a b, limits r.2 (n-6) a b ∧ B = plot n r a b) :
    split_sides_two_weakly_compatible S := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,V,hL,hV,hw,len,hd,ft,tf⟩ := pack T hc
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (ft p (by simp [T]))
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (ft q (by simp [T]))
  have ij : i ≠ j := by
    rintro rfl
    exact hpq (Fin.ext (ei.symm.trans ej))
  obtain ⟨k,hk,ki,kj,miss⟩ := missing L hL i j (len ▸ hi) (len ▸ hj) ij
  have hk' : k < (L++V).length := by omega
  obtain ⟨a,hat,ek⟩ := tf _ (List.getElem_mem hk')
  have he : a ∈ A := by
    simp only [T,Finset.mem_insert] at hat
    rcases hat with rfl | rfl | ha'
    · exact (ki ((List.getElem_inj hd).mp (ek.symm.trans ei.symm))).elim
    · exact (kj ((List.getElem_inj hd).mp (ek.symm.trans ej.symm))).elim
    · exact ha'
  obtain ⟨B,hB,hsame,hb⟩ := h a he
  obtain ⟨r,hr,c,d,hl,rfl⟩ := hs B hB
  have hex : (L++V).map (charAt r c d) = target i j k (charAt r c d p.val) := by
    apply realize tf hd len hi hj hk' ei ej ek.symm
    intro x hx
    rw [Bool.eq_iff_iff,← mem_plot (x := x),← mem_plot (x := p)]
    simp only [T,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · simp
    · simp [hsame]
    · have hxp : x ≠ p := fun e => hp (e ▸ hx)
      have hxq : x ≠ q := fun e => hq (e ▸ hx)
      simp only [hxp,hxq,false_or,hb x hx]
  apply miss (charAt r c d p.val)
  rw [← hex]
  exact restricted r hr (n-6) c d hl L V hL (by rwa [Nat.sub_add_cancel hn]) hw len

end SplitRun

theorem split_sides_run_compatibility {n : ℕ} (hn : 6 ≤ n) (S : Finset (Finset (Fin n)))
    (hs : ∀ B ∈ S, ∃ r ∈ SplitRun.rows, ∃ a b, SplitRun.limits r.2 (n-6) a b ∧
      B = SplitRun.plot n r a b) : split_sides_two_weakly_compatible S := by
  exact SplitRun.compatible hn S hs
