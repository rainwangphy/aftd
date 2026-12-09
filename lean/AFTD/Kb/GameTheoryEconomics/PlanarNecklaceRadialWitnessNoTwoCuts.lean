import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlanarNecklaceRadialWitness
import AFTD.Kb.GameTheoryEconomics.StraightLine

/-!
# planar_necklace_radial_witness_no_two_cuts

Topic: fair_division   Node: 358fe06cb6ed

Provenance: original. Related work: AFTD experiments 56956–56958, testing arXiv:2610.27956, §4 Conjecture 2 and §5.3 Conjecture 3. The input and the four-point exclusion certificate were constructed here.

For the listed 21 points, the first three red and the other eighteen blue, two straight lines cannot divide both colors equally among three agents. Each of the four Boolean sign patterns has one owner. Each point can independently choose either side of each line on which it lies. For every such choice of lines, labels and owners, if the three red points have different owners, at least one owner receives a number of blue points different from six.
-/

namespace NecklaceCertificate

abbrev Pt := ℤ × ℤ

def orient (p q r : Pt) : ℤ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def val (a b c : ℝ) (p : Pt) : ℝ := a*p.1 + b*p.2 + c

def weak (t : ℝ) (s : Bool) : Prop := if s then 0 ≤ t else t ≤ 0

def aligned (u : ℤ) (s : Bool) : Bool := decide (0 < u) == s

def clash (p q r s : Pt) (i j k l : Bool) : Bool :=
  let u := orient q r s
  let v := -orient p r s
  let w := orient p q s
  let z := -orient p q r
  decide (u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 ∧
    ((aligned u i = true ∧ aligned v j = true ∧ aligned w k = true ∧ aligned z l = true) ∨
     (aligned u (!i) = true ∧ aligned v (!j) = true ∧ aligned w (!k) = true ∧ aligned z (!l) = true)))

private theorem factor_nonneg (u : ℤ) (x : ℝ) (i : Bool)
    (hw : weak x i) (hm : aligned u i = true) : 0 ≤ (u:ℝ)*x := by
  cases i <;> simp [weak, aligned] at hw hm
  · exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hm) hw
  · exact mul_nonneg (by exact_mod_cast hm.le) hw

private theorem impossible (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (p q r s : Pt)
    (i j k l : Bool) (hp : weak (val a b c p) i) (hq : weak (val a b c q) j)
    (hr : weak (val a b c r) k) (hs : weak (val a b c s) l)
    (hu : orient q r s ≠ 0) (hv : -orient p r s ≠ 0) (hw : orient p q s ≠ 0)
    (hz : -orient p q r ≠ 0)
    (h1 : aligned (orient q r s) i = true) (h2 : aligned (-orient p r s) j = true)
    (h3 : aligned (orient p q s) k = true) (h4 : aligned (-orient p q r) l = true) : False := by
  have e : (orient q r s : ℝ)*val a b c p + ((-orient p r s : ℤ) : ℝ)*val a b c q +
      (orient p q s : ℝ)*val a b c r + ((-orient p q r : ℤ):ℝ)*val a b c s = 0 := by
    simp only [orient,val,Int.cast_sub,Int.cast_mul,Int.cast_neg]
    ring
  have u := factor_nonneg _ _ _ hp h1
  have v := factor_nonneg _ _ _ hq h2
  have w := factor_nonneg _ _ _ hr h3
  have z := factor_nonneg _ _ _ hs h4
  have ep : val a b c p = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith only [e,v,w,z]) u)).resolve_left (by exact_mod_cast hu)
  have eq : val a b c q = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith only [e,u,w,z]) v)).resolve_left (by exact_mod_cast hv)
  have er : val a b c r = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith only [e,u,v,z]) w)).resolve_left (by exact_mod_cast hw)
  have hn : (orient p q r : ℝ) ≠ 0 := by exact_mod_cast (by simpa using hz : orient p q r ≠ 0)
  unfold val at ep eq er
  have ea : a*(orient p q r : ℝ) = 0 := by
    push_cast [orient]
    linear_combination ((r.2:ℝ)-p.2)*(eq-ep) - ((q.2:ℝ)-p.2)*(er-ep)
  have eb : b*(orient p q r : ℝ) = 0 := by
    push_cast [orient]
    linear_combination ((q.1:ℝ)-p.1)*(er-ep) - ((r.1:ℝ)-p.1)*(eq-ep)
  exact hab.elim (fun h => h ((mul_eq_zero.mp ea).resolve_right hn)) (fun h => h ((mul_eq_zero.mp eb).resolve_right hn))

private theorem weak_neg {a b c : ℝ} {p : Pt} {i : Bool}
    (h : weak (val a b c p) i) : weak (val (-a) (-b) (-c) p) (!i) := by
  cases i <;> simp [weak,val] at * <;> linarith

theorem clash_sound (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (p q r s : Pt)
    (i j k l : Bool) (hp : weak (val a b c p) i) (hq : weak (val a b c q) j)
    (hr : weak (val a b c r) k) (hs : weak (val a b c s) l) :
    clash p q r s i j k l = false := by
  apply decide_eq_false
  rintro ⟨hu,hv,hw,hz, h⟩
  rcases h with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · exact impossible a b c hab p q r s _ _ _ _ hp hq hr hs hu hv hw hz h1 h2 h3 h4
  · exact impossible (-a) (-b) (-c) (by simpa using hab) p q r s _ _ _ _
      (weak_neg hp) (weak_neg hq) (weak_neg hr) (weak_neg hs) hu hv hw hz h1 h2 h3 h4

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem bit_pack (f : ℕ → Bool) (n i : ℕ) :
    (pack f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    by_cases he : i = n
    · subst i
      cases hf : f n <;> simp [pack, ih, hf]
    · by_cases h : i < n
      · have h' : i < n+1 := by omega
        cases hf : f n <;> simp [pack, ih, hf, h, h', Ne.symm he]
      · have h' : ¬i < n+1 := by omega
        cases hf : f n <;> simp [pack, ih, hf, h, h', Ne.symm he]

def allowed (pts : ℕ → Pt) (bits : ℕ) (i j k d : ℕ) : Bool :=
  !clash (pts i) (pts j) (pts k) (pts d) (bits.testBit i) (bits.testBit j) (bits.testBit k) (bits.testBit d)

def admissible (pts : ℕ → Pt) (d bits : ℕ) : Bool :=
  allowed pts bits 0 1 2 d && allowed pts bits 0 2 (d-1) d && allowed pts bits 0 1 (d-1) d

def words (pts : ℕ → Pt) : ℕ → List ℕ
  | 0 => [1,2,3,4,5,6]
  | n+1 =>
    ((words pts n).flatMap (fun w => [w, w ||| 2^(n+3)])).filter (admissible pts (n+3))

theorem pack_mem (pts : ℕ → Pt) (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (f : ℕ → Bool)
    (hstart : pack f 3 ∈ [1,2,3,4,5,6]) (n : ℕ) (hw : ∀ i < n+3, weak (val a b c (pts i)) (f i)) :
    pack f (n+3) ∈ words pts n := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    have hprev := ih (fun i hi => hw i (by omega))
    have hallow (i j k d : ℕ) (hi : i < n+4) (hj : j < n+4) (hk : k < n+4) (hd : d < n+4) :
        allowed pts (pack f (n+4)) i j k d = true := by
      simp only [allowed,bit_pack,hi,hj,hk,hd,decide_true,Bool.true_and,
        clash_sound a b c hab _ _ _ _ _ _ _ _ (hw i hi) (hw j hj) (hw k hk) (hw d hd),Bool.not_false]
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨pack f (n+3),hprev,?_⟩, ?_⟩
    · change (pack f (n+3) ||| (if f (n+3) then 2^(n+3) else 0)) ∈ _
      cases hf : f (n+3) <;> simp
    · change admissible pts (n+3) (pack f (n+4)) = true
      simp only [admissible,Bool.and_eq_true]
      exact ⟨⟨hallow _ _ _ _ (by omega) (by omega) (by omega) (by omega),
               hallow _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩,
               hallow _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩

def redSplit (w z : ℕ) : Bool :=
  let label (i : ℕ) := (w.testBit i, z.testBit i)
  label 0 != label 1 && label 0 != label 2 && label 1 != label 2

def blueCount (w z : ℕ) (x y : Bool) : ℕ :=
  ((List.range 18).filter (fun i => w.testBit (i+3) == x && z.testBit (i+3) == y)).length

def sixAt (w z i : ℕ) : Bool :=
  decide (blueCount w z (w.testBit i) (z.testBit i) = 6)

def atMostOne (w z : ℕ) : Bool :=
  decide (¬ (sixAt w z 0 = true ∧ sixAt w z 1 = true) ∧
          ¬ (sixAt w z 0 = true ∧ sixAt w z 2 = true) ∧
          ¬ (sixAt w z 1 = true ∧ sixAt w z 2 = true))

end NecklaceCertificate

namespace NecklaceCertificate

def point (i : ℕ) : Pt := planar_necklace_radial_witness[i]?.getD (0,0)

private theorem pack_start (f : ℕ → Bool) (h : ¬ (f 0 = f 1 ∧ f 1 = f 2)) :
    pack f 3 ∈ [1,2,3,4,5,6] := by
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;>
    simp_all [pack]

def overloaded (w z : ℕ) : Bool := ! redSplit w z || atMostOne w z

private def masks : List ℕ :=
  [349505, 349473, 349345, 348833, 346785, 338593, 305825, 174753,
   699041, 1747617, 436897, 371361, 354977, 350881, 349857, 349601,
   349537, 349521, 349529, 1747618, 349507, 349475, 349347, 348835,
   346787, 338595, 305827, 174755, 699043, 1747619, 436899, 371363,
   354979, 350883, 349859, 349603, 349539, 349523, 349531, 1747620,
   1747628, 1747612, 1747548, 1747292, 1746268, 1742172, 1725788, 1660252,
   349532, 1398108, 1922396, 1791324, 1758556, 1750364, 1748316, 1747804,
   1747676, 1747644, 349533, 1747622, 1747630, 1747614, 1747550, 1747294,
   1746270, 1742174, 1725790, 1660254, 349534, 1398110, 1922398, 1791326,
   1758558, 1750366, 1748318, 1747806, 1747678, 1747646]

set_option maxRecDepth 10000 in
private theorem enumeration : words point 18 = masks := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem all_pairs : (masks.all (fun w => masks.all (overloaded w))) = true := by decide

theorem counts_of_weak (A B C : Fin 2 → ℝ) (hn : ∀ j, A j ≠ 0 ∨ B j ≠ 0)
    (s : ℕ → Fin 2 → Bool)
    (hw : ∀ i < 21, ∀ j, weak (val (A j) (B j) (C j) (point i)) (s i j)) :
    s 0 = s 1 ∨ s 0 = s 2 ∨ s 1 = s 2 ∨
    ∀ i j : Fin 3, ((List.range 18).filter (fun k => decide (s (k+3) = s i.val))).length = 6 →
      ((List.range 18).filter (fun k => decide (s (k+3) = s j.val))).length = 6 → i = j := by
  classical
  by_cases h0 : s 0 = s 1
  · exact Or.inl h0
  by_cases h1 : s 0 = s 2
  · exact Or.inr (Or.inl h1)
  by_cases h2 : s 1 = s 2
  · exact Or.inr (Or.inr (Or.inl h2))
  apply Or.inr; apply Or.inr; apply Or.inr
  have coords (u v : Fin 2 → Bool) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨e,f⟩; funext j; fin_cases j <;> assumption
  have split (j : Fin 2) : ¬ (s 0 j = s 1 j ∧ s 1 j = s 2 j) := by
    have claim : ∀ (u v t : Fin 2 → Bool) (j : Fin 2), u ≠ v → u ≠ t → v ≠ t →
        ¬ (u j = v j ∧ v j = t j) := by decide
    exact claim _ _ _ j h0 h1 h2
  let f (j : Fin 2) (i : ℕ) := s i j
  let w (j : Fin 2) := pack (f j) 21
  have hm (j : Fin 2) : w j ∈ masks := by
    rw [← enumeration]
    exact pack_mem point _ _ _ (hn j) (f j) (pack_start _ (split j)) 18 (fun i hi => hw i hi j)
  have hb (j : Fin 2) (i : ℕ) (hi : i < 21) : (w j).testBit i = s i j := by simp [w,bit_pack,hi,f]
  have rs : redSplit (w 0) (w 1) = true := by
    unfold redSplit
    simp only [hb _ 0 (by decide),hb _ 1 (by decide),hb _ 2 (by decide),Bool.and_eq_true,bne_iff_ne,
      ne_eq]
    exact ⟨⟨fun h => h0 ((coords _ _).mpr (Prod.mk.inj h)), fun h => h1 ((coords _ _).mpr (Prod.mk.inj h))⟩,
      fun h => h2 ((coords _ _).mpr (Prod.mk.inj h))⟩
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_pairs (w 0) (hm 0)) (w 1) (hm 1)
  simp only [overloaded,rs,Bool.not_true,Bool.false_or,atMostOne,decide_eq_true_eq] at H
  have counts (i : Fin 3) : sixAt (w 0) (w 1) i = decide
      (((List.range 18).filter (fun k => decide (s (k+3) = s i.val))).length = 6) := by
    unfold sixAt blueCount
    congr 3
    apply List.filter_congr
    intro k hk
    have := List.mem_range.mp hk
    rw [hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega)]
    have hbool (u v : Bool) : (u == v) = decide (u = v) := by cases u <;> cases v <;> rfl
    simp [coords,hbool]
  intro i j hi hj
  have hi' := counts i
  have hj' := counts j
  rw [hi] at hi'
  rw [hj] at hj'
  fin_cases i <;> fin_cases j <;> simp_all

end NecklaceCertificate

private theorem radial_linear_coordinates (l : StraightLine) (x y : ℝ) :
    l.cut.linear (x,y) = x * l.cut.linear (1,0) + y * l.cut.linear (0,1) := by
  have he : (x, y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rfl

set_option maxRecDepth 20000 in
private theorem radial_singleton_fibers :
    ∀ (r : Fin 3 → Fin 2 → Bool) (o : (Fin 2 → Bool) → Fin 3),
      o (r 0) ≠ o (r 1) → o (r 0) ≠ o (r 2) → o (r 1) ≠ o (r 2) →
      ∃ i j : Fin 3, i ≠ j ∧ (∀ u, o u = o (r i) → u = r i) ∧
        (∀ u, o u = o (r j) → u = r j) := by decide

theorem planar_necklace_radial_witness_no_two_cuts
    (L : Fin 2 → StraightLine) (s : ℕ → Fin 2 → Bool) (owner : (Fin 2 → Bool) → Fin 3)
    (hside : ∀ i < 21, ∀ j, let p : ℤ × ℤ := planar_necklace_radial_witness[i]?.getD (0,0)
        if s i j then 0 ≤ (L j).cut ((p.1 : ℝ), (p.2 : ℝ)) else (L j).cut ((p.1 : ℝ), (p.2 : ℝ)) ≤ 0) :
    ¬ (owner (s 0) ≠ owner (s 1) ∧ owner (s 0) ≠ owner (s 2) ∧ owner (s 1) ≠ owner (s 2) ∧
        ∀ g : Fin 3, ((List.range 18).filter (fun i => decide (owner (s (i+3)) = g))).length = 6) := by
  classical
  rintro ⟨h0,h1,h2,hblue⟩
  let A (j : Fin 2) := (L j).cut.linear (1,0)
  let B (j : Fin 2) := (L j).cut.linear (0,1)
  let C (j : Fin 2) := (L j).cut 0
  have hn (j : Fin 2) : A j ≠ 0 ∨ B j ≠ 0 := by
    by_contra! h
    apply (L j).linear_ne_zero
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [radial_linear_coordinates]
    change x * A j + y * B j = 0
    simp [h.1,h.2]
  have hw (i : ℕ) (hi : i<21) (j : Fin 2) :
      NecklaceCertificate.weak (NecklaceCertificate.val (A j) (B j) (C j) (NecklaceCertificate.point i)) (s i j) := by
    let p := NecklaceCertificate.point i
    have e : (L j).cut ((p.1 : ℝ), (p.2 : ℝ)) = NecklaceCertificate.val (A j) (B j) (C j) p := by
      calc
        _ = (L j).cut.linear ((p.1 : ℝ), (p.2 : ℝ)) + (L j).cut 0 := congrFun (L j).cut.decomp _
        _ = _ := by rw [radial_linear_coordinates]; simp only [NecklaceCertificate.val,A,B,C,mul_comm]
    have h := hside i hi j
    change (if s i j then 0 ≤ (L j).cut ((p.1:ℝ), (p.2:ℝ)) else (L j).cut ((p.1:ℝ), (p.2:ℝ)) ≤ 0) at h
    rw [e] at h
    exact h
  rcases NecklaceCertificate.counts_of_weak A B C hn s hw with e | e | e | bound
  · exact h0 (congrArg owner e)
  · exact h1 (congrArg owner e)
  · exact h2 (congrArg owner e)
  let red (i : Fin 3) := s i.val
  obtain ⟨i,j,hij,hi,hj⟩ := radial_singleton_fibers red owner h0 h1 h2
  have quota (k : Fin 3) (hk : ∀ u, owner u = owner (red k) → u = red k) :
      ((List.range 18).filter (fun t => decide (s (t+3) = s k.val))).length = 6 := by
    rw [← hblue (owner (red k))]
    congr 1
    apply List.filter_congr
    intro t _
    apply decide_eq_decide.mpr
    exact ⟨fun h => congrArg owner h, hk _⟩
  exact hij (bound i j (quota i hi) (quota j hj))
