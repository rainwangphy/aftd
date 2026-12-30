import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_eight_subset_obstruction

Topic: combinatorics   Node: 7889195c7280

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Section 5. Barrier to the variation test in state/campaigns/op_4489_tolerance_additivity/phase.md, experiment 92055. This concerns only sign cycles and makes no geometric assertion.

An admissible weighted collection of eight-color sign cycles makes 250 grants. For every nonconstant subset test up to rotation and complementation all eight translates avoid ties at the vertices and together incur at most 166 sign changes, violating the proposed three-halves estimate for this test family.
-/

set_option maxHeartbeats 3000000
namespace EightCycles

abbrev Row := Nat × List Int
abbrev Mix := List (Nat × List Row)

def edges (rs : List Row) := rs.zip (rs.drop 1 ++ rs.take 1)

def after (r : Row) := r.2.drop r.1 ++ r.2.take r.1

def localCheck (r s : Row) : Bool :=
  let z := (after r).zip s.2
  r.2.length == 8 && decide (1 ≤ r.1 ∧ r.1 < 8) && r.2.sum == 0 &&
  (r.2.take r.1).all (fun x => decide (0 < x)) &&
  decide (2 ≤ (r.2.filter (fun x => decide (x < 0))).length) &&
  z.all (fun a => !(decide (a.1 < 0 ∧ 0 < a.2)) ||
    decide (2 ≤ (z.filter (fun b => decide (b.1*a.2 < b.2*a.1))).length))

def admissible (m : Mix) : Bool :=
  m.all fun c => c.1 != 0 && !c.2.isEmpty &&
    (edges c.2).all fun e => localCheck e.1 e.2

def grants (m : Mix) : Nat := (m.map (fun c => c.1 * (c.2.map Prod.fst).sum)).sum

def shift (b u k : Nat) : Nat := u / b^k + (u % b^k) * b^(8-k)

def nonconstant (b u : Nat) : Bool := u % ((b^8-1)/(b-1)) != 0

def representative (b u : Nat) : Bool :=
  nonconstant b u && (List.range 8).all fun k =>
    let j := shift b u k
    decide (u ≤ j ∧ u+j < b^8)

def rowPairs (m : Mix) : List (List Int × List Int) :=
  m.flatMap fun c => (edges c.2).flatMap fun e =>
    List.replicate c.1 (after e.1, e.2.2)

def base : Nat := 2^64
def top : Nat := 2^63
def unit (n : Nat) : Nat := (base^n - 1) / (base-1)

def packed (j : Nat) : List (List Int) → Int
  | [] => 0
  | x :: xs => x[j]?.getD 0 + (base : Int) * packed j xs

def packedDot (xs : List (List Int)) (b u : Nat) : Int :=
  ((List.range 8).map (fun j => packed j xs * (↑(u / b^j % b) : Int))).sum

def mask (xs : List (List Int)) (b u off : Nat) : Nat :=
  let z := (packedDot xs b u + ↑(off * unit xs.length)).toNat
  (z &&& (top * unit xs.length)) / top

def trial (m : Mix) (b u : Nat) : Nat :=
  let e := rowPairs m
  let x := mask (e.map Prod.fst) b u top
  let y := mask (e.map Prod.snd) b u top
  let z := mask (e.map Prod.snd) b u (top-1)
  if y = z then (x ^^^ y) % (base-1) else base

def checkPacked (m : Mix) (b limit u : Nat) : Bool :=
  !(representative b u) || decide (((List.range 8).map (fun k => trial m b (shift b u k))).sum ≤ limit)

end EightCycles
namespace EightCycles

theorem andPair (x y : Nat) (hx : x < base) (a b : Nat) (ha : a < base) :
    ((x+base*y) &&& (a+base*b)) = (x &&& a) + base*(y &&& b) := by
  unfold base at hx ha ⊢
  have p : 0 < (2:ℕ)^64 := by decide
  rw [← Nat.mod_add_div ((x+2^64*y) &&& (a+2^64*b)) (2^64),
    Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.zero_add]

theorem xorPair (x y : Nat) (hx : x < base) (a b : Nat) (ha : a < base) :
    ((x+base*y) ^^^ (a+base*b)) = (x ^^^ a) + base*(y ^^^ b) := by
  unfold base at hx ha ⊢
  have p : 0 < (2:ℕ)^64 := by decide
  rw [← Nat.mod_add_div ((x+2^64*y) ^^^ (a+2^64*b)) (2^64),
    Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.zero_add]

theorem andTop (x : Nat) (hx : x < base) :
    (x &&& top) = (if top ≤ x then top else 0) := by
  unfold top
  have p : 0 < (2:ℕ)^63 := by decide
  rw [← Nat.mod_add_div (x &&& 2^63) (2^63), Nat.and_mod_two_pow, Nat.and_div_two_pow,
    Nat.mod_self, Nat.and_zero, Nat.zero_add, Nat.div_self p]
  split
  · rename_i h
    have hq : x / 2^63 = 1 :=
      Nat.div_eq_of_lt_le (by simpa only [Nat.one_mul] using h) hx
    rw [hq, Nat.and_self, Nat.mul_one]
  · rename_i h
    rw [Nat.div_eq_of_lt (lt_of_not_ge h), Nat.zero_and, Nat.mul_zero]

end EightCycles
namespace EightCycles

def linearTest (b u : Nat) (x : List Int) : Int :=
  ((List.range 8).map (fun j => (x[j]?.getD 0) * (↑(u / b^j % b) : Int))).sum

def safe (x : List Int) : Bool :=
  decide (x.length = 8) && x.all (fun v => decide (|v| ≤ 2^55))

private theorem sum_bound (f : Nat → Int) (hf : ∀ j, |f j| ≤ 2^56) (l : List Nat) :
    |(l.map f).sum| ≤ (l.length : Int) * 2^56 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * _) (2^56 : Int)]
    exact (abs_add_le _ _).trans (add_le_add (hf j) ih)

theorem bound (x : List Int) (hx : safe x = true) (b u : Nat) (hb0 : 0 < b) (hb : b ≤ 3) :
    -(2^61 : Int) ≤ linearTest b u x ∧ linearTest b u x ≤ 2^61 := by
  simp only [safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx
  apply abs_le.mp
  unfold linearTest
  refine (sum_bound _ ?_ (List.range 8)).trans ?_
  · intro j
    have hxj : |x[j]?.getD 0| ≤ (2^55 : Int) := by
      by_cases h : j < x.length
      · rw [List.getElem?_eq_getElem h]
        exact hx.2 _ (List.getElem_mem h)
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have hm := Nat.mod_lt (u / b^j) hb0
    have hc : (↑(u / b^j % b) : Int) ≤ 2 := by omega
    have hz : (0 : Int) ≤ ↑(u / b^j % b) := by positivity
    rw [abs_mul, abs_of_nonneg hz]
    exact (mul_le_mul hxj hc hz (by positivity)).trans (by norm_num)
  · rw [List.length_range]
    norm_num

theorem dot_cons (x : List Int) (xs : List (List Int)) (b u : Nat) :
    packedDot (x::xs) b u = linearTest b u x + (base : Int)*packedDot xs b u := by
  unfold packedDot linearTest
  generalize List.range 8 = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, ih, packed]
    ring

theorem dot_nil (b u : Nat) : packedDot [] b u = 0 := by
  unfold packedDot
  generalize List.range 8 = l
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.map_cons, List.sum_cons, ih, packed, zero_mul, zero_add]

theorem unit_succ (n : Nat) : unit (n+1) = 1+base*unit n := by
  have step (k : Nat) (hk : base^k = (base-1)*unit k + 1) :
      unit (k+1) = 1+base*unit k ∧ base^(k+1) = (base-1)*unit (k+1) + 1 := by
    have hb : 1 ≤ base := by decide
    have he : base^(k+1) = (base-1)*(1+base*unit k)+1 := by
      calc
        base^(k+1) = ((base-1)*unit k + 1)*((base-1)+1) := by
          rw [pow_succ, hk, Nat.sub_add_cancel hb]
        _ = (base-1)*(1+((base-1)+1)*unit k)+1 := by ring
        _ = _ := by rw [Nat.sub_add_cancel hb]
    have hu : unit (k+1) = 1+base*unit k := by
      change (base^(k+1)-1)/(base-1) = 1+base*unit k
      rw [he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]
    exact ⟨hu, by rw [hu, he]⟩
  suffices hn : base^n = (base-1)*unit n + 1 from (step n hn).1
  induction n with
  | zero => decide
  | succ n ih => exact (step n ih).2

end EightCycles
namespace EightCycles
set_option maxHeartbeats 3000000

def flags (b u d : Nat) : List (List Int) → Nat
  | [] => 0
  | x :: xs => (if (d : Int) ≤ linearTest b u x then 1 else 0) + base * flags b u d xs

theorem unpack (xs : List (List Int)) (h : xs.all safe = true)
    (b u d : Nat) (hb0 : 0 < b) (hb : b ≤ 3) (hd : d ≤ 1) :
    0 ≤ packedDot xs b u + ↑((top-d)*unit xs.length) ∧
    ((packedDot xs b u + ↑((top-d)*unit xs.length)).toNat &&& (top*unit xs.length)) =
      top * flags b u d xs := by
  induction xs with
  | nil => simp [dot_nil,unit,flags]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hn,he⟩ := ih h.2
    let z := linearTest b u x + (↑(top-d) : Int)
    let w := packedDot xs b u + (↑((top-d)*unit xs.length) : Int)
    have hbnd := bound x h.1 b u hb0 hb
    have hz : 0 ≤ z ∧ z.toNat < base ∧ (top ≤ z.toNat ↔ (d:Int) ≤ linearTest b u x) := by
      unfold z top base
      norm_num
      omega
    have eq : packedDot (x::xs) b u + ↑((top-d)*unit (x::xs).length) =
        z + (base:Int) * w := by
      rw [dot_cons,List.length_cons,unit_succ]
      unfold z w
      push_cast
      ring
    rw [eq]
    refine ⟨add_nonneg hz.1 (mul_nonneg (by positivity) hn),?_⟩
    have nat : (z + (base:Int)*w).toNat = z.toNat + base*w.toNat := by
      rw [Int.toNat_add hz.1 (mul_nonneg (by positivity) hn), Int.toNat_mul (by positivity) hn,
        Int.toNat_natCast]
    rw [nat,List.length_cons,unit_succ,
      show top*(1+base*unit xs.length) = top+base*(top*unit xs.length) by ring,
      andPair _ _ hz.2.1 _ _ (by decide),andTop _ hz.2.1,if_congr hz.2.2 rfl rfl]
    change _ + base * ((packedDot xs b u + ↑((top-d)*unit xs.length)).toNat &&& _) = _
    rw [he,flags]
    split <;> ring

theorem mask_flags (xs : List (List Int)) (h : xs.all safe = true)
    (b u d : Nat) (hb0 : 0 < b) (hb : b ≤ 3) (hd : d ≤ 1) :
    mask xs b u (top-d) = flags b u d xs := by
  simp only [mask, (unpack xs h b u d hb0 hb hd).2]
  exact Nat.mul_div_cancel_left _ (by decide)

theorem noTies (xs : List (List Int)) (b u : Nat) :
    flags b u 0 xs = flags b u 1 xs ↔ ∀ x ∈ xs, linearTest b u x ≠ 0 := by
  induction xs with
  | nil => simp [flags]
  | cons x xs ih =>
    simp only [List.forall_mem_cons,← ih,flags]
    unfold base
    split_ifs <;> norm_num <;> omega

def flips (b u : Nat) : List (List Int × List Int) → Nat
  | [] => 0
  | (x,y)::es => (if (0 ≤ linearTest b u x ↔ 0 ≤ linearTest b u y) then 0 else 1) +
      flips b u es

theorem countFlips (es : List (List Int × List Int)) (b u : Nat)
    (h : es.length < base-1) :
    flips b u es ≤ es.length ∧
    ((flags b u 0 (es.map Prod.fst)) ^^^ (flags b u 0 (es.map Prod.snd))) % (base-1) =
      flips b u es := by
  induction es with
  | nil => simp [flags,flips]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [List.length_cons] at h
    obtain ⟨hl,he⟩ := ih (by omega)
    have hf : flips b u ((x,y)::es) ≤ es.length+1 := by rw [flips]; split <;> omega
    refine ⟨hf,?_⟩
    simp only [List.map_cons,flags,Int.natCast_zero]
    rw [xorPair _ _ (by split <;> decide) _ _ (by split <;> decide)]
    have eq : ∀ n m : Nat, (n + base*m) % (base-1) = (n + m % (base-1)) % (base-1) := by
      intro n m
      rw [Nat.add_mod, Nat.mul_mod, show base%(base-1) = 1 by decide,one_mul,
        Nat.add_mod_mod, Nat.mod_add_mod]
    rw [eq,he]
    rw [← Nat.mod_eq_of_lt (hf.trans_lt h),flips]
    split_ifs <;> first | rfl | tauto

end EightCycles
namespace EightCycles

def fits (m : Mix) : Prop :=
  (rowPairs m).length < base-1 ∧ ((rowPairs m).map Prod.fst).all safe = true ∧
    ((rowPairs m).map Prod.snd).all safe = true

def budget (m : Mix) (b u L : Nat) : Prop :=
  (∀ k < 8, ∀ x ∈ (rowPairs m).map Prod.snd, linearTest b (shift b u k) x ≠ 0) ∧
  ((List.range 8).map (fun k => flips b (shift b u k) (rowPairs m))).sum ≤ L

theorem certify (m : Mix) (b u L : Nat) (hb0 : 0 < b) (hb : b ≤ 3)
    (hL : L < base) (hf : fits m) (hu : representative b u = true)
    (hc : checkPacked m b L u = true) : budget m b u L := by
  simp only [checkPacked,hu,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hc
  have a (k : Nat) (hk : k < 8) : trial m b (shift b u k) < base := by
    have hm : trial m b (shift b u k) ∈
        (List.range 8).map (fun i => trial m b (shift b u i)) :=
      List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
    exact lt_of_le_of_lt (List.le_sum_of_mem hm) (hc.trans_lt hL)
  have e (k : Nat) (hk : k < 8) :
      (∀ x ∈ (rowPairs m).map Prod.snd, linearTest b (shift b u k) x ≠ 0) ∧
      trial m b (shift b u k) = flips b (shift b u k) (rowPairs m) := by
    have h := a k hk
    let v := shift b u k
    have x := mask_flags _ hf.2.1 b v 0 hb0 hb (by decide)
    have y := mask_flags _ hf.2.2 b v 0 hb0 hb (by decide)
    have z := mask_flags _ hf.2.2 b v 1 hb0 hb (by decide)
    simp only [Nat.sub_zero,v] at x y z
    simp only [trial,x,y,z] at h ⊢
    split at h
    · rename_i eq
      rw [if_pos eq]
      exact ⟨(noTies _ b v).mp eq, (countFlips _ b v hf.1).2⟩
    · exact (lt_irrefl _ h).elim
  refine ⟨fun k hk => (e k hk).1,?_⟩
  have ee : (List.range 8).map (fun k => flips b (shift b u k) (rowPairs m)) =
      (List.range 8).map (fun k => trial m b (shift b u k)) := by
    apply List.map_congr_left
    exact fun k hk => (e k (List.mem_range.mp hk)).2.symm
  rw [ee]
  exact hc

end EightCycles

namespace EightCycles
def binaryCycles : Mix :=
  [(10, [(6, [13455488, 77675276864, 542560000, 945356544, 13021440, 888930304, -79700760000, -377840640])]),
    (2, [(6, [1153800, 38460, 5927968, 6831778, 6645888, 71792, -919011, -19750675])]),
    (3, [(5, [27986800, 343747871, 209901, 26115042816, 268953148, -22863500127, 211650175, -4104090584]),
    (5, [868, 32798, 4092, 94302, 136214, -915270, 18647306, -18000310]),
    (6, [8443605, 3282873624, 770619683, 27019536, 24767908, 1765276352, -2737831936, -3141168772])]),
    (1, [(5, [125368768, 60092928, 3384956736, 607936, 401856, -2784400000, -801907200, 14878976]),
    (5, [597800, 2818200, 24552158400, 170800, 3416000, 21862400, -24518851456, -62172144]),
    (6, [11564, 2537, 1357, 717853, 161896, 159536, -643572, -411171]),
    (6, [936684, 2419767, 9757125000, 227614212, 2966166, 219262113, -519169014, -9691154928])]),
    (12, [(4, [85472, 14444768, 73847808, 219022, -346671, 26929022, 26929022, -142108443]),
    (3, [27671966, 1169238, 16710359750, -26105374802, 655163026, 1909755400, 6850175696, -48920274])]),
    (1, [(1, [7684, -21739328, 113000, 904000, 10297125, 130628, 26931064, -16644173]),
    (5, [5467, 77, 3003, 9625, 11088, 224532, -118656, -135136]),
    (6, [549097245, 169005, 2965, 3228885, 183830, 142320, -269233800, -283590450]),
    (6, [936684, 2419767, 9757125000, 227614212, 2966166, 219262113, -519169014, -9691154928]),
    (6, [981504, 2201, 290816, 290816, 3596363, 40896, -2637936, -2564660])])]

end EightCycles
open EightCycles
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

/-- An admissible weighted collection of eight-color sign cycles makes 250 grants. For every nonconstant subset test up to rotation and complementation all eight translates avoid ties at the vertices and together incur at most 166 sign changes, violating the proposed three-halves estimate for this test family. -/
theorem alternating_tverberg_eight_subset_obstruction :
    ∃ m : Mix, admissible m = true ∧ grants m = 250 ∧
      ∀ u : ℕ, u < 2^8 → representative 2 u = true → budget m 2 u 166 := by
  have fit : fits binaryCycles := by unfold fits; decide +kernel
  have table : ∀ i : Fin 16, ∀ j : Fin 16,
      checkPacked binaryCycles 2 166 (16*i.val+j.val) = true := by decide +kernel
  refine ⟨binaryCycles, by decide +kernel, by decide +kernel, ?_⟩
  intro u hu rep
  apply certify _ _ _ _ (by decide) (by decide) (by decide) fit rep
  norm_num at hu
  have h := table ⟨u/16,by omega⟩ ⟨u%16,by omega⟩
  change checkPacked binaryCycles 2 166 (16*(u/16)+u%16) = true at h
  rwa [Nat.div_add_mod] at h
