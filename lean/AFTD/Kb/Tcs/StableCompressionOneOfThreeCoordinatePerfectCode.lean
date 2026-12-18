import AFTD.Prelude
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# stable_compression_one_of_three_coordinate_perfect_code

Topic: learning   Node: 288e13ebe902

Provenance: original. Related work: Related work: arXiv:2612.23478 (stable sample compression, condition (23)) and arXiv:2205.02792 (no-clash teaching). The case n = 3, p = 1 of the direction from perfect codes to stable compression.

Let X be a finite type (any universe) with Fintype.card X = 3 and let H be a set of functions X → Bool such that for every w : X → Bool there is exactly one c : X → Bool with c ∉ H and hammingDist c w ≤ 1. Then has_stable_sample_compression H 1 holds.
-/

open Finset
namespace PerfectScheme

def digit (x : Fin 7) (b : Bool) := 3^x.val*(if b then 2 else 1)
abbrev Data := Finset (Fin 7 × Bool)
def index (S : Data) := ∑ e∈S,digit e.1 e.2
def bits (x : ℕ) (i : Fin 7) := x.testBit i.val
def out (x : ℕ) (i : Fin 7) := x.testBit (7+i.val)
-- Slot j of the table t (14 bits): the low 7 bits mark the retained examples, the next 7 the prediction.
-- Samples are indexed by seven ternary digits: 0 absent, 1 labelled false, 2 labelled true.
def ans (t j : ℕ) := (t >>> (14*j)) % 16384
def tag (t : ℕ) (S : Data) := ans t (index S)
def keep (t : ℕ) (S : Data) := S.filter (fun e => bits (tag t S) e.1)
def read7 (f : Fin 7 → ℕ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6
lemma all7 (f : Fin 7 → ℕ) : ∑ i,f i=read7 f := by simp [Fin.sum_univ_succ,read7,add_assoc]
def ind (r : ℕ) (p : Fin 7 → Bool) := read7 (fun x => if p x then digit x (bits r x) else 0)
abbrev Verified (t K r : ℕ) (p : Fin 7 → Bool) :=
  (read7 (fun x => if bits (ans t (ind r p)) x then 1 else 0) ≤ K) ∧
    ∀ x : Fin 7, p x=true → out (ans t (ind r p)) x = bits r x ∧
      (bits (ans t (ind r p)) x=false →
        ans t (ind r p - digit x (bits r x)) = ans t (ind r p))
def mems (S : Data) (r : ℕ) (x : Fin 7) := decide ((x,bits r x)∈S)
lemma index_eq {S : Data} {r : ℕ} (h : ∀ e∈S, bits r e.1=e.2) :
    index S=ind r (mems S r) := by
  unfold index ind
  rw [←all7,←sum_filter]
  apply sum_bij (fun e _ => e.1)
  · intro e m
    simp [mems,h e m,m]
  · intro e m f n a
    exact Prod.ext a ((h _ m).symm.trans ((congrArg (bits r) a).trans (h _ n)))
  · intro x hx
    exact ⟨(x,bits r x),of_decide_eq_true (mem_filter.mp hx).2,rfl⟩
  intro e m
  rw [h e m]
lemma one {t K r : ℕ} (cert : ∀ p, Verified t K r p) {S : Data} (h : ∀ e∈S, bits r e.1=e.2) :
    (keep t S).card ≤ K ∧ ∀ e∈S, out (tag t S) e.1=e.2 ∧
      (e∉keep t S → tag t (S.erase e)=tag t S) := by
  have v := cert (mems S r)
  unfold Verified at v
  rw [←index_eq h] at v
  constructor
  · have l : (univ.filter (fun x : Fin 7 => bits (tag t S) x)).card≤K := by
      rw [card_filter,all7]
      exact v.1
    refine le_trans ?_ l
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e m;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    intro e m g n a
    exact Prod.ext a ((h _ (mem_filter.mp m).1).symm.trans ((congrArg (bits r) a).trans
      (h _ (mem_filter.mp n).1)))
  intro e m
  have w : mems S r e.1=true := by simp [mems,h e m,m]
  obtain ⟨a,b⟩ := v.2 e.1 w
  refine ⟨a.trans (h _ m),fun n => ?_⟩
  have z : bits (tag t S) e.1=false :=
    Bool.eq_false_iff.mpr (fun j => n (mem_filter.mpr ⟨m,j⟩))
  have q : index (S.erase e)=index S-digit e.1 (bits r e.1) := by
    rw [h _ m]
    have l := add_sum_erase S (fun e => digit e.1 e.2) m
    unfold index
    omega
  rw [tag,q]
  exact b z
lemma same {t K r : ℕ} (cert : ∀ p, Verified t K r p) {S : Data} (h : ∀ e∈S, bits r e.1=e.2)
    {R : Data} (a : keep t S ⊆ R) (b : R ⊆ S) : tag t R=tag t S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases q : S ⊆ R
    · rw [Subset.antisymm q b]
    obtain ⟨e,m,n⟩ := not_subset.mp q
    have j := (one cert h).2 _ m
    have eq := j.2 (fun k => n (a k))
    have c : keep t (S.erase e) ⊆ R := by
      unfold keep
      rw [eq]
      exact fun z l => a (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp l).1,(mem_filter.mp l).2⟩)
    have l : R⊆S.erase e := fun z u => mem_erase.mpr ⟨fun hz => n (hz ▸ u),b u⟩
    exact (ih (S.erase e) (erase_ssubset m) (fun z u => h _ (mem_of_mem_erase u)) c l).trans eq
/-- A verified table gives a stable scheme for the class of its rows. -/
lemma good {t K : ℕ} (ok : ℕ → Prop) (cert : ∀ r, ok r → ∀ p, Verified t K r p) :
    has_stable_sample_compression {w : Fin 7 → Bool | ∃ r, ok r ∧ w = bits r} K := by
  refine ⟨fun S => out (tag t S),?_⟩
  rintro S ⟨_,⟨r,hr,rfl⟩,h⟩
  exact ⟨fun e m => ((one (cert r hr) h).2 _ m).1,keep t S,filter_subset _ _,(one (cert r hr) h).1,
    fun R a b => congrArg out (same (cert r hr) h a b)⟩
/-- Pull a stable scheme back along a map of coordinates followed by a fixed flip of labels. -/
lemma pull {X Y : Type*} {H : Set (X → Bool)} {k : ℕ}
    (stable : has_stable_sample_compression H k) (f : Y → X) (c : Y → Bool) (K : Set (Y → Bool))
    (incl : ∀ g∈K,∃ h∈H, ∀ y, g y = xor (h (f y)) (c y)) : has_stable_sample_compression K k := by
  classical
  obtain ⟨A,a⟩ := stable
  let F := fun y : Y × Bool => (f y.1,xor y.2 (c y.1))
  refine ⟨fun S y => xor (A (S.image F) (f y)) (c y),?_⟩
  rintro S ⟨g,m,b⟩
  obtain ⟨h,r,hg⟩ := incl g m
  have w : is_realizable_sample H (S.image F) := by
    refine ⟨h,r,?_⟩
    intro e he
    obtain ⟨y,u,rfl⟩ := mem_image.mp he
    have := b _ u
    rw [hg] at this
    simp [F, ←this]
  obtain ⟨q,C,i,l,t⟩ := a _ w
  have p (z : C) : ∃ y∈S, F y=z.val := mem_image.mp (i z.property)
  choose B hb he using p
  refine ⟨fun y u => ?_, univ.image B,?_,?_,?_⟩
  · have this : A (S.image F) (f y.1) = xor y.2 (c y.1) := q _ (mem_image_of_mem F u)
    show xor (A (S.image F) (f y.1)) (c y.1) = y.2
    rw [this]; simp
  · intro y u
    obtain ⟨z,_,rfl⟩ := mem_image.mp u
    exact hb _
  · exact card_image_le.trans (by simpa using l)
  intro R q j
  have s : C⊆R.image F := by
    intro z u
    exact mem_image.mpr ⟨B ⟨z,u⟩,q (mem_image_of_mem _ (mem_univ _)),he _⟩
  have := t _ s (image_subset_image j)
  funext y
  simp only [this]

section code
variable {X : Type*} [Fintype X] {H : Set (X → Bool)}
abbrev Perfect (H : Set (X → Bool)) := ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1
open scoped Classical in
noncomputable def tri (a b c : X) : X → Bool := fun x => decide (x = a ∨ x = b ∨ x = c)
open scoped Classical in
lemma near_iff {u w : X → Bool} {x : X} (h : ∀ y, y ≠ x → u y = w y) : hammingDist u w ≤ 1 := by
  unfold hammingDist
  refine (card_le_card (t := {x}) ?_).trans (by simp)
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy
  by_contra n
  exact hy (h y (by simpa using n))
lemma near_cases {u w : X → Bool} (h : hammingDist u w ≤ 1) : u = w ∨ ∃ x, u x ≠ w x ∧ ∀ y, y ≠ x → u y = w y := by
  by_cases e : u = w
  · exact Or.inl e
  obtain ⟨x, hx⟩ := Function.ne_iff.mp e
  refine Or.inr ⟨x, hx, fun y hy => ?_⟩
  by_contra n
  unfold hammingDist at h
  exact hy (card_le_one.mp h y (by simpa using n) x (by simpa using hx))
/-- Two codewords that agree off two coordinates are equal. -/
lemma sep (hc : Perfect H) {u v : X → Bool} (hu : u ∉ H) (hv : v ∉ H) (a b : X)
    (h : ∀ y, y ≠ a → y ≠ b → u y = v y) : u = v := by
  classical
  let m := Function.update u a (v a)
  have h1 : hammingDist u m ≤ 1 := near_iff (x := a) (fun y hy => by simp [m, hy])
  have h2 : hammingDist v m ≤ 1 := near_iff (x := b) (fun y hy => by
    by_cases e : y = a
    · simp [m, e]
    · simp [m, e, h y e hy])
  exact (hc m).unique ⟨hu, h1⟩ ⟨hv, h2⟩
lemma line (hc : Perfect H) (h0 : (fun _ => false) ∉ H) {a b : X} (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ tri a b c ∉ H := by
  obtain ⟨u, ⟨hu, hd⟩, -⟩ := hc (tri a b b)
  have key : ∀ p q : X, (∀ y, y ≠ p → y ≠ q → u y = false) → u = fun _ => false :=
    fun p q h => sep hc hu h0 p q h
  rcases near_cases hd with e | ⟨x, hx, hy⟩
  · have := key a b (fun y h1 h2 => by rw [e]; simp [tri, h1, h2])
    have := congrFun this a; rw [e] at this; simp [tri] at this
  by_cases xa : x = a
  · have := key a b (fun y h1 h2 => by rw [hy y (xa ▸ h1)]; simp [tri, h1, h2])
    have := congrFun this b; rw [hy b (by rw [xa]; exact hab.symm)] at this; simp [tri] at this
  by_cases xb : x = b
  · have := key a b (fun y h1 h2 => by rw [hy y (xb ▸ h2)]; simp [tri, h1, h2])
    have := congrFun this a; rw [hy a (by rw [xb]; exact hab)] at this; simp [tri] at this
  refine ⟨x, xa, xb, ?_⟩
  have : u = tri a b x := by
    funext y
    by_cases e : y = x
    · subst e
      have : tri a b b y = false := by simp [tri, xa, xb]
      rw [this] at hx
      simpa [tri] using hx
    · rw [hy y e]; simp [tri, e]
  rwa [← this]
lemma third (hc : Perfect H) {a b c d : X} (h1 : tri a b c ∉ H) (h2 : tri a b d ∉ H)
    (ca : c ≠ a) (cb : c ≠ b) : c = d := by
  have := congrFun (sep hc h1 h2 c d (fun y hc hd => by simp [tri, hc, hd])) c
  simpa [tri, ca, cb] using this
omit [Fintype X] in
lemma tri_swap (a b c : X) : tri a b c = tri b a c := by
  funext x; simp only [tri]; congr 1; apply propext; tauto
omit [Fintype X] in
lemma tri_rot (a b c : X) : tri a b c = tri a c b := by
  funext x; simp only [tri]; congr 1; apply propext; tauto
end code
end PerfectScheme

namespace PerfectScheme
def tableThree : ℕ := 0xc103040a0420208082810c103040608101060808400000840210101021018204041820a042020808281040400000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a0410100000000c103040a0420208082810c103040608101060808400000840210101021018204041820a042020808281040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a0410100000000c103040a0420208082810c103040608101060808400000840210101021018204041820a0420208082810404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c103040a0420208082810c103040608101060808400000840210101021018204041820a042020808281040400000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a0410100000000c103040a0420208082810c103040608101060808400000840210101021018204041820a0420208082810404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c103040a0420208082810c103040608101060808400000840210101021018204041820a042020808281040400000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a0410100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c103040a0420208082810c103040608101060808400000840210101021018204041820a042020808281040400000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a041010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003040c1028108082020a043040c1018204041820210000021008404040840608101060828108082020a0410100000000c103040a0420208082810c103040608101060808400000840210101021018204041820a0420208082810404000
set_option maxRecDepth 8192 in
lemma certThree : ∀ r : Fin 7, r.val ≠ 0 → ∀ a b c d e f g : Bool, Verified tableThree 1 r.val ![a,b,c,d,e,f,g] := by
  decide +kernel
end PerfectScheme

namespace PerfectScheme
lemma shift {X : Type*} [Fintype X] {H : Set (X → Bool)} (hc : Perfect H) (c : X → Bool) :
    Perfect {w : X → Bool | (fun y => xor (w y) (c y)) ∈ H} := by
  have hd : ∀ u w : X → Bool, hammingDist (fun y => xor (u y) (c y)) (fun y => xor (w y) (c y)) = hammingDist u w := by
    intro u w
    unfold hammingDist
    congr 1
    ext y
    simp
  intro w
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := hc (fun y => xor (w y) (c y))
  have back : (fun y => xor (xor (u y) (c y)) (c y)) = u := by funext y; simp
  refine ⟨fun y => xor (u y) (c y), ⟨?_, ?_⟩, ?_⟩
  · simpa [Set.mem_setOf_eq] using h1
  · rw [← hd]; simpa using h2
  intro v ⟨hv, hv2⟩
  have := h3 (fun y => xor (v y) (c y)) ⟨hv, by rw [hd]; exact hv2⟩
  funext y
  rw [← this]; simp
end PerfectScheme

theorem stable_compression_one_of_three_coordinate_perfect_code
    {X : Type*} [Fintype X] (hn : Fintype.card X = 3) (H : Set (X → Bool))
    (hc : ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) :
    has_stable_sample_compression H 1 := by
  classical
  obtain ⟨c0, ⟨h0, -⟩, -⟩ := hc (fun _ => false)
  have hs := PerfectScheme.shift hc c0
  set K : Set (X → Bool) := {w | (fun y => xor (w y) (c0 y)) ∈ H} with hK
  have z : (fun _ => false : X → Bool) ∉ K := by simpa [hK] using h0
  obtain ⟨a, b, c, hab, hac, hbc, hu⟩ := Finset.card_eq_three.mp (show (Finset.univ : Finset X).card = 3 by simpa using hn)
  have cov : ∀ x : X, x = a ∨ x = b ∨ x = c := fun x => by
    have := Finset.mem_univ x; rw [hu] at this; simpa using this
  obtain ⟨d, da, db, hd⟩ := PerfectScheme.line hs z hab
  have dc : d = c := by rcases cov d with h | h | h <;> simp_all
  rw [dc] at hd
  have st := PerfectScheme.good (t := PerfectScheme.tableThree) (K := 1) (fun r => r ≠ 0 ∧ r < 7) (by
    intro r hr p
    have h : p = ![p 0,p 1,p 2,p 3,p 4,p 5,p 6] := by funext x; fin_cases x <;> rfl
    rw [h]
    exact PerfectScheme.certThree ⟨r, hr.2⟩ hr.1 _ _ _ _ _ _ _)
  refine PerfectScheme.pull st (fun x => if x = a then 0 else if x = b then 1 else 2) c0 H ?_
  intro g hg
  let u : X → Bool := fun y => xor (g y) (c0 y)
  have hu' : u ∈ K := by simpa [hK, u] using hg
  have n0 : ¬ (u a = false ∧ u b = false ∧ u c = false) := by
    rintro ⟨h1, h2, h3⟩
    apply z
    convert hu' using 1
    funext x; rcases cov x with h | h | h <;> simp [h, h1, h2, h3]
  have n1 : ¬ (u a = true ∧ u b = true ∧ u c = true) := by
    rintro ⟨h1, h2, h3⟩
    apply hd
    convert hu' using 1
    funext x; rcases cov x with h | h | h <;> simp [PerfectScheme.tri, h, h1, h2, h3]
  let r : ℕ := (if u a then 1 else 0) + (if u b then 2 else 0) + (if u c then 4 else 0)
  have hg' : ∀ y, g y = xor (u y) (c0 y) := fun y => by simp [u]
  have hr : (r ≠ 0 ∧ r < 7) ∧ PerfectScheme.bits r 0 = u a ∧ PerfectScheme.bits r 1 = u b ∧ PerfectScheme.bits r 2 = u c := by
    simp only [r]
    cases h1 : u a <;> cases h2 : u b <;> cases h3 : u c <;> simp_all [PerfectScheme.bits] <;> decide
  refine ⟨_, ⟨r, hr.1, rfl⟩, fun y => ?_⟩
  rw [hg' y]
  congr 1
  rcases cov y with h | h | h
  · simp [h, hr.2.1]
  · simp [h, hab.symm, hr.2.2.1]
  · simp [h, hac.symm, hbc.symm, hr.2.2.2]
