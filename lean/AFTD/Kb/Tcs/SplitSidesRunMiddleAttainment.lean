import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# split_sides_run_middle_attainment

Topic: combinatorics   Node: 019f5e8fe2fc

Provenance: helper lemma. OP-3554, a follow-up to the quadratic bound on the problem of arXiv:2612.01710 §6. The forbidden pattern and empty-split convention are those of arXiv:2608.23275 §2. The construction specializes AFTD experiment 60280 to two labels in its short run. Experiments 67448–67450 motivated the six-label description and the lift tests.

For every n at least 8 there exists a 2-weakly compatible finite family S of n²−6n+7 subsets of Fin n, each omitting label zero and having cardinality between 3 and n−3 inclusive.
-/

namespace SplitRun
open Shape Finset

def triangle (t u : ℕ) : Finset (ℕ × ℕ) :=
  (range t).biUnion fun i => (range i).image fun j => (j,i+u)

lemma triangle_card (t u : ℕ) : (triangle t u).card * 2 = t * (t-1) := by
  unfold triangle
  rw [card_biUnion]
  · have he (i : ℕ) : ((range i).image (fun j => (j,i+u))).card = i := by
      rw [card_image_of_injective _ (by intro x y h; simpa using h),card_range]
    simp_rw [he]
    exact sum_range_id_mul_two t
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,h'⟩ := mem_image.mp hj
    simp at h'
    exact h h'.2.symm

lemma triangle_mem (t u a b : ℕ) :
    (a,b) ∈ triangle t u ↔ a+u < b ∧ b < t+u := by
  simp only [triangle,mem_biUnion,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,rfl,rfl⟩
    omega
  · rintro ⟨h,k⟩
    exact ⟨b-u,by omega,a,by omega,rfl,by omega⟩

def ends (m : ℕ) (r : ℕ × Shape) : Finset (ℕ × ℕ) :=
  match r.2 with
  | seg => triangle (m-1) 2
  | gap => triangle m 1
  | pre => (Icc (if r.1 = 16 then 2 else if r.1 = 24 then 1 else 0)
      (if r.1 = 30 then m-1 else m)).image (fun b => (0,b))
  | suf => (Icc (if r.1 = 54 then 1 else 0)
      (if r.1 = 32 then m-2 else if r.1 = 48 then m-1 else m)).image (fun a => (a,m))
  | zero => {(0,0)}
  | full => {(0,m)}
  | tip => {(0,0),(0,1)}

def params (m : ℕ) : Finset ((_ : ℕ × Shape) × ℕ × ℕ) :=
  rows.toFinset.sigma (ends m)

lemma pcard (m : ℕ) (h : 2 ≤ m) :
    (params m).card = m^2 + 6*m + 7 := by
  have cp (a b : ℕ) : ((Icc a b).image (fun j => ((0:ℕ),j))).card = b+1-a := by
    rw [card_image_of_injective _ (by intro x y e; simpa using e),Nat.card_Icc]
  have cs (a b : ℕ) : ((Icc a b).image (fun j => (j,m))).card = b+1-a := by
    rw [card_image_of_injective _ (by intro x y e; simpa using e),Nat.card_Icc]
  rw [params,card_sigma,List.sum_toFinset _ (by decide : rows.Nodup)]
  simp [rows,ends,cp,cs]
  have c : (triangle (m-1) 2).card + (triangle m 1).card + 2*m = m^2 + 1 := by
    have x := triangle_card (m-1) 2
    have y := triangle_card m 1
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2+u-1 = u+1 by omega, Nat.add_sub_cancel] at x
    rw [show 2+u-1 = u+1 by omega] at y
    rw [show 2+u-1 = u+1 by omega]
    nlinarith
  omega

end SplitRun

namespace SplitRun
open Shape Finset

def cap (c : ℕ) : Finset ℕ := (range 6).filter (fun i => c.testBit i)

def runset (n : ℕ) (s : Shape) (a b : ℕ) : Finset ℕ :=
  if s = gap then Ico 6 n \ Ico (a+6) (b+6) else Ico (a+6) (b+6)

lemma express {n a b : ℕ} {r : ℕ × Shape} (hn : 6 ≤ n) (hl : limits r.2 (n-6) a b) :
    (plot n r a b).image Fin.val = cap r.1 ∪ runset n r.2 a b := by
  have hb := hl.2.1
  ext x
  have g : x ∈ (plot n r a b).image Fin.val ↔ x < n ∧ charAt r a b x = true := by
    rw [mem_image]
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨y.isLt,mem_plot.mp h⟩
    · rintro ⟨h,h'⟩
      exact ⟨⟨x,h⟩,mem_plot.mpr h',rfl⟩
  rw [g]
  by_cases hx : x < 6
  · by_cases hs : r.2 = gap <;> simp [cap,runset,mem_Ico,charAt,hx,show x < n by omega,show ¬a+6 ≤ x by omega,
      show ¬6 ≤ x by omega,hs]
  by_cases hs : r.2 = gap
  · simp [cap,runset,mem_Ico,charAt,hx,show 6 ≤ x by omega,hs]
    omega
  · have hne : (r.2 == gap) = false := by simp [hs]
    simp [cap,runset,mem_Ico,charAt,hx,hne,hs]
    omega

def total (m : ℕ) (r : ℕ × Shape) (a b : ℕ) :=
  (cap r.1).card + if r.2 = gap then m-(b-a) else b-a

lemma plot_card {n a b : ℕ} {r : ℕ × Shape} (hn : 6 ≤ n) (hl : limits r.2 (n-6) a b) :
    (plot n r a b).card = total (n-6) r a b := by
  have hb := hl.2.1
  have sub : Ico (a+6) (b+6) ⊆ Ico 6 n := Ico_subset_Ico (by omega) (by omega)
  rw [← card_image_of_injective _ Fin.val_injective,express hn hl,card_union_of_disjoint]
  · unfold runset total
    split
    · rw [card_sdiff_of_subset sub,Nat.card_Ico,Nat.card_Ico]
      simp
    · simp
  · apply disjoint_left.mpr
    intro x hx
    have g := mem_range.mp (mem_filter.mp hx).1
    unfold runset
    split
    · simp [mem_Ico,show ¬6 ≤ x by omega]
    · simp [mem_Ico,show ¬a+6 ≤ x by omega]

end SplitRun

namespace SplitRun
open Shape Finset

set_option maxHeartbeats 1200000 in
lemma info {m : ℕ} (hm : 2 ≤ m) {r : ℕ × Shape} (hr : r ∈ rows) {a b : ℕ} (he : (a,b) ∈ ends m r) :
    limits r.2 m a b ∧ (a < b ∨ a = 0 ∨ b = m) ∧ (r.1.testBit 0 = false) ∧ 3 ≤ total m r a b ∧ total m r a b ≤ m+3 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ends,triangle_mem] at he <;>
    simp [limits,total,Nat.testBit_zero,
      show (cap 0).card = 0 by decide,
      show (cap 32).card = 1 by decide,
      show (cap 16).card = 1 by decide,
      show (cap 48).card = 2 by decide,
      show (cap 24).card = 2 by decide,
      show (cap 56).card = 3 by decide,
      show (cap 52).card = 3 by decide,
      show (cap 28).card = 3 by decide,
      show (cap 42).card = 3 by decide,
      show (cap 38).card = 3 by decide,
      show (cap 54).card = 4 by decide,
      show (cap 14).card = 3 by decide,
      show (cap 46).card = 4 by decide,
      show (cap 30).card = 4 by decide,
      show (cap 62).card = 5 by decide] <;> omega

lemma distinctHeads :
    ∀ r ∈ rows, ∀ t ∈ rows, cap r.1 = cap t.1 → r = t := by decide +kernel

end SplitRun

namespace SplitRun
open Shape Finset

lemma recover {n a b c d : ℕ} (hn : 8 ≤ n) {r t : ℕ × Shape}
    (hr : r ∈ rows) (ht : t ∈ rows)
    (he : (a,b) ∈ ends (n-6) r) (hg : (c,d) ∈ ends (n-6) t)
    (hp : plot n r a b = plot n t c d) : r = t ∧ a = c ∧ b = d := by
  have point (x : ℕ) (hx : x < n) : charAt r a b x = charAt t c d x := by
    rw [Bool.eq_iff_iff]
    exact (mem_plot (x := ⟨x,hx⟩)).symm.trans (by rw [hp,mem_plot])
  have e : cap r.1 = cap t.1 := by
    ext x
    by_cases hx : x < 6
    · have := point x (by omega)
      simp [charAt,hx] at this
      simp [cap,this]
    · simp [cap,hx]
  have et := distinctHeads r hr t ht e
  subst t
  have hm : 2 ≤ n-6 := by omega
  obtain ⟨h₁,u,_⟩ := info hm hr he
  obtain ⟨h₂,v,_⟩ := info hm hr hg
  have both (x : ℕ) (hx : x < n-6) : (a ≤ x ∧ x < b) ↔ (c ≤ x ∧ x < d) := by
    have h := point (x+6) (by omega)
    simp only [charAt,show ¬x+6 < 6 by omega,if_false,Nat.add_le_add_iff_right,
      Nat.add_lt_add_iff_right] at h
    split_ifs at h <;> first | omega | (cases g : (r.2 == gap) <;> simp only [g] at h <;> contradiction)
  obtain ⟨ab,bn,h₁⟩ := h₁
  obtain ⟨cd,dn,h₂⟩ := h₂
  by_cases g : a < b
  · have f := (both a (by omega)).mp ⟨le_rfl,g⟩
    have w := (both c (by omega)).mpr ⟨le_rfl,by omega⟩
    have x := both (b-1) (by omega)
    have y := both (d-1) (by omega)
    exact ⟨rfl,by omega,by omega⟩
  have gd : c = d := by
    by_contra hd
    have := both c (by omega)
    omega
  refine ⟨rfl,?_⟩
  cases h : r.2 <;> simp only [h] at h₁ h₂ he hg <;>
    simp [ends,h,triangle_mem] at he hg <;> omega
end SplitRun

namespace SplitRun

def middle (n : ℕ) : Finset (Finset (Fin n)) :=
  (params (n-6)).image fun p => plot n p.1 p.2.1 p.2.2

lemma middle_info {n : ℕ} (hn : 8 ≤ n) :
    (middle n).card = (n-6)^2 + 6*(n-6) + 7 ∧
    (∀ B ∈ middle n, (⟨0,by omega⟩ : Fin n) ∉ B ∧ 3 ≤ B.card ∧ B.card ≤ n-3) ∧
    (∀ B ∈ middle n, ∃ r ∈ rows, ∃ a b, limits r.2 (n-6) a b ∧ B = plot n r a b) := by
  have hm : 2 ≤ n-6 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [middle,← pcard _ hm,Finset.card_image_iff]
    rintro ⟨r,a,b⟩ hr ⟨t,c,d⟩ ht hp
    simp only [Finset.mem_coe, params,Finset.mem_sigma,List.mem_toFinset] at hr ht
    obtain ⟨rfl,rfl,rfl⟩ := recover hn hr.1 ht.1 hr.2 ht.2 hp
    rfl
  · intro B hb
    obtain ⟨⟨r,a,b⟩,h,rfl⟩ := Finset.mem_image.mp hb
    simp only [params,Finset.mem_sigma,List.mem_toFinset] at h
    obtain ⟨hl,_,hz,h₁,h₂⟩ := info hm h.1 h.2
    change _ ∉ plot n r a b ∧ _ ≤ (plot n r a b).card ∧ (plot n r a b).card ≤ _
    rw [plot_card (by omega) hl]
    exact ⟨by simp [mem_plot,charAt,hz],h₁,by omega⟩
  · intro B hb
    obtain ⟨⟨r,a,b⟩,h,rfl⟩ := Finset.mem_image.mp hb
    simp only [params,Finset.mem_sigma,List.mem_toFinset] at h
    exact ⟨r,h.1,a,b,(info hm h.1 h.2).1,rfl⟩
end SplitRun

theorem split_sides_run_middle_attainment (n : ℕ) (hn : 8 ≤ n) :
    ∃ S : Finset (Finset (Fin n)), (∀ B ∈ S,
      (⟨0, by omega⟩ : Fin n) ∉ B ∧ 3 ≤ B.card ∧ B.card ≤ n - 3) ∧
      split_sides_two_weakly_compatible S ∧ S.card = n^2 - 6*n + 7 := by
  obtain ⟨hcard,hb,hc⟩ := SplitRun.middle_info hn
  refine ⟨SplitRun.middle n,hb,split_sides_run_compatibility (by omega) _ hc,?_⟩
  have h' : 6*n ≤ n^2 := by nlinarith
  have eq : (n-6)^2 + 6*(n-6) + 6*n = n^2 := by
    have he : n-6+6 = n := by omega
    conv => rhs; rw [← he]
    nlinarith
  omega
