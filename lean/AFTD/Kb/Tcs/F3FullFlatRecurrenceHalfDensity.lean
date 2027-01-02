import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3ExtremalFlat
import AFTD.Kb.Tcs.F3InnerFull

/-!
# f3_full_flat_recurrence_half_density

Topic: combinatorics   Node: a977fa485845

Provenance: original. Related work: AFTD OP-4857, f3_rigidity_one_extra and TriF.near_plane. Luna, Ganesh and Stevens, arXiv:2612.49715, Table 1 and §6. Croot, arXiv:math/0607208, Theorem 1 on minimizers of progressions. This recurrence and full-flat assertion are proposed here.

For all natural numbers n, d, y with d < n and 2y ≤ 3^d, put Q = 3^d and write M(k,s) for f3_max_lines k s. Then M(n,Q+y) equals Q(Q−1)/6 plus the maximum of M(d,b) + M(d,y−b) + b(y−b) over integers b from 0 to y inclusive. Moreover for every finite set S of Q+y points in (Fin n → ZMod 3) with f3_line_count S = M(n,Q+y), there are an additive subgroup H of that space of cardinality Q and a point a of the space such that z+a belongs to S for every z in H.
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriEnd
variable {d n y m : ℕ}

theorem ceiling (A : Finset (V n)) (size : A.card = m) :
    f3_line_count A ≤ f3_max_lines n m :=
  le_sup (f:=f3_line_count) (mem_powersetCard.mpr ⟨subset_univ A,size⟩)

theorem attain (h : m ≤ 3^n) :
    ∃ A : Finset (V n), A.card = m ∧ f3_line_count A = f3_max_lines n m := by
  obtain ⟨B,hb⟩ := take_size n m h
  obtain ⟨A,ha,e⟩ := exists_mem_eq_sup ((univ : Finset (V n)).powersetCard m)
    ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hb⟩⟩ f3_line_count
  exact ⟨A,(mem_powersetCard.mp ha).2,e.symm⟩

theorem strong (hn : d < n) {S : Finset (V n)} (s : S.card = m)
    (e : f3_line_count S = f3_max_lines n m)
    (R : Finset (V (d+1))) (r : R.card = S.card) : wt R ≤ wt S := by
  obtain ⟨U,su,wu⟩ := embed R n hn
  have h := ceiling U (su.trans (r.trans s))
  rw [wt_lines,wt_lines] at wu
  rw [wt_lines,wt_lines]
  omega

theorem base (d : ℕ) : 3^d * (3^d-1) + 3^d = (3^d)^2 := by
  rw [Nat.mul_sub,mul_one,pow_two]
  have h : 0 < 3^d := by positivity
  have hh := Nat.mul_le_mul_left (3^d) (show 1 ≤ 3^d from h)
  rw [mul_one] at hh
  omega

theorem upper (d y : ℕ) (hy : 2*y ≤ 3^d) (n : ℕ) :
    f3_max_lines n (3^d+y) ≤ 3^d*(3^d-1)/6 + (range (y+1)).sup
      (fun b => f3_max_lines d b + f3_max_lines d (y-b) + b*(y-b)) := by
  have fit : 3^d+y ≤ 3^(d+1) := by rw [pow_succ]; omega
  obtain ⟨S,s,e⟩ := attain fit
  have max : f3_max_lines n (3^d+y) ≤ f3_line_count S := by
    unfold f3_max_lines
    apply Finset.sup_le
    intro U hu
    have u := (mem_powersetCard.mp hu).2
    obtain ⟨R,r,h⟩ := f3_line_count_compress (d+1) U (u.trans_le fit)
    exact h.trans ((ceiling R (r.trans u)).trans_eq e.symm)
  apply max.trans
  obtain ⟨v,i,hv,h⟩ := f3_inner_full hy S s (strong (Nat.lt_succ_self d) s e)
  obtain ⟨A,B,C,a,sz,w⟩ := split_at S hv i
  rw [h] at a
  have c : C.card = y-B.card := by omega
  have z := le_sup (s:=range (y+1))
    (f:=fun b => f3_max_lines d b + f3_max_lines d (y-b) + b*(y-b))
    (show B.card ∈ range (y+1) from mem_range.mpr (by omega))
  rw [← c] at z
  have ah := wt_sq A
  rw [a] at ah
  rw [wt_lines S,wt_lines B,wt_lines C,mul_assoc 6] at w
  have hb := ceiling B rfl
  have hc := ceiling C rfl
  have := base d
  omega

theorem lower (hn : d < n) (hy : 2*y ≤ 3^d) :
    3^d*(3^d-1)/6 + (range (y+1)).sup
      (fun b => f3_max_lines d b + f3_max_lines d (y-b) + b*(y-b)) ≤
    f3_max_lines n (3^d+y) := by
  obtain ⟨b,hb,top⟩ := exists_mem_eq_sup (range (y+1))
    ⟨0,mem_range.mpr (by omega)⟩
    (fun b => f3_max_lines d b + f3_max_lines d (y-b) + b*(y-b))
  have := mem_range.mp hb
  obtain ⟨B,bs,bm⟩ := attain (show b ≤ 3^d by omega)
  obtain ⟨C,cs,cm⟩ := attain (show y-b ≤ 3^d by omega)
  obtain ⟨U,us,uw⟩ := stack B C
  obtain ⟨S,ss,sw⟩ := embed U n hn
  have m := ceiling S (show S.card = 3^d+y by omega)
  rw [top]
  rw [uw,wt_lines S,wt_lines B,wt_lines C,bs,cs,mul_assoc 6] at sw
  have := base d
  omega

end TriEnd

theorem f3_full_flat_recurrence_half_density {n d y : ℕ} (hn : d < n) (hy : 2 * y ≤ 3^d) :
    f3_max_lines n (3^d + y) =
      3^d * (3^d - 1) / 6 +
        (Finset.range (y + 1)).sup (fun b =>
          f3_max_lines d b + f3_max_lines d (y - b) + b * (y - b)) ∧
    ∀ S : Finset (Fin n → ZMod 3), S.card = 3^d + y →
      f3_line_count S = f3_max_lines n (3^d + y) →
      ∃ H : AddSubgroup (Fin n → ZMod 3), ∃ a : Fin n → ZMod 3,
        Nat.card H = 3^d ∧ ∀ z ∈ H, z + a ∈ S := by
  refine ⟨le_antisymm (TriEnd.upper d y hy n) (TriEnd.lower hn hy),?_⟩
  intro S hs e
  exact f3_extremal_flat hn hy S hs (TriEnd.strong hn hs e)
