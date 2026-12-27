import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.HammingCloseSkewSystem
import AFTD.Kb.Tcs.Op1859CloseSkewBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# hypercube_rips_top_boundary_restrict

Topic: combinatorics   Node: 533f0d9d7be8

Provenance: original. Related work: OP-4251, proposed here. Compare arXiv:2309.06222 Section 4 and Non-Example 7.4, arXiv:2611.20820 Theorem 1.3 and Section 5.7.

For n>r≥1, any subset Y of the binary n-cube, any field and any linear order on the cube, if a chain on Rips faces with 2^r+1 vertices has boundary supported on Y, there is a chain of the same size on faces in Y with the identical boundary. Thus inclusion into the full cube is injective on homology in degree 2^r−1.
-/

namespace RipsGate
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {K : Type*} [CommRing K]

def cone (v : V) (c : Finset V → K) (s : Finset V) : K :=
  if v ∈ s then sgn K v (s.erase v) * c (s.erase v) else 0

theorem cut_cone (v : V) (c : Finset V → K) (hc : ∀ s, v ∈ s → c s = 0) :
    cut v (cone v c) = c := by
  ext s
  by_cases h : v ∈ s
  · simp [cut,h,hc s h]
  · simp [cut,cone,h,Finset.erase_insert h, ← mul_assoc,signSq]

theorem cut_inj (v : V) (c : Finset V → K) (s : Finset V) (hv : v ∈ s)
    (hc : cut v c (s.erase v) = 0) : c s = 0 := by
  have h := congrArg (fun x => sgn K v (s.erase v) * x) hc
  simpa only [cut, if_pos (Finset.notMem_erase v s), insert_erase hv, ← mul_assoc,signSq,one_mul,mul_zero] using h

theorem bd_add (c d : Finset V → K) :
    simplicial_boundary (c + d) = simplicial_boundary c + simplicial_boundary d := by
  ext s
  simp only [simplicial_boundary, Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]

private theorem bd_cone (v : V) (c : Finset V → K) (s : Finset V) (hv : v ∉ s) :
    simplicial_boundary (cone v c) s = c s := by
  unfold simplicial_boundary
  rw [Finset.sum_eq_single v]
  · simp only [cone,hv, if_true,mem_insert_self,Finset.erase_insert hv]
    change sgn K v s * (sgn K v s * c s) = c s
    rw [← mul_assoc,signSq,one_mul]
  · intro w _ hw
    simp [cone,Ne.symm hw,hv]
  · simp
end RipsGate

namespace RipsGate
open Finset
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]
abbrev Cell (n : ℕ) := Finset (Fin n → Bool)
def supported (r m : ℕ) (W : Cell n) (c : Cell n → K) : Prop :=
  ∀ s, c s ≠ 0 → s ⊆ W ∧ s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ r
def link (r : ℕ) (W : Cell n) (v : Fin n → Bool) : Cell n :=
  (W.erase v).filter (fun x => hammingDist v x ≤ r)
def small (r d : ℕ) (W : Cell n) : Prop :=
  ∀ (k : ℕ) (v w : Fin k → Fin n → Bool), (∀ i, v i ∈ W ∧ w i ∈ W) →
    hamming_close_skew_system r v w → k ≤ d

theorem su_bd {W : Cell n} {m : ℕ} {c : Cell n → K}
    (hc : supported r (m+1) W c) : supported r m W (simplicial_boundary c) := by
  intro s hs
  obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  by_cases hv' : v ∈ s
  · simp [hv'] at hv
  have hn : c (insert v s) ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨h1,h2,h3⟩ := hc _ hn
  rw [Finset.card_insert_of_notMem hv'] at h2
  have hi := Finset.subset_insert v s
  exact ⟨hi.trans h1, by omega, fun x hx y hy => h3 x (hi hx) y (hi hy)⟩

theorem su_cone {W : Cell n} {m : ℕ} {c : Cell n → K} {v : Fin n → Bool}
    (hv : v ∈ W) (hc : supported r m (link r W v) c) :
    supported r (m+1) W (cone v c) := by
  intro s hs
  have hvs : v ∈ s := by by_contra h; simp [cone,h] at hs
  have hn : c (s.erase v) ≠ 0 := by intro h; simp [cone,h] at hs
  obtain ⟨h1,h2,h3⟩ := hc _ hn
  have hi := (h1.trans (Finset.filter_subset _ _)).trans (Finset.erase_subset _ _)
  have hclose (x) (hx : x ∈ s.erase v) := (mem_filter.mp (h1 hx)).2
  rw [← insert_erase hvs]
  refine ⟨insert_subset hv hi, by rw [card_insert_of_notMem (notMem_erase _ _),h2], ?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
  · simp
  · exact hclose _ hy
  · rw [hammingDist_comm]; exact hclose _ hx
  · exact h3 _ hx _ hy

theorem su_cut {W : Cell n} {m : ℕ} {c : Cell n → K} (v : Fin n → Bool)
    (hc : supported r (m+1) W c) : supported r m (link r W v) (cut v c) := by
  intro s hs
  by_cases hv : v ∈ s
  · simp [cut,hv] at hs
  have hn : c (insert v s) ≠ 0 := by intro h; simp [cut,h] at hs
  obtain ⟨h1,h2,h3⟩ := hc _ hn
  rw [card_insert_of_notMem hv] at h2
  have hi := Finset.subset_insert v s
  refine ⟨?_,by omega,fun x hx y hy => h3 x (hi hx) y (hi hy)⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,h1 (hi hx)⟩,
    h3 _ (mem_insert_self _ _) x (hi hx)⟩

theorem shrink {W : Cell n} {m : ℕ} {c b : Cell n → K} {v : Fin n → Bool}
    (hv : v ∈ W) (hc : supported r m W c)
    (hb : supported r m (link r W v) b) (he : simplicial_boundary b = cut v c) :
    supported r m (W.erase v) (c + simplicial_boundary (cone v b)) := by
  have hz : cut v (c + simplicial_boundary (cone v b)) = 0 := by
    funext s
    have eq := bd_cut v (cone v b) s
    rw [cut_cone _ _ (fun t ht => by
      by_contra hf
      exact (notMem_erase _ _) (Finset.mem_filter.mp ((hb t hf).1 ht)).1),he] at eq
    change cut v (c + simplicial_boundary (cone v b)) s = 0
    rw [show cut v (c + simplicial_boundary (cone v b)) s =
      cut v c s + cut v (simplicial_boundary (cone v b)) s by
        simp only [cut,Pi.add_apply,mul_add]; split <;> simp]
    rw [eq,neg_add_cancel]
  intro s hs
  have aux : s ⊆ W ∧ s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ r := by
    by_cases h : c s = 0
    · exact su_bd (su_cone hv hb) s (by simpa [h] using hs)
    · exact hc s h
  refine ⟨?_,aux.2⟩
  intro x hx
  refine mem_erase.mpr ⟨?_,aux.1 hx⟩
  rintro rfl
  exact hs (cut_inj _ _ _ hx (congrFun hz _))

private theorem bd_off {v : Fin n → Bool} {c : Cell n → K}
    (hc : ∀ t, v ∉ t → c t = 0) (h : simplicial_boundary c = 0) : c = 0 := by
  ext s
  by_cases hv : v ∈ s
  · apply cut_inj v c s hv
    have hz := congrFun h (s.erase v)
    unfold simplicial_boundary at hz
    rw [sum_eq_single v] at hz
    · exact hz
    · intro w _ hw
      rw [hc _ (by simp [Ne.symm hw])]
      simp
    · simp
  · exact hc s hv

private theorem simplex {W : Cell n} {m : ℕ} {c : Cell n → K} {v : Fin n → Bool}
    (hv : v ∈ W) (hW : ∀ x ∈ W, hammingDist v x ≤ r)
    (hc : supported r m W c) (hz : simplicial_boundary c = 0) :
    ∃ b, supported r (m+1) W b ∧ simplicial_boundary b = c := by
  refine ⟨cone v c, ?_, ?_⟩
  · intro s hs
    have hvs : v ∈ s := by by_contra h; simp [cone,h] at hs
    have hn : c (s.erase v) ≠ 0 := by intro h; simp [cone,h] at hs
    obtain ⟨h1,h2,h3⟩ := hc _ hn
    rw [← insert_erase hvs]
    refine ⟨insert_subset hv h1, by rw [card_insert_of_notMem (notMem_erase _ _),h2],?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · simp
    · exact hW _ (h1 hy)
    · rw [hammingDist_comm]; exact hW _ (h1 hx)
    · exact h3 _ hx _ hy
  · apply sub_eq_zero.mp
    apply bd_off (v:=v)
    · intro s hs
      simp [bd_cone _ _ _ hs]
    · have hsub (a b : Cell n → K) :
          simplicial_boundary (a - b) = simplicial_boundary a - simplicial_boundary b := by
        funext s
        simp only [simplicial_boundary,Pi.sub_apply,mul_sub]
        rw [← Finset.sum_sub_distrib]
        exact sum_congr rfl (by intros; split <;> simp)
      rw [hsub,hz,sub_zero]
      exact funext (simplicial_boundary_boundary _)
end RipsGate

namespace RipsGate
open Finset
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]
private theorem extend_system {n r k : ℕ} {W : Finset (Fin n → Bool)} {a b : Fin n → Bool}
    (ha : a ∈ W) (hb : b ∈ W) (hfar : r < hammingDist b a)
    (v w : Fin k → Fin n → Bool) (hm : ∀ i, v i ∈ link r W a ∧ w i ∈ link r W a)
    (hs : hamming_close_skew_system r v w) :
    (∀ i : Fin (k+1), (Fin.cons (α := fun _ => Fin n → Bool) a v i) ∈ W ∧ (Fin.cons (α := fun _ => Fin n → Bool) b w i) ∈ W) ∧
      hamming_close_skew_system r (Fin.cons a v) (Fin.cons b w) := by
  rcases hs with ⟨hclose,hdiag,hcross⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ⟨ha,hb⟩ (fun j => ?_) i
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (hm j).1).1,
      Finset.mem_of_mem_erase (Finset.mem_filter.mp (hm j).2).1⟩
  · intro i
    refine Fin.cases ?_ (fun x => ?_) i
    · intro j
      refine Fin.cases (by simp) (fun y => ?_) j
      exact (Finset.mem_filter.mp (hm y).1).2
    · intro j
      refine Fin.cases ?_ (fun y => hclose x y) j
      simpa [hammingDist_comm] using (Finset.mem_filter.mp (hm x).1).2
  · intro i
    exact Fin.cases hfar (fun j => hdiag j) i
  · intro i
    refine Fin.cases (by simp) (fun x => ?_) i
    intro j
    refine Fin.cases ?_ (fun y hy => hcross x y (Fin.succ_lt_succ_iff.mp hy)) j
    intro _
    simpa [hammingDist_comm] using (Finset.mem_filter.mp (hm x).2).2


theorem pay {W : Cell n} {a b : Fin n → Bool} {d : ℕ}
    (hW : small r d W) (ha : a ∈ W) (hb : b ∈ W) (hf : r < hammingDist b a) :
    1 ≤ d ∧ small r (d-1) (link r W a) := by
  have h (k : ℕ) (v w : Fin k → Fin n → Bool)
      (hm : ∀ i, v i ∈ link r W a ∧ w i ∈ link r W a)
      (hs : hamming_close_skew_system r v w) : k+1 ≤ d := by
    obtain ⟨hx,hy⟩ := extend_system ha hb hf v w hm hs
    exact hW _ _ _ hx hy
  refine ⟨h 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
  intro k v w hm hs
  have := h k v w hm hs
  omega

theorem small_sub {W Y : Cell n} {d : ℕ}
    (h : small r d W) (hy : Y ⊆ W) : small r d Y :=
  fun k v w hm => h k v w (fun i => ⟨hy (hm i).1,hy (hm i).2⟩)

theorem link_sub {W Y : Cell n} (v : Fin n → Bool) (hy : Y ⊆ W) :
    link r Y v ⊆ link r W v := by
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1,hy (mem_erase.mp hx).2⟩,hc⟩

theorem fill (W : Cell n) (d m : ℕ) (hW : small r d W) (hlt : d < m)
    (c : Cell n → K) (hc : supported r m W c) (hz : simplicial_boundary c = 0) :
    ∃ b, supported r (m+1) W b ∧ simplicial_boundary b = c := by
  induction W using Finset.strongInductionOn generalizing d m c with
  | _ W ih =>
    by_cases emp : W = ∅
    · have he : c = 0 := by
        funext s
        change c s = 0
        by_contra h
        obtain ⟨hs,hm,_⟩ := hc s h
        have := card_le_card hs
        rw [emp,card_empty] at this
        omega
      exact ⟨c,by rw [he]; intro s h; simp at h,hz.trans he.symm⟩
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
    by_cases cl : ∀ x ∈ W, hammingDist a x ≤ r
    · exact simplex ha cl hc hz
    push Not at cl
    obtain ⟨b,hb,hf⟩ := cl
    rw [hammingDist_comm] at hf
    obtain ⟨hd,hl⟩ := pay hW ha hb hf
    cases m with
    | zero => omega
    | succ m =>
      have lt : link r W a ⊂ W := Finset.ssubset_of_subset_of_ssubset
        (Finset.filter_subset _ _) (erase_ssubset ha)
      have z : simplicial_boundary (cut a c) = 0 := by
        funext s
        rw [bd_cut,hz]
        simp [cut]
      obtain ⟨u,hu,heu⟩ := ih _ lt (d-1) m hl (by omega) (cut a c) (su_cut a hc) z
      have su := shrink ha hc hu heu
      have zu : simplicial_boundary (c + simplicial_boundary (cone a u)) = 0 := by
        rw [bd_add,hz,zero_add]
        exact funext (simplicial_boundary_boundary _)
      obtain ⟨w,hw,hew⟩ := ih _ (erase_ssubset ha) d (m+1)
        (small_sub hW (erase_subset _ _)) hlt _ su zu
      refine ⟨w - cone a u, ?_, ?_⟩
      · intro s hs
        by_cases h : w s = 0
        · exact su_cone ha hu s (by intro h';simp [h,h'] at hs)
        · obtain ⟨hy,hrest⟩ := hw s h
          exact ⟨hy.trans (erase_subset _ _),hrest⟩
      · have e (x y : Cell n → K) :
            simplicial_boundary (x - y) = simplicial_boundary x - simplicial_boundary y := by
          funext s
          simp only [simplicial_boundary,Pi.sub_apply,mul_sub]
          rw [← Finset.sum_sub_distrib]
          exact sum_congr rfl (by intros; split <;> simp)
        rw [e,hew,add_sub_cancel_right]

theorem restrict (Y W : Cell n) (m : ℕ)
    (hl : ∀ v ∈ W, small r m (link r W v))
    (c : Cell n → K) (hc : supported r (m+2) W c)
    (hz : ∀ s, simplicial_boundary c s ≠ 0 → s ⊆ Y) :
    ∃ b, supported r (m+2) Y b ∧ simplicial_boundary b = simplicial_boundary c := by
  induction W using Finset.strongInductionOn generalizing c with
  | _ W ih =>
    by_cases sub : W ⊆ Y
    · refine ⟨c,?_,rfl⟩
      intro s hs
      exact ⟨(hc _ hs).1.trans sub,(hc _ hs).2⟩
    obtain ⟨v,hv,ho⟩ := Finset.not_subset.mp sub
    have z : simplicial_boundary (cut v c) = 0 := by
      funext s
      have h0 : simplicial_boundary c (insert v s) = 0 :=
        Classical.byContradiction fun h => ho (hz _ h (mem_insert_self v s))
      rw [bd_cut]
      simp [cut,h0]
    obtain ⟨u,hu,heu⟩ := fill _ m (m+1) (hl v hv) (by omega) (cut v c) (su_cut v hc) z
    have su := shrink hv hc hu heu
    have eq : simplicial_boundary (c + simplicial_boundary (cone v u)) = simplicial_boundary c := by
      rw [bd_add,show simplicial_boundary (simplicial_boundary (cone v u)) = 0 from
        funext (simplicial_boundary_boundary _),add_zero]
    obtain ⟨b,hb,he⟩ := ih _ (erase_ssubset hv) (fun x hx =>
      small_sub (hl x (mem_of_mem_erase hx)) (link_sub x (erase_subset _ _))) _ su
      (by rw [eq]; exact hz)
    exact ⟨b,hb,he.trans eq⟩
end RipsGate

namespace RipsGate
open Finset
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]

theorem mem_su {m : ℕ} {W : Cell n} {c : Cell n → K} :
    supported r m W c ↔ ∀ s, c s ≠ 0 →
        s ∈ (cube_rips_faces n r).filter (fun F => F ⊆ W) ∧ s.card = m := by
  simp only [supported,cube_rips_faces,mem_filter,mem_powerset,subset_univ,true_and]
  exact ⟨fun h s hs => ⟨⟨(h _ hs).2.2,(h _ hs).1⟩,(h _ hs).2.1⟩,
    fun h s hs => ⟨(h _ hs).1.2,(h _ hs).2,(h _ hs).1.1⟩⟩

theorem global_small (hn : r < n) (hr : 1 ≤ r) :
    small r (2^r) (univ : Cell n) :=
  fun _ v w _ h => op_1859_close_skew_bound hn hr v w h

theorem link_small (hn : r < n) (hr : 1 ≤ r) (a : Fin n → Bool) :
    small r (2^r-1) (link r univ a) := by
  let b := fun i => !(a i)
  have hf : r < hammingDist b a := by simpa [hammingDist,b] using hn
  exact (pay (global_small hn hr) (mem_univ a) (mem_univ b) hf).2

end RipsGate

open scoped Classical in
open RipsGate in
theorem hypercube_rips_top_boundary_restrict (n r : ℕ) (hn : r < n) (hr : 1 ≤ r)
    (Y : Finset (Fin n → Bool)) (K : Type*) [Field K] [LinearOrder (Fin n → Bool)]
    (c : Finset (Fin n → Bool) → K)
    (hc : ∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1)
    (hz : ∀ s, s.card = 2 ^ r → simplicial_boundary c s ≠ 0 → s ⊆ Y) :
    ∃ b : Finset (Fin n → Bool) → K,
      (∀ s, b s ≠ 0 → s ∈ (cube_rips_faces n r).filter (fun F => F ⊆ Y) ∧ s.card = 2 ^ r + 1) ∧
      simplicial_boundary b = simplicial_boundary c := by
  have su : supported r (2^r+1) Finset.univ c := mem_su.mpr (by simpa using hc)
  have hlt : 0 < 2^r := by positivity
  have he : 2^r+1 = 2^r-1+2 := by omega
  have hb : ∀ s, simplicial_boundary c s ≠ 0 → s ⊆ Y :=
    fun s hs => hz s (su_bd su _ hs).2.1 hs
  rw [he] at su
  obtain ⟨b,hs,eq⟩ := restrict Y Finset.univ (2^r-1) (fun v _ => link_small hn hr v) c su hb
  rw [← he] at hs
  exact ⟨b,mem_su.mp hs,eq⟩
