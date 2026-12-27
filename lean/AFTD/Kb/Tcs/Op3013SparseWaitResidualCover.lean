import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.LanguageMemSingleton

/-!
# op_3013_sparse_wait_residual_cover

Topic: automata   Node: 96cb2975e11a

Provenance: helper lemma. Helper for OP-3013 sharpening the single-wait construction in the non-safety case of arXiv:2612.05989 Appendix D.1.2.

In the single-wait residual cover over a finite alphabet, d+1 unconditional resets and at most min(alphabet size, d+1) times (n−d) gated factors suffice. The factors have index at most n+1 and contain all words ending at or below n away from d. They jointly exclude every longer word whose letters take unit steps at all positions of length-n subsequences.
-/

namespace GateWidth
variable {α : Type}

lemma choose_tight_reset (t : α → ℕ) (w : List α) (n d e : ℕ)
    (hL : w.length = n+e+1) (hd : d < n)
    (hT : ∀ (p : ℕ) (hp : p < w.length),
      t w[p] ≤ n ∧ (p+1 < t w[p] ∨ t w[p]+e+1 ≤ p)) :
    ∃ x j p : ℕ, x ≤ d ∧ x ≤ e ∧ d < j ∧ j ≤ n+1 ∧
      (j=n+1 ∨ ∃ a, x=d-t a) ∧ p ≤ n+e-x ∧ p = min j n + (e-x) ∧
      (∀ (i : ℕ) (hi : i < w.length), min j n ≤ i → i < p →
        min j n = j ∧ ¬ (d ≤ t w[i]+x ∧ t w[i] ≤ j+1)) ∧
      (∀ (hi : p < w.length), min j n = j → d ≤ t w[p]+x ∧ t w[p] ≤ j+1) ∧
      (∀ (i : ℕ) (hi : i < w.length), n+e-x < i → t w[i] + (n+e-i) < d) := by
  classical
  let B (z : ℕ) := z = e ∨ ∃ hz : n+e-z < w.length, d ≤ t w[n+e-z] + z
  have ex : ∃ z, B z := ⟨e, Or.inl rfl⟩
  let x := Nat.find ex
  have xe : x ≤ e := Nat.find_min' ex (Or.inl rfl)
  have xd : x ≤ d := Nat.find_min' ex (Or.inr ⟨by omega, by omega⟩)
  have tail : ∀ (i : ℕ) (hi : i < w.length), n+e-x < i → t w[i] + (n+e-i) < d := by
    intro i hi h
    by_contra! fail
    have hix : n+e-(n+e-i) = i := by omega
    have hx : x ≤ n+e-i := Nat.find_min' ex (Or.inr ⟨by omega, by simpa only [hix] using fail⟩)
    omega
  by_cases same : x=e
  · refine ⟨x,n+1,n,xd,xe,by omega,le_rfl,Or.inl rfl,by omega,by omega,?_,?_,tail⟩
    · intros; omega
    · intros; omega
  let A (i : ℕ) := d < i ∧ ∃ hi : i < w.length, d ≤ t w[i] + x ∧ t w[i] ≤ i+1
  have wit : A (n+e-x) := by
    obtain (hx|⟨hi,h⟩) : B x := Nat.find_spec ex
    · contradiction
    refine ⟨by omega,hi,h,?_⟩
    have := (hT _ hi).1
    omega
  have ep : ∃ i, A i := ⟨_,wit⟩
  let p := Nat.find ep
  have hp : p ≤ n+e-x := Nat.find_min' ep wit
  obtain ⟨dp,hi,hx,ht⟩ : A p := Nat.find_spec ep
  have lo := (hT _ hi).2
  let y := d-t w[p]
  have xy : y ≤ x := by unfold y; omega
  have ty : d ≤ t w[p]+y := by unfold y; omega
  let j := p-(e-y)
  have hj : d < j := by unfold j; omega
  have jn : j ≤ n := by unfold j; omega
  refine ⟨y,j,p,by omega,by omega,hj,by omega,Or.inr ⟨w[p],rfl⟩,by omega,
    by unfold j; omega,?_,?_,fun i hi h => tail i hi (by omega)⟩
  · intro i hi hji hip
    refine ⟨by omega,?_⟩
    rintro ⟨h1,h2⟩
    have : p ≤ i := Nat.find_min' ep ⟨by omega,hi,by omega,by omega⟩
    omega
  · intro _ _
    exact ⟨ty,by unfold j; omega⟩

end GateWidth
namespace GateWidth
variable {α : Type}

lemma tight_hit (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n)
    (ht : ∀ a, 1 ≤ t a ∧ t a ≤ n ∧ f (t a-1) a ≠ t a ∧
      ∀ i, t a ≤ i → i < n → f i a = i+1)
    (w : List α) (hl : n < w.length)
    (ok : ∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
      p+n ≤ w.length+i → f i w[p] = i+1) :
    ∃ x ≤ d, ∃ j ∈ Finset.Ioc d (n+1), (j=n+1 ∨ ∃ a, x=d-t a) ∧ w.foldl (gate f t n d x j) 0 = d := by
  obtain ⟨e, hL⟩ : ∃ e, w.length = n+e+1 := ⟨w.length-n-1,by omega⟩
  have hT : ∀ (p : ℕ) (hp : p < w.length),
      t w[p] ≤ n ∧ (p+1 < t w[p] ∨ t w[p]+e+1 ≤ p) := by
    intro p hp
    obtain ⟨hm,hM,hb,_⟩ := ht w[p]
    refine ⟨hM,?_⟩
    by_contra! h
    have := ok (t w[p]-1) p hp (by omega) (by omega) (by omega)
    omega
  obtain ⟨x,j,p,xd,xe,hj,hjn,tight,hp,he,hold,fire,tail⟩ := choose_tight_reset t w n d e hL hd hT
  refine ⟨x,xd,j,Finset.mem_Ioc.mpr ⟨hj,hjn⟩,tight,?_⟩
  let g := gate f t n d x j
  have pre : (w.take (min j n)).foldl g 0 = min j n := by
    apply segment w g (fun i => i) 0 _ rfl (by omega) (by omega)
    intro i _ hi hi'
    have := ok i i hi' (by omega) le_rfl (by omega)
    dsimp only [g, gate]
    split_ifs <;> omega
  have wait : (w.take p).foldl g 0 = min j n := by
    apply segment w g (fun _ => min j n) (min j n) _ pre (by omega) (by omega)
    intro i hi hip hi'
    dsimp only [g, gate]
    rw [if_neg (by omega), if_pos (hold i hi' hi hip)]
  have count : (w.take (n+e-x)).foldl g 0 = n := by
    have h := segment w g (fun i => i-(e-x)) p (n+e-x) (by omega) hp (by omega)
    have eq : n+e-x-(e-x)=n := by omega
    refine Eq.trans (h ?_) eq
    intro i hi hil hi'
    dsimp only [g, gate]
    rw [if_neg (by omega), if_neg ?_, if_pos (by omega)]
    · omega
    · rintro ⟨h₁,h₂⟩
      have hip : i=p := by omega
      subst i
      exact h₂ (fire hi' (by omega))
  have reset : (w.take (n+e-x+1)).foldl g 0 = d-x := by
    rw [List.take_succ_eq_append_getElem (by omega : n+e-x < w.length), List.foldl_append, count]
    simp only [List.foldl_cons,List.foldl_nil,g,gate]
    rw [if_neg (by omega), if_neg ?_, if_neg (by omega)]
    rintro ⟨h₁,h₂⟩
    have hip : n+e-x=p := by omega
    rw [← hip] at fire
    exact h₂ (fire (by omega) (by omega))
  have post : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (n+e-x+1) w.length (by omega)
      (by omega) le_rfl
    intro i hi hi' _
    have h := tail i hi' (by omega)
    have a := (ht w[i]).2.2.2 (d+i-w.length) (by omega) (by omega)
    dsimp only [g, gate]
    rw [if_pos (by omega), a]
    omega
  simpa [g] using post

end GateWidth

theorem op_3013_sparse_wait_residual_cover {α : Type} [Finite α]
    (f : ℕ → α → ℕ) (n d : ℕ) (hd : d < n)
    (hf : ∀ q a, q+1 ≤ f q a) (hskip : ∀ a, ∃ i < n, f i a ≠ i+1) :
    ∃ S : Finset (Language α), S.card ≤ d+1+min (Nat.card α) (d+1)*(n-d) ∧
      (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
        ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K) ∧
      ∀ w : List α, n < w.length →
        (∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
          p+n ≤ w.length+i → f i w[p] = i+1) → ∃ K ∈ S, w ∉ K := by
  classical
  have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
      ∀ i, t ≤ i → i < n → f i a = i+1 := by
    let U := (Finset.range n).filter fun i => f i a ≠ i+1
    obtain ⟨i,hi,hs⟩ := hskip a
    have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
    let m := U.max' hU
    have hm : m ∈ U := Finset.max'_mem U hU
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
    have := Finset.mem_range.mp ht
    refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
    intro k hk hkn
    by_contra ne
    have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
    omega
  choose t ht using ex
  let G : ℕ × ℕ → Language α := fun z =>
    {w : List α | w.foldl (GateWidth.gate f t n d z.1 z.2) 0 ≠ d}
  letI := Fintype.ofFinite α
  let X := Finset.univ.image fun a => d-t a
  have hX : X.card ≤ min (Nat.card α) (d+1) := by
    refine le_min ?_ ?_
    · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_image_le
    · have hs : X ⊆ Finset.range (d+1) := by
        intro z hz
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_range.mpr (by omega)
      simpa using Finset.card_le_card hs
  let I := ((Finset.range (d+1)) ×ˢ ({n+1} : Finset ℕ)) ∪ (X ×ˢ Finset.Ioc d n)
  refine ⟨I.image G, Finset.card_image_le.trans ?_,?_,?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one,
      Nat.card_Ioc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hX) _
  · intro K hK
    obtain ⟨⟨x,j⟩,him,rfl⟩ := Finset.mem_image.mp hK
    have hj : d < j := by
      rcases Finset.mem_union.mp him with h|h
      · have : j = n+1 := Finset.mem_singleton.mp (Finset.mem_product.mp h).2
        omega
      · exact (Finset.mem_Ioc.mp (Finset.mem_product.mp h).2).1
    have hs := GateWidth.small (GateWidth.gate f t n d x j) {q | q ≠ d} n (by
      intro q a h
      unfold GateWidth.gate
      split_ifs <;> omega)
    exact ⟨hs.1,hs.2,GateWidth.gate_safe f t n d x j hd hj hf⟩
  · intro w hl ok
    obtain ⟨x,hx,j,hj,tight,he⟩ := GateWidth.tight_hit f t n d hd ht w hl ok
    have hi : (x,j) ∈ I := by
      apply Finset.mem_union.mpr
      by_cases h : j=n+1
      · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hx),
          Finset.mem_singleton.mpr h⟩)
      obtain ⟨a,ha⟩ := tight.resolve_left h
      obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hj
      exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha.symm⟩,
        Finset.mem_Ioc.mpr ⟨h1,by omega⟩⟩)
    exact ⟨_,Finset.mem_image_of_mem G hi,fun h => h he⟩
