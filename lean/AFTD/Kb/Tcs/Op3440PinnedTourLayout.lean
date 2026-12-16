import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op3440_pinned_tour_layout

Topic: graphs   Node: 444103f8442d

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Parity argument for clean links between tracks of complementary maximum tours, for op3440_detour_cummerbund_common_vertices.

In the incidence system for pinned tour parity, suppose each edge has two distinct ends and both pins occur at the root. A pair is a Boolean coloring satisfying the pins, with two edges of each color incident at each vertex, for which the per-color binary incidence sums away from the root and the two pinned bits determine all edge bits. The edges of either color can be enumerated by consecutive steps of a cyclic sequence of distinct vertices, with distinct edges and no loop step, allowing two parallel edges.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Shade
open Finset SimpleGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {I : V → Finset E} {r : V} {p : Bool → E} {A : E → Bool}
  {d : Bool}

structure Circuit (I : V → Finset E) (A : E → Bool) (d : Bool) {n : ℕ}
    (x : Fin (n+1) → V) (f : Fin (n+1) → E) : Prop where
  distinct : Function.Injective x
  each : Function.Injective f
  color : ∀ i, A (f i) = d
  start : ∀ i, f i ∈ I (x i)
  last : ∀ i, f i ∈ I (x (i+1))
  ne : ∀ i, x i ≠ x (i+1)
  covers : ∀ e, A e = d → ∃ i, f i = e

lemma end_pair (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    {e : E} {x y : V} (hx : e ∈ I x) (hy : e ∈ I y) (hne : x ≠ y) :
    ∀ v, e ∈ I v ↔ v = x ∨ v = y := by
  have he : univ.filter (fun v => e ∈ I v) = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      simp [hx,hy]
    rw [hI,card_pair hne]
  intro v
  have h := mem_filter (s := univ) (p := fun v => e ∈ I v) (a := v)
  rw [he] at h
  simpa using h.symm

def remainder (I : V → Finset E) (A : E → Bool) (p : Bool → E) (d : Bool) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, A e = d ∧ e ≠ p d ∧ e ∈ I x ∧ e ∈ I y
  symm := ⟨by
    rintro x y ⟨hn,e,hc,he,hx,hy⟩
    exact ⟨hn.symm,e,hc,he,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma through_pin (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (hp : ∀ b, p b ∈ I r) (h : Shade.pair I r p A) (d : Bool) :
    ∃ y, y ≠ r ∧ p d ∈ I y ∧ (remainder I A p d).Reachable y r := by
  classical
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r} : Finset V).card < (univ.filter fun v => p d ∈ I v).card by rw [hI,card_singleton]; omega)
  have hy' := (mem_filter.mp hy).2
  have hn' := (notMem_singleton.mp hn)
  refine ⟨y,hn',hy',?_⟩
  let R := remainder I A p d
  let S (e : E) := A e = d ∧ ∃ v, e ∈ I v ∧ R.Reachable y v
  let B (e : E) : ZMod 2 := if S e then 1 else 0
  have loc (v : V) (hv : v ≠ r) (e) (he : e ∈ I v) :
      S e ↔ A e = d ∧ R.Reachable y v := by
    refine ⟨?_,fun h => ⟨h.1,v,he,h.2⟩⟩
    rintro ⟨hd,w,hw,hr⟩
    refine ⟨hd,?_⟩
    by_cases h1 : e = p d
    · subst e
      rw [((end_pair hI hy' (hp _) hn' v).mp he).resolve_right hv]
    by_cases h2 : w = v
    · exact h2 ▸ hr
    exact hr.trans (show R.Adj w v from ⟨h2,e,hd,h1,hw,he⟩).reachable
  have hl := (tied_iff h.1).mp h.2 B (by
    intro v hv a ha b hb hab
    simp only [B,loc v hv a ha,loc v hv b hb,hab])
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p d} : Finset E).card < (atColor I A r d).card by rw [h.1.2,card_singleton]; omega)
  obtain ⟨hz,hzd⟩ := mem_filter.mp hz
  have hz' := notMem_singleton.mp hz'
  have hp1 : S (p d) := ⟨h.1.1 d,y,hy',.rfl⟩
  have hs : S z := by
    have eq := hl z
    by_contra h0
    simp [hzd,B,hp1,h0] at eq
  obtain ⟨w,hw,hw'⟩ := hs.2
  by_cases h2 : w = r
  · exact h2 ▸ hw'
  exact hw'.trans (show R.Adj w r from ⟨h2,z,hzd,hz',hw,hz⟩).reachable

lemma cover_all (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (h : Shade.pair I r p A) (d : Bool) {n : ℕ}
    {x : Fin (n+1) → V} {f : Fin (n+1) → E}
    (hi : Function.Injective f) (hc : ∀ i, A (f i) = d)
    (ha : ∀ i, f i ∈ I (x i)) (hb : ∀ i, f i ∈ I (x (i+1)))
    (hn : ∀ i, x i ≠ x (i+1)) (hs : p d ∈ Set.range f) :
    ∀ e, A e = d → ∃ i, f i = e := by
  classical
  have used (i) (e) (he : e ∈ I (x i)) (hd : A e = d) : e ∈ Set.range f := by
    let k := i-1
    have hk : k+1 = i := sub_add_cancel _ _
    have hne : f k ≠ f i := hi.ne (fun h => hn k (by rw [hk,← h]))
    have eq : atColor I A (x i) d = {f k,f i} := by
      symm
      apply eq_of_subset_of_card_le
      · rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨by simpa only [hk] using hb k,hc k⟩,mem_filter.mpr ⟨ha i,hc i⟩⟩
      rw [h.1.2,card_pair hne]
    have : e ∈ atColor I A (x i) d := mem_filter.mpr ⟨he,hd⟩
    rw [eq,mem_insert,mem_singleton] at this
    exact this.elim (fun h => ⟨k,h.symm⟩) (fun h => ⟨i,h.symm⟩)
  have same (v) (a) (ha' : a ∈ I v) (b) (hb' : b ∈ I v) (he : A a = A b)
      (h0 : a ∈ Set.range f) : b ∈ Set.range f := by
    obtain ⟨i,rfl⟩ := h0
    have hd := he.symm.trans (hc i)
    rcases (end_pair hI (ha i) (hb i) (hn i) _).mp ha' with rfl|rfl <;> exact used _ _ hb' hd
  let B (e : E) : ZMod 2 := if e ∈ Set.range f then 1 else 0
  have hl := (tied_iff h.1).mp h.2 B (by
    intro v _ a ha' b hb' he
    have eq : a ∈ Set.range f ↔ b ∈ Set.range f :=
      ⟨same _ _ ha' _ hb' he,same _ _ hb' _ ha' he.symm⟩
    simp only [B,eq])
  intro e he
  change e ∈ Set.range f
  by_contra hd
  have eq := hl e
  simp only [B,he,if_neg hd,if_pos hs] at eq
  exact zero_ne_one eq

end OP3440.Shade

open Finset OP3440.Shade in
theorem op3440_pinned_tour_layout {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (I : V → Finset E)
    (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (r : V) (p : Bool → E) (hp : ∀ b, p b ∈ I r)
    (A : E → Bool) (h : OP3440.Shade.pair I r p A) (d : Bool) :
    ∃ (n : ℕ) (x : Fin (n+1) → V) (f : Fin (n+1) → E), Circuit I A d x f := by
  classical
  obtain ⟨y,hy,hy',hreach⟩ := through_pin hI hp h d
  obtain ⟨Q,hQ⟩ := hreach.exists_isPath
  let x (i : Fin (Q.length+1)) := Q.getVert i.val
  have inj : Function.Injective x := by
    intro i k he
    exact Fin.ext (hQ.getVert_injOn (by change i.val ≤ Q.length; omega)
      (by change k.val ≤ Q.length; omega) he)
  have endpt : x (Fin.last Q.length) = r := by simp [x]
  have startpt : x 0 = y := by simp [x]
  have hnext (i : Fin (Q.length+1)) (hi : i.val < Q.length) : (i+1).val = i.val + 1 := by
    rw [← finRotate_apply,finRotate_of_lt hi]
  have last (i : Fin (Q.length+1)) (hi : ¬i.val < Q.length) : i = Fin.last Q.length := by
    ext; simp; omega
  have back : Fin.last Q.length + 1 = 0 := (finRotate_apply _).symm.trans finRotate_last
  have existsE (i : Fin (Q.length+1)) :
      ∃ e, A e = d ∧ e ∈ I (x i) ∧ e ∈ I (x (i+1)) ∧ x i ≠ x (i+1) ∧
        (e = p d ↔ i = Fin.last Q.length) := by
    by_cases hi : i.val < Q.length
    · obtain ⟨hne,e,hc,he,hx,hx'⟩ := Q.adj_getVert_succ hi
      have hn : i ≠ Fin.last Q.length := by
        intro h0; subst i; simp at hi
      have eq : x (i+1) = Q.getVert (i.val+1) := by unfold x; rw [hnext i hi]
      rw [eq]
      exact ⟨e,hc,hx,hx',hne,iff_of_false he hn⟩
    rw [last _ hi,back,endpt,startpt]
    exact ⟨p d,h.1.1 d,hp d,hy',hy.symm,by simp⟩
  choose f hc ha hb hn he using existsE
  have hi : Function.Injective f := by
    intro i k eq
    by_cases h1 : i.val < Q.length
    swap
    · exact (last _ h1).trans ((he k).mp (eq.symm.trans ((he i).mpr (last _ h1)))).symm
    by_cases h2 : k.val < Q.length
    swap
    · exact ((he i).mp (eq.trans ((he k).mpr (last _ h2)))).trans (last _ h2).symm
    have eq1 := (end_pair hI (ha i) (hb i) (hn i) (x k)).mp (by rw [eq]; exact ha k)
    have eq2 := (end_pair hI (ha k) (hb k) (hn k) (x i)).mp (by rw [← eq]; exact ha i)
    rcases eq1 with e|e
    · exact inj e.symm
    rcases eq2 with g|g
    · exact inj g
    have h3 := congrArg Fin.val (inj e)
    have h4 := congrArg Fin.val (inj g)
    rw [hnext i h1] at h3
    rw [hnext k h2] at h4
    omega
  exact ⟨_,x,f,inj,hi,hc,ha,hb,hn,cover_all hI h d hi hc ha hb hn
    ⟨Fin.last _,(he _).mpr rfl⟩⟩
