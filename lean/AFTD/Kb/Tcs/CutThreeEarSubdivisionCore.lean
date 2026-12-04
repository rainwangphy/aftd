import AFTD.Prelude

/-!
# cut_three_ear_subdivision_core

Topic: graphs   Node: 3f3170b98e65

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

The triangle with a parallel two-edge ear on each side and one subdivision on each of its nine edges, on 15 numbered vertices.
-/

section
namespace CoreCut1491
variable {n : ℕ}
def decode (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => m.testBit v.val)

@[simp] theorem mem_decode (v : Fin n) (m : ℕ) : v∈decode n m ↔ m.testBit v.val := by simp [decode]

theorem decode_inj : Function.Injective (fun m : Fin (2^n) => decode n m.val) := by
  intro a b he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h := Finset.ext_iff.mp he (⟨i,hi⟩ : Fin n)
    simp only [mem_decode] at h
    exact Bool.eq_iff_iff.mpr h
  · have hp : 2^n≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le hp),Nat.testBit_eq_false_of_lt (b.isLt.trans_le hp)]

noncomputable def coding (n : ℕ) : Fin (2^n) ≃ Finset (Fin n) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨decode_inj,by simp⟩)

theorem singleton_decode (v : Fin n) : decode n (2^v.val)={v} := by
  ext u
  simp [Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem add_decode (m : ℕ) (v : Fin n) : decode n (m ||| 2^v.val)=insert v (decode n m) := by
  ext u
  simp only [mem_decode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Finset.mem_insert]
  rw [Fin.ext_iff]
  tauto

theorem del_decode (m : ℕ) (v : Fin n) (hv : m.testBit v.val) :
    decode n (m ^^^ 2^v.val)=(decode n m).erase v := by
  ext u
  by_cases he : u=v
  · subst u; simp [Nat.testBit_two_pow,hv]
  · have h : u.val≠v.val := fun h => he (Fin.ext h)
    simp [Nat.testBit_two_pow,Fin.ext_iff,h,Ne.symm h,he]

theorem hit_iff (N m : ℕ) (hm : m<2^n) :
    (N &&& m)≠0 ↔ ∃ u : Fin n, N.testBit u.val ∧ m.testBit u.val := by
  constructor
  · intro h
    by_contra! hno
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · specialize hno ⟨i,hi⟩
      simp at hno
      simp [Nat.testBit_and]
      tauto
    · have hp : 2^n≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_eq_false_of_lt (hm.trans_le hp)]
  · rintro ⟨u,hu,hm'⟩ he
    have h := congrArg (fun z : ℕ => z.testBit u.val) he
    simpa [hu,hm'] using h

theorem singleton_conn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨v,Finset.mem_singleton_self _⟩,fun t => ?_⟩
  have h : t = ⟨v,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp t.property)
  rw [h]

theorem insert_conn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (u v : V) (hu : u∈S) (ha : G.Adj u v) (hc : (G.induce (S:Set V)).Connected) :
    (G.induce ((insert v S : Finset V) : Set V)).Connected := by
  let T := insert v S
  have hsub : (S:Set V) ≤ (T:Set V) := fun x hx => Finset.mem_insert_of_mem hx
  let f := G.induceHomOfLE hsub
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨u,hsub hu⟩,fun t => ?_⟩
  rcases Finset.mem_insert.mp t.property with h | h
  · apply SimpleGraph.Adj.reachable
    change G.Adj u t.val
    rwa [h]
  · exact (hc (⟨u,hu⟩ : (S:Set V)) ⟨t.val,h⟩).map f.toHom

theorem walk_closed {V : Type*} (G : SimpleGraph V) (P : V → Prop)
    (step : ∀ u v, G.Adj u v → P u → P v) {u v : V} (w : G.Walk u v) (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | cons e _ ih => exact ih (step _ _ e hu)

theorem closure_complete {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finset V → Prop) (sing : ∀v,P {v})
    (step : ∀ S u v, P S → u∈S → G.Adj u v → P (insert v S))
    (S : Finset V) (hc : (G.induce (S:Set V)).Connected) : P S := by
  classical
  let T := S.powerset.filter P
  obtain ⟨z⟩ := hc.nonempty
  have hz : {z.val}∈T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr z.property),sing _⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image T Finset.card ⟨_,hz⟩
  obtain ⟨hsub,hP⟩ := Finset.mem_filter.mp hU
  have hs := Finset.mem_powerset.mp hsub
  have hcard := hmax {z.val} hz
  have hne : U.Nonempty := Finset.card_pos.mp (by simpa using hcard)
  obtain ⟨u,hu⟩ := hne
  have stepIn : ∀ a b : (S:Set V), (G.induce (S:Set V)).Adj a b → a.val∈U → b.val∈U := by
    intro a b hab hA
    by_contra hB
    have hii := step U a.val b.val hP hA hab
    have hin : insert b.val U∈T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset b.property hs),hii⟩
    have hh := hmax _ hin
    rw [Finset.card_insert_of_notMem hB] at hh
    omega
  have he : S=U := by
    apply Finset.Subset.antisymm _ hs
    intro b hb
    obtain ⟨w⟩ := hc (⟨u,hs hu⟩ : (S:Set V)) ⟨b,hb⟩
    exact walk_closed _ (fun t : (S:Set V) => t.val∈U) stepIn w hu
  rwa [he]
end CoreCut1491
end

section
namespace CoreCut1491
def cert (n : ℕ) (N : Fin n → ℕ) (T : ℕ → Bool) (m : ℕ) : Bool :=
  if T m then decide (
    (∃ v : Fin n, m = 2^v.val ∨
      (m.testBit v.val = true ∧ T (m ^^^ 2^v.val) = true ∧
        (N v &&& (m ^^^ 2^v.val)) ≠ 0)) ∧
    (∀ v : Fin n, (N v &&& m) ≠ 0 → T (m ||| 2^v.val) = true)) else true

theorem classified (n : ℕ) (G : SimpleGraph (Fin n)) (N : Fin n → ℕ) (T : ℕ → Bool)
    (hadj : ∀u v, G.Adj u v ↔ (N v).testBit u.val)
    (sing : ∀v : Fin n, T (2^v.val)=true)
    (passed : ∀m, m < 2^n → cert n N T m=true) (m : ℕ) (hm : m < 2^n) :
    (G.induce (decode n m : Set (Fin n))).Connected ↔ T m=true := by
  have rule (b : ℕ) (hb : b < 2^n) (ht : T b=true) := of_decide_eq_true
    (by simpa only [cert,ht,if_true] using passed b hb :
      decide ((∃ v : Fin n, b=2^v.val ∨ (b.testBit v.val=true ∧ T (b ^^^ 2^v.val)=true ∧
        (N v &&& (b ^^^ 2^v.val))≠0)) ∧ (∀v : Fin n, (N v &&& b)≠0 → T (b ||| 2^v.val)=true))=true)
  constructor
  · intro hc
    let P := fun S : Finset (Fin n) => ∃b, b < 2^n ∧ decode n b = S ∧ T b=true
    have s (v : Fin n) : P {v} := ⟨2^v.val,Nat.pow_lt_pow_right (by decide) v.isLt,singleton_decode _,sing v⟩
    have st (S : Finset (Fin n)) (u v : Fin n) (hp : P S) (hu : u∈S) (ha : G.Adj u v) :
        P (insert v S) := by
      obtain ⟨b,hb,rfl,ht⟩ := hp
      have hit := (hit_iff (N v) b hb).2 ⟨u,(hadj u v).1 ha,(mem_decode u b).1 hu⟩
      exact ⟨b ||| 2^v.val,Nat.or_lt_two_pow hb (Nat.pow_lt_pow_right (by decide) v.isLt),
        add_decode _ _,(rule b hb ht).2 v hit⟩
    obtain ⟨b,hb,he,ht⟩ := closure_complete G P s st (decode n m) hc
    have he' : (⟨b,hb⟩ : Fin (2^n))=⟨m,hm⟩ := decode_inj he
    have hbm : b=m := congrArg Fin.val he'
    rwa [←hbm]
  · intro ht
    generalize hsize : (decode n m).card = size
    induction size using Nat.strong_induction_on generalizing m with
    | h size ih =>
      obtain ⟨v,h | ⟨hv,ht',hne⟩⟩ := (rule m hm ht).1
      · rw [h,singleton_decode]; exact singleton_conn _ _
      · let b := m ^^^ 2^v.val
        have hb : b < 2^n := Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) v.isLt)
        have hd : decode n b=(decode n m).erase v := del_decode m v hv
        have hl : (decode n b).card<size := by
          rw [hd,←hsize]
          exact Finset.card_erase_lt_of_mem ((mem_decode v m).2 hv)
        have hc := ih _ hl b hb ht' rfl
        obtain ⟨u,hu,hb'⟩ := (hit_iff (N v) b hb).1 hne
        have hc' := insert_conn G (decode n b) u v ((mem_decode _ _).2 hb') ((hadj u v).2 hu) hc
        rw [hd,Finset.insert_erase ((mem_decode v m).2 hv)] at hc'
        exact hc'

def countAux (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countAux f start k + f (start+k)

theorem countAux_sum (f : ℕ → ℕ) (start k : ℕ) :
    countAux f start k=∑ i∈Finset.range k, f (start+i) := by
  induction k with
  | zero => simp [countAux]
  | succ k ih => rw [Finset.sum_range_succ]; exact congrArg (·+f (start+k)) ih

theorem countAux_add (f : ℕ → ℕ) (a b c : ℕ) :
    countAux f a (b+c)=countAux f a b+countAux f (a+b) c := by
  induction c with
  | zero => simp [countAux]
  | succ c ih =>
    change countAux f a (b+c)+f (a+(b+c))=countAux f a b+(countAux f (a+b) c+f ((a+b)+c))
    rw [ih]; simp [Nat.add_assoc]

open scoped Classical in
theorem count_masks (n : ℕ) (G : SimpleGraph (Fin n)) (T : ℕ → Bool)
    (ok : ∀m, m < 2^n → ((G.induce (decode n m : Set (Fin n))).Connected ↔ T m=true))
    (P : Finset (Fin n) → Prop) [DecidablePred P] (Q : ℕ → Bool)
    (hQ : ∀m, m < 2^n → (P (decode n m) ↔ Q m=true)) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
      P S ∧ (G.induce (S:Set (Fin n))).Connected)).card =
    countAux (fun m => if T m && Q m then 1 else 0) 0 (2^n) := by
  classical
  let good := fun m : Fin (2^n) => T m.val && Q m.val
  have he : (Finset.univ.filter (fun S : Finset (Fin n) =>
      P S ∧ (G.induce (S:Set (Fin n))).Connected)).card =
      (Finset.univ.filter (fun m : Fin (2^n) => good m=true)).card := by
    symm
    apply Finset.card_bijective (coding n) (coding n).bijective
    intro m
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,good,Bool.and_eq_true]
    change _ ↔ P (decode n m.val) ∧ (G.induce (decode n m.val : Set (Fin n))).Connected
    rw [hQ _ m.isLt,ok _ m.isLt,and_comm]
  rw [he,Finset.card_filter,countAux_sum]
  simp only [Nat.zero_add]
  exact Fin.sum_univ_eq_sum_range (fun m => if T m && Q m then 1 else 0) _
end CoreCut1491
end

section
namespace CoreCut1491
def neighbors (v : Fin 15) : ℕ := (#[17216,3264,12672,1536,6144,24576,3,6,5,9,10,18,20,36,33] : Array ℕ)[v.val]!
def bitmap : ℕ := 0xe888c080a0808080e880c080a0808080e8888080a0808080e8808000a0808000e888c08080808080e880c08080008000e888808080800000e880800080000000c8c8c0c080808080c0c0c0c080808080c8c8808080808080c0c0000080800000c8c8c0c080808080c0c0c0c000000000c8c8808080800000c0c0000000000000a8a88080a0a08080a0a08080a0a08080a8a88080a0a08080a0a00000a0a00000a8a8808080808080a0a0808000000000a8a8808080800000a0a000000000000000e800c000a0008000f000c000a0008000e8008000a0008000f0000000a0000000e800c00080008000f000c00000000000e800800080000000f0000000000000e080e080a080a080e080e080a080a080a080a080a080a080a000a000a000a000e080e08080808080e080e08080008000a080a08000000000a000a00000000000c0c0c0c080808080c0c0c0c08080808080808080808080800000000000000000c0c0c0c080808080c0c0c0c00000000080808080000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a02020202020202020a0a0a0a080808080a0a0a0a000000000a0a0a0a000000000202020200000000000e000e000a000a000f000f000a000a000a000a000a000a0003000300020002000e000e00080008000f000f00000000000a000a0000000000030003000000000c888c88880808080c880c8808080808088888888808080808800880080008000c888c88880808080c880c8808000800088888888000000008800880000000000c8c8c8c880808080c0c0c0c08080808088888888808080800000000000000000c8c8c8c880808080c0c0c0c000000000888888880000000000000000000000008888888880808080808080808080808088888888808080800000000000000000888888888080808080808080000000008888888800000000000000000000000000c800c80080008000c000c0008000800088008800800080000000000000000000c800c80080008000c000c000000000008800880000000000000000000000000000e8880000a0800000e8800000a0800000aa880000a0800000aa000000a0000000e888000080800000e880000080000000aa88000000000000aa00000000000000c8c8000080800000c0c000008080000088880000808000000000000000000000c8c8000080800000c0c000000000000088880000000000000000000000000000a8a80000a0a00000a0a00000a0a00000aaaa0000a0a000002222000020200000a8a8000080800000a0a0000000000000aaaa000000000000222200000000000000e8000000a0000000f0000000a0000000aa000000a00000003200000020000000e800000080000000f000000000000000aa000000000000003300000000a8888080a8888080a8808080a8808080a8888080a8888080a8808000a8808000888880808888808088008000880080008888000088880000880000008800000088888080888880808080808080808080888880808888808080800000808000008888808088888080000000000000000088880000888800000000000000000000a8a88080a8a88080a0a08080a0a08080a8a88080a8a88080a0a00000a0a00000888880808888808000000000000000008888000088880000000000000000000000a8008000a8008000a0008000a0008000a8008000a8008000a0000000a000000088008000880080000000000000000000880000008800000000000000000000a080a080a080a080a080a080a080a080a080a080a080a080a000a000a000a000808080808080808080008000800080000000000000000000000000000000000080808080808080808080808080808080808080808080808000000000000000008080808080808080000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a02020202020202020808080808080808000000000000000000000000000000000000000000000000000a000a000a000a000a000a000a000a000a000a000a000a000200020002000200080008000800080000000000000000000000000000000000000000000000000888888888888888888808880888088808888888888888888880088008800880088888888888888888800880088008800080808080808080808000800080008008888888888888888808080808080808088888888888888880000000000000000888888888888888800000000000000000808080808080808000000000000000088888888888888888080808080808080888888888888888800000000000000008888888888888888000000000000000008080808080808080000000000000000008800880088008800800080008000800088008800880088000000000000000000880088008800880000000000000000000800080008000800000000000000000000a8880000a8880000a8800000a8800000aa880000aa880000aa000000aa000000888800008888000088000000880000000a0800000a0800000a0000000a00000088880000888800008080000080800000888800008888000000000000000000008888000088880000000000000000000008080000080800000000000000000000a8a80000a8a80000a0a00000a0a00000aaaa0000aaaa00002222000022220000888800008888000000000000000000000a0a00000a0a0000020200000202000000a8000000a8000000a0000000a0000000aa000000aa0000002200000022000000880000008800000000000000000000000a0000000a0000000300000003e080c080e080c080e080c080e080c080e0808080e0808080e0808000e0808000c080c080c080c080c000c000c000c000c0800000c0800000c0000000c0000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080c0c08080c0c00000c0c00000c0c0c0c0c0c0c0c04040404040404040c0c00000c0c000004040000040400000a0a08080a0a08080a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000808080808080808000000000000000008080000080800000000000000000000000e000c000e000c000f000c000f000c000e0008000e0008000f0000000f0000000c000c000c000c0005000400050004000c0000000c000000050000000500000e080e080e080e080e080e080e080e080a080a080a080a080a000a000a000a000c080c080c080c080c000c000c000c00000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c080808080808080800000000000000000c0c0c0c0c0c0c0c0404040404040404000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a02020202020202020808080808080808000000000000000000000000000000000000000000000000000e000e000e000e000f000f000f000f000a000a000a000a0003000300030003000c000c000c000c0005000500050005000000000000000000010001000100010c080c080c080c080c080c080c080c08080808080808080808000800080008000c080c080c080c080c000c000c000c00000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c080808080808080800000000000000000c0c0c0c0c0c0c0c04040404040404040000000000000000000000000000000008080808080808080808080808080808080808080808080800000000000000000808080808080808000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c00080008000800080000000000000000000c000c000c000c00040004000400040000000000000000000000000000000000000e0800000e0800000e0800000e0800000a0800000a0800000a0000000a0000000c0800000c0800000c0000000c000000000000000000000000000000000000000c0c00000c0c00000c0c00000c0c0000080800000808000000000000000000000c0c00000c0c00000404000004040000000000000000000000000000000000000a0a00000a0a00000a0a00000a0a00000a0a00000a0a000002020000020200000808000008080000000000000000000000000000000000000000000000000000000e0000000e0000000f0000000f0000000a0000000a00000003000000030000000c0000000c000000050000000500000000000000000000000110000001100000000e888c08000000000e880c08000000000e888808000000000e880800000000000cc88c08000000000cc00c00000000000cc88000000000000cc00000000000000c8c8c0c000000000c0c0c0c000000000c8c8808000000000c0c0000000000000ccccc0c0000000004444404000000000cccc0000000000004444000000000000a8a8808000000000a0a0808000000000a8a8808000000000a0a0000000000000888880800000000000000000000000008888000000000000000000000000000000e800c00000000000f000c00000000000e800800000000000f000000000000000cc00c000000000005400400000000000cc0000000000000055000000000000e080e08000000000e080e08000000000a080a08000000000a000a00000000000c080c08000000000c000c0000000000000000000000000000000000000000000c0c0c0c000000000c0c0c0c00000000080808080000000000000000000000000c0c0c0c000000000404040400000000000000000000000000000000000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a0000000002020202000000000808080800000000000000000000000000000000000000000000000000000000000e000e00000000000f000f00000000000a000a000000000003000300000000000c000c000000000005000500000000000000000000000000011001100000000c888c88800000000c880c8800000000088888888000000008800880000000000cc88cc8800000000cc00cc00000000000c080c08000000000c000c0000000000c8c8c8c800000000c0c0c0c00000000088888888000000000000000000000000cccccccc0000000044444444000000000c0c0c0c0000000004040404000000008888888800000000808080800000000088888888000000000000000000000000888888880000000000000000000000000808080800000000000000000000000000c800c80000000000c000c0000000000088008800000000000000000000000000cc00cc000000000044004400000000000c000c0000000000050005000000000000e888000000000000e880000000000000aa88000000000000aa00000000000000cc88000000000000cc000000000000000e080000000000000f00000000000000c8c8000000000000c0c000000000000088880000000000000000000000000000cccc00000000000044440000000000000c0c0000000000000505000000000000a8a8000000000000a0a0000000000000aaaa0000000000002222000000000000888800000000000000000000000000000a0a000000000000030300000000000000e800000000000000f000000000000000aa000000000000003300000000000000cc0000000000000055000000000000000f0000000100010116
def marked (m : ℕ) : Bool := bitmap.testBit m
def graph : SimpleGraph (Fin 15) where
  Adj u v := (neighbors v).testBit u.val
  symm := by
    have h : ∀ u v : Fin 15, (neighbors v).testBit u.val=true → (neighbors u).testBit v.val=true := by decide +kernel
    exact ⟨fun _ _ => h _ _⟩
  loopless := by
    have h : ∀ u : Fin 15, (neighbors u).testBit u.val=false := by decide +kernel
    exact ⟨fun u => by simp [h]⟩

def checkRange (start len : ℕ) : Bool := (List.range' start len).all (cert 15 neighbors marked)

theorem of_range (start len m : ℕ) (h : checkRange start len=true) (hlo : start ≤ m)
    (hhi : m < start + len) : cert 15 neighbors marked m = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨m-start,by omega,by omega⟩

def required (r m : ℕ) : Bool := (m &&& r)==r
def tally (r : ℕ) (base level : ℕ) : ℕ :=
  match level with
  | 0 => if marked base && required r base then 1 else 0
  | d+1 => tally r base d + tally r (base+2^d) d

theorem tally_eq (r b d : ℕ) :
    tally r b d=countAux (fun m => if marked m && required r m then 1 else 0) b (2^d) := by
  induction d generalizing b with
  | zero => simp [tally,countAux]
  | succ d ih =>
    rw [tally,pow_succ,Nat.mul_two,countAux_add,ih,ih]
end CoreCut1491
end

section
namespace CoreCut1491
def packed (r base bits : ℕ) (level : ℕ) : ℕ :=
  match level with
  | 0 => if bits.testBit 0 && required r base then 1 else 0
  | d+1 => if bits=0 then 0 else
      packed r base (bits%2^(2^d)) d+packed r (base+2^d) (bits >>> (2^d)) d

theorem packed_eq (r base bits level : ℕ)
    (same : ∀i, i<2^level → bits.testBit i=marked (base+i)) :
    packed r base bits level=tally r base level := by
  induction level generalizing base bits with
  | zero =>
    have h := same 0 (by decide)
    simpa only [packed,tally,Nat.add_zero] using congrArg (fun b : Bool => if b && required r base then 1 else 0) h
  | succ d ih =>
    by_cases hz : bits=0
    · rw [packed,if_pos hz,tally_eq,countAux_sum]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have h := same i (Finset.mem_range.mp hi)
      simp [hz] at h
      simp [h]
    · rw [packed,if_neg hz,tally]
      congr 1
      · apply ih
        intro i hi
        rw [Nat.testBit_mod_two_pow]
        simpa [hi] using same i (by rw [pow_succ]; omega)
      · apply ih
        intro i hi
        rw [Nat.testBit_shiftRight,Nat.add_assoc]
        apply same
        rw [pow_succ]; omega

theorem tally_packed (r : ℕ) : tally r 0 15=packed r 0 bitmap 15 :=
  (packed_eq r 0 bitmap 15 (fun i _ => by simp [marked])).symm
end CoreCut1491
end

def cut_three_ear_subdivision_core : SimpleGraph (Fin 15) := CoreCut1491.graph
