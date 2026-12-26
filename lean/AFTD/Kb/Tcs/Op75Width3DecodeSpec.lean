import AFTD.Prelude
import AFTD.Kb.Tcs.Op75ParseNatSpec
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.ReluEncodeVec3
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.Op75ParseNat
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# op75_width3_decode_spec

Topic: np_completeness   Node: 55512b5088b1

Provenance: helper lemma. OP-75, arXiv:2610.06092, Corollary 5.12 and Remark 5.15. Explicit binary certificate verification for the width-three NP membership direction.

For any Boolean word w and width-three network N, the binary decoder returns N exactly when w is the canonical encoding of N.
-/

namespace Op75Decode

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev W := List Bool
abbrev V := Fin 3 → ℚ
abbrev L := ReLUHiddenLayer 3

def unSign (b : Bool) (n : ℕ) : ℤ := if b then -(n : ℤ) else n

theorem unSign_num (z : ℤ) : unSign (decide (z < 0)) z.natAbs = z := by
  simp only [unSign, decide_eq_true_eq]
  split <;> omega

theorem read_nat (n : ℕ) (r : W) :
    op75_parse_nat (relu_encode_nat n ++ r) = some (n, r, decide (n ≠ 0)) :=
  (op75_parse_nat_spec _ _ _ _).2 ⟨rfl, rfl⟩

-- Reject zero denominators, non-reduced fractions and signed zero by
-- comparing the normalized value's encoding with the two fields read.
def rat : W → Option (ℚ × W)
  | [] => none
  | b :: w =>
      (op75_parse_nat w).bind fun a =>
      (op75_parse_nat a.2.1).bind fun d =>
      let x := mkRat (unSign b a.1) d.1
      if relu_encode_rat x = (b :: relu_encode_nat a.1) ++ relu_encode_nat d.1
      then some (x, d.2.1) else none

theorem rat_complete (x : ℚ) (r : W) :
    rat (relu_encode_rat x ++ r) = some (x,r) := by
  simp only [relu_encode_rat, relu_encode_int, List.append_assoc, List.cons_append,
    rat, read_nat, Option.bind_some, unSign_num, Rat.mkRat_self, ↓reduceIte]

theorem rat_end (x : ℚ) : rat (relu_encode_rat x) = some (x,[]) := by
  simpa only [List.append_nil] using rat_complete x []

theorem rat_sound (w : W) (x : ℚ) (r : W) (h : rat w = some (x,r)) :
    w = relu_encode_rat x ++ r := by
  cases w with
  | nil => simp [rat] at h
  | cons b w =>
      simp only [rat, Option.bind_eq_some_iff] at h
      obtain ⟨⟨n,u,nz⟩, hn, ⟨d,t,dz⟩, hd, he⟩ := h
      have hw := ((op75_parse_nat_spec w n u nz).1 hn).1
      have hu := ((op75_parse_nat_spec u d t dz).1 hd).1
      change (if relu_encode_rat (mkRat (unSign b n) d) =
                (b :: relu_encode_nat n) ++ relu_encode_nat d
              then some (mkRat (unSign b n) d,t) else none) = some (x,r) at he
      split at he
      · rename_i hc
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
        rw [hc, hw, hu]
        simp only [List.append_assoc, List.cons_append]
      · contradiction

theorem three_eta {α : Type} (v : Fin 3 → α) : ![v 0, v 1, v 2] = v := by
  funext i
  fin_cases i <;> rfl

def vec (w : W) : Option (V × W) :=
  (rat w).bind fun a =>
  (rat a.2).bind fun b =>
  (rat b.2).bind fun c =>
  some (![a.1,b.1,c.1], c.2)

theorem vec_complete (v : V) (r : W) :
    vec (relu_encode_vec3 v ++ r) = some (v,r) := by
  simp only [vec, relu_encode_vec3, List.append_assoc, rat_complete, Option.bind_some, three_eta]

theorem vec_sound (w : W) (v : V) (r : W) (h : vec w = some (v,r)) :
    w = relu_encode_vec3 v ++ r := by
  simp only [vec, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,t⟩, ha, ⟨b,u⟩, hb, ⟨c,s⟩, hc, he⟩ := h
  have h1 := rat_sound w a t ha
  have h2 := rat_sound t b u hb
  have h3 := rat_sound u c s hc
  change some (![a,b,c],s) = some (v,r) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [h1,h2,h3]
  simp only [relu_encode_vec3, List.append_assoc]
  rfl

def layer (w : W) : Option (L × W) :=
  (vec w).bind fun a =>
  (vec a.2).bind fun b =>
  (vec b.2).bind fun c =>
  (vec c.2).bind fun d =>
  some (⟨![a.1,b.1,c.1], d.1⟩, d.2)

theorem layer_complete (l : L) (r : W) :
    layer (relu_encode_hidden_layer3 l ++ r) = some (l,r) := by
  simp only [layer, relu_encode_hidden_layer3, List.append_assoc, vec_complete,
    Option.bind_some, three_eta]

theorem layer_sound (w : W) (l : L) (r : W) (h : layer w = some (l,r)) :
    w = relu_encode_hidden_layer3 l ++ r := by
  simp only [layer, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,t⟩, ha, ⟨b,u⟩, hb, ⟨c,s⟩, hc, ⟨d,z⟩, hd, he⟩ := h
  have h1 := vec_sound w a t ha
  have h2 := vec_sound t b u hb
  have h3 := vec_sound u c s hc
  have h4 := vec_sound s d z hd
  change some ((⟨![a,b,c],d⟩ : L),z) = some (l,r) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [h1,h2,h3,h4]
  simp only [relu_encode_hidden_layer3, List.append_assoc]
  rfl

def encLayers (ls : List L) : W :=
  ls.flatMap (fun l => true :: relu_encode_hidden_layer3 l) ++ [false]

theorem enc_cons (l : L) (ls : List L) :
    encLayers (l :: ls) = true :: (relu_encode_hidden_layer3 l ++ encLayers ls) := by
  simp only [encLayers, List.flatMap_cons, List.append_assoc, List.cons_append]

theorem enc_length (ls : List L) : ls.length ≤ (encLayers ls).length := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
      rw [enc_cons, List.length_cons, List.length_cons, List.length_append]
      omega

def layers : ℕ → W → Option (List L × W)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: w => some ([], w)
  | fuel + 1, true :: w =>
      (layer w).bind fun a =>
      (layers fuel a.2).bind fun b =>
      some (a.1 :: b.1, b.2)

theorem layers_complete (ls : List L) (r : W) (fuel : ℕ) (hf : ls.length < fuel) :
    layers fuel (encLayers ls ++ r) = some (ls,r) := by
  induction ls generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => rfl
  | cons l ls ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hs : ls.length < fuel := by rw [List.length_cons] at hf; omega
          simp only [enc_cons, List.cons_append, List.append_assoc, layers, layer_complete,
            Option.bind_some, ih fuel hs]

theorem layers_sound (fuel : ℕ) (w : W) (ls : List L) (r : W)
    (h : layers fuel w = some (ls,r)) : w = encLayers ls ++ r := by
  induction fuel generalizing w ls with
  | zero => simp [layers] at h
  | succ fuel ih =>
      cases w with
      | nil => simp [layers] at h
      | cons b w =>
          cases b with
          | false =>
              simp only [layers, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              rfl
          | true =>
              simp only [layers, Option.bind_eq_some_iff] at h
              obtain ⟨⟨l,t⟩, hl, ⟨xs,u⟩, hx, he⟩ := h
              have ht := layer_sound w l t hl
              change some (l :: xs,u) = some (ls,r) at he
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
              have hu := ih t xs hx
              rw [enc_cons,ht,hu]
              simp only [List.cons_append, List.append_assoc]

theorem enc_net (N : ReLUNetwork 3) :
    relu_network3_encode N = relu_encode_vec3 N.in_weight ++
      (relu_encode_vec3 N.in_bias ++ (encLayers N.layers ++
        (relu_encode_vec3 N.out_weight ++ relu_encode_rat N.out_bias))) := by
  simp only [relu_network3_encode, encLayers, List.append_assoc]

def netAux (fuel : ℕ) (w : W) : Option (ReLUNetwork 3) :=
  (vec w).bind fun a =>
  (vec a.2).bind fun b =>
  (layers fuel b.2).bind fun c =>
  (vec c.2).bind fun d =>
  (rat d.2).bind fun e =>
  if e.2 = [] then some ⟨a.1, b.1, c.1, d.1, e.1⟩ else none

def net (w : List Bool) : Option (ReLUNetwork 3) := netAux (w.length + 1) w

theorem net_complete (N : ReLUNetwork 3) (fuel : ℕ) (hf : N.layers.length < fuel) :
    netAux fuel (relu_network3_encode N) = some N := by
  have hl := layers_complete N.layers
    (relu_encode_vec3 N.out_weight ++ relu_encode_rat N.out_bias) fuel hf
  simp only [netAux, enc_net, vec_complete, hl, rat_end, Option.bind_some,
    ↓reduceIte]

theorem net_sound (fuel : ℕ) (w : W) (N : ReLUNetwork 3) (h : netAux fuel w = some N) :
    relu_network3_encode N = w := by
  simp only [netAux, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,t⟩, ha, ⟨b,u⟩, hb, ⟨ls,s⟩, hc, ⟨d,z⟩, hd, ⟨e,r⟩, he, hf⟩ := h
  have h1 := vec_sound w a t ha
  have h2 := vec_sound t b u hb
  have h3 := layers_sound fuel u ls s hc
  have h4 := vec_sound s d z hd
  have h5 := rat_sound z e r he
  change (if r = [] then some (⟨a,b,ls,d,e⟩ : ReLUNetwork 3) else none) = some N at hf
  split at hf
  · rename_i hr
    rw [← Option.some.inj hf, enc_net, h1, h2, h3, h4, h5, hr, List.append_nil]
  · contradiction

end Op75Decode

theorem op75_width3_decode_spec (w : List Bool) (N : ReLUNetwork 3) :
    Op75Decode.net w = some N ↔ relu_network3_encode N = w := by
  constructor
  · exact Op75Decode.net_sound (w.length + 1) w N
  · rintro rfl
    unfold Op75Decode.net
    apply Op75Decode.net_complete
    have h := Op75Decode.enc_length N.layers
    rw [Op75Decode.enc_net]
    simp only [List.length_append]
    omega
