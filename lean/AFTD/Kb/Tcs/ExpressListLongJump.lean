import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig
import AFTD.Kb.Tcs.ExpressListP
import AFTD.Kb.Tcs.ExpressListStation

/-!
# express_list_long_jump

Topic: data_structures   Node: 1d7647dc436d

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

In an ExpressList configuration cfg with block length P = express_list_p cfg and phase k = s % P, the long jump of node s is s - g_{j-1} - 1 if k is the station express_list_station cfg j (where station indices are modulo cfg.m), and s - 2^i * P - 1 if k is bit phase number i (the index of k among all non-station phases in [0, P) in increasing order), with natural subtraction truncating at 0.
-/

/-- The long jump LJ(s) of node s in an ExpressList configuration: jumps over the previous group if s is at a station, or back 2^i blocks if s is at bit phase i. -/
def express_list_long_jump (cfg : ExpressListConfig) (s : ℕ) : ℕ := let P := express_list_p cfg
  let k := s % P
  match (List.finRange cfg.m).find? (fun j => express_list_station cfg j = k) with
  | some j =>
    let prev_gap := cfg.g ⟨(j.val + cfg.m - 1) % cfg.m, Nat.mod_lt _ (by have hm := cfg.hm; omega)⟩
    s - prev_gap - 1
  | none =>
    let bit_phases := (List.range P).filter (fun p => ((List.finRange cfg.m).find? (fun j => express_list_station cfg j = p)).isNone)
    let i := bit_phases.idxOf k
    s - 2^i * P - 1
