import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_config_nonempty

Topic: data_structures   Node: 509c159ed2be

Provenance: helper lemma. arXiv:2612.15821 Definition 18

There exists an ExpressList configuration: for instance, with m = 2 and each gap equal to 2.
-/

/-- Existence of an ExpressList configuration. -/
theorem express_list_config_nonempty : Nonempty ExpressListConfig := ⟨⟨2, le_refl 2, fun _ => 2, fun _ => le_refl 2⟩⟩
