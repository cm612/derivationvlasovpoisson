module

public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.RegHyp

/-! # Part F, Section 3: the bootstrap hypothesis `rb_Hyp` in the Setup form (prefix `dp_`)

`dp_hyp_setup`: for a block satisfying `Block.Ready`, the bootstrap hypothesis `rb_Hyp D H D.tf` holds, for `N` large.
It is immediate from the field `velocity'` of `RegularBounds` (the constant `5/2 ≤ 3`), and the regular bounds are
those of the width constant `K` of `Block.Ready` (the field `reg : RegK T pad Cf cf K`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ}

/-- **The bootstrap hypothesis in the Setup form** (`dp_hyp_setup`). -/
theorem dp_hyp_setup (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → rb_Hyp D H D.tf := by
  obtain ⟨C, c, _hC, _hc, m, N₀, hreg⟩ := hK m₀ m₁ CR hCR
  refine ⟨N₀, fun f N hN hn2 D hR H hH => ?_⟩
  have hrb := hreg f hR.data N hN hn2 D hR.physical hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  intro u hu j hje hk
  have hδ : 0 ≤ D.δ₀ j := le_trans (dps_sc_pos hn2 ed0).le (dp_delta_ge (by omega) D j)
  have hA : 0 ≤ H.Amax D u j := rh_Amax_nonneg D hR.physical H hH hu.1 j
  have h := (hrb.velocity' u hu j hje hk).2
  nlinarith

end ChaosF.Proofs

end
