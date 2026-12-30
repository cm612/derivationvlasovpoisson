module

public import ChaosF.Section9.Proofs.LngBScoreData
public import ChaosF.Section9.Proofs.LngBScoreGain
public import ChaosF.Section9.Proofs.LngBScoreTime
public import ChaosF.Section9.Proofs.LongVelBridge
public import ChaosF.Gen.PotBumps

/-! # Long fixed-set score for a general velocity field `s = grad_v h` (step B, special case `long_score`)

`lngB_long_score` (LngBLongScore.lean, unchanged) uses the signed bound of `Work.signed_score_bumps_unif` for the score
`s = score f`.  Here the velocity field is any `E.s` with a potential `h` of `PotData` (`gen_pot_signed`); the rest of the
argument is the same.  The old theorem is kept as it is and is not derived from this one. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_long_score_pot (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (hpad : 0 < pad) (Ce : ℝ) (hCe : 0 < Ce) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ h : ℝ → Phase → ℝ, PotData E.T pad Cf h E.s →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = E.ζ → D.β = E.β → D.φ = E.φ → Ready P D T pad Cf cf E.f → ∀ H : Entries N, IsHistory D H →
        ((before D H H.len).card : ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) →
        |setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) := by
  obtain ⟨m,κ,hκ,hinput⟩ := lngB_score_input ζ hζ T pad Cf cf Ce hCe
  refine ⟨m,κ,hκ,?_⟩
  intro P hP
  obtain ⟨C₀,hC₀,Ni,hi⟩ := hinput P hP
  obtain ⟨C,hC,Nw,hw⟩ := ChaosF.Gen.gen_pot_signed Cf (1/10000) C₀ eta (by norm_num [sigmaStar,eta]) hC₀
    (by norm_num [sigmaStar,eta]) 3 T pad Cf hpad
  obtain ⟨Ng,hg⟩ := lngB_score_gain P.CR C hP.pos.2.1 hC
  obtain ⟨Nt,ht⟩ := lngB_score_time pad
  refine ⟨10 * eta, by norm_num [eta],max (max Ni Nw) (max Ng Nt),?_⟩
  intro E hE hζE hT h hh N hn hN D he hβ _ hR H hh' hk hcost
  have hD := hR.physical
  have hdata := hi N (by omega) hN E.f D (he.trans hζE) hR H hh' hk hcost
  obtain ⟨hU,hτ,htime⟩ := ht N (by omega) hN D hD hR.data.pad_pos
  have hz : CutoffBound Cf D.ζ := he.symm ▸ hE.core
  have hh_T : PotData T pad Cf h E.s := by rw [← hT]; exact hh
  have hscore := hw D.ζ hD.cut hz N (by omega) hN (lngB_inh_par D)
    (before D H H.len) (fun _ => 0) D.γ D.tf hdata hU hτ h E.s hh_T D.t₀ hD.start htime
  rw [lngB_score_set E D _ he hβ hD.range.1]
  exact hscore.trans (hg N (by omega) hN D hD.beta hR.k_low hR.k_up)

end ChaosF.Proofs
