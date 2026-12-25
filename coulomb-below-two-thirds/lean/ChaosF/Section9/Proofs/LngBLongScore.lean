module

public import ChaosF.Section9.Proofs.LngBScoreData
public import ChaosF.Section9.Proofs.LngBScoreGain
public import ChaosF.Section9.Proofs.LngBScoreTime
public import ChaosF.Section3.Proofs.VelA
public import ChaosF.Section3.WorkUnif

/-! # Long fixed-set score from the uniform score and bump estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_long_score (hwork : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (Ce : ℝ) (hCe : 0 < Ce) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = E.ζ → D.β = E.β → D.φ = E.φ → Ready P D T pad Cf cf E.f → ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) → |setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) := by
  obtain ⟨m,κ,hκ,hinput⟩ := lngB_score_input ζ hζ T pad Cf cf Ce hCe
  refine ⟨m,κ,hκ,?_⟩
  intro P hP
  obtain ⟨C₀,hC₀,Ni,hi⟩ := hinput P hP
  obtain ⟨C,hC,Nw,hw⟩ := hwork Cf T pad Cf cf (1/10000) C₀ eta
    (by norm_num [sigmaStar,eta]) hC₀ (by norm_num [sigmaStar,eta]) 3 vlc_psi
    vlc_psi_contDiff (fun _ hx => vlc_psi_one hx) (fun _ hx => vlc_psi_zero hx) vlc_psi_range
  obtain ⟨Ng,hg⟩ := lngB_score_gain P.CR C hP.pos.2.1 hC
  obtain ⟨Nt,ht⟩ := lngB_score_time pad
  refine ⟨10 * eta, by norm_num [eta],max (max Ni Nw) (max Ng Nt),?_⟩
  intro E hE hζE hT N hn hN D he hβ _ hR H hh hk hcost
  have hD := hR.physical
  have hdata := hi N (by omega) hN E.f D (he.trans hζE) hR H hh hk hcost
  obtain ⟨hU,hτ,htime⟩ := ht N (by omega) hN D hD hR.data.pad_pos
  have hz : CutoffBound Cf D.ζ := he.symm ▸ hE.core
  have hscore := (hw D.ζ hD.cut hz N (by omega) hN (lngB_inh_par D)
    (before D H H.len) (fun _ => 0) D.γ D.tf hdata hU hτ).1 E.f hR.data D.t₀ hD.start htime
  rw [lngB_score_set E D _ he hβ hD.range.1]
  exact hscore.trans (hg N (by omega) hN D hD.beta hR.k_low hR.k_up)

end ChaosF.Proofs
