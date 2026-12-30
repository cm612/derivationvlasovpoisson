module

public import ChaosF.Final.Proofs.SmcSep5
public import ChaosF.Final.Proofs.SmcSep1

/-! # Part F, `smc_sep_compl`: the pair bound at a fixed time, and the null set of `goodInitial`.

`smc_pair_prob`: `P(Z in goodInitial, |x_i - x_j|(s) <= 2r, |Lambda_s| <= l) <= e^l C0 M vol(B(0,2r))`, from the transfer
(`smc_transfer`) and the spatial pair mass (`smc_pair_mass`). `smc_good_null`: the core good set is conull. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The pair bound at a fixed time `s ∈ [0,T]`, for the event that the pair is `<= 2r` apart with likelihood `<= ℓ`. -/
theorem smc_pair_prob {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) (hDV : DensityVersion ζ β f N) {s : ℝ} (hs : s ∈ Icc 0 T)
    (ℓ r M : ℝ) (hr : 0 ≤ r) (hM0 : 0 ≤ M)
    (hMv : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c₀ * ‖v‖)) ≤ ENNReal.ofReal M) (i j : Fin N) (hij : i ≠ j) :
    productLaw f 0 N {Z | Z ∈ goodInitial ζ β ∧ ‖(particleFlow ζ β s Z i).1 - (particleFlow ζ β s Z j).1‖ ≤ 2 * r ∧
        |likelihood ζ β f s Z| ≤ ℓ} ≤
      ENNReal.ofReal (Real.exp ℓ) * (ENNReal.ofReal (C₀ * M) * volume (Metric.closedBall (0 : Pos) (2 * r))) := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have hg : ∀ z : Phase, 0 ≤ f s z ∧ f s z ≤ C₀ * Real.exp (-c₀ * ‖z.2‖) :=
    fun z => ⟨(hf.positive s hsw z).le, ChaosF.Proofs.vp_dens_exp T pad C₀ c₀ f hf s hsw z⟩
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f s)) := smc_init_prob hf hsw
  have hmass := smc_pair_mass (N := N) (f s) C₀ c₀ M hf.C_pos.le hM0 hg hMv r hr i j hij
  have hE : MeasurableSet {Y : Config N | ‖(Y i).1 - (Y j).1‖ ≤ 2 * r} :=
    measurableSet_le ((((measurable_fst.comp (measurable_pi_apply i))).sub
      (measurable_fst.comp (measurable_pi_apply j))).norm) measurable_const
  have htr := smc_transfer hf ζ hζ β (by omega) hDV hs ℓ _ hE
  calc productLaw f 0 N {Z | Z ∈ goodInitial ζ β ∧ ‖(particleFlow ζ β s Z i).1 - (particleFlow ζ β s Z j).1‖ ≤ 2 * r ∧
        |likelihood ζ β f s Z| ≤ ℓ}
      ≤ ENNReal.ofReal (Real.exp ℓ) * productLaw f s N {Y : Config N | ‖(Y i).1 - (Y j).1‖ ≤ 2 * r} := htr
    _ ≤ ENNReal.ofReal (Real.exp ℓ) * (ENNReal.ofReal (C₀ * M) * volume (Metric.closedBall (0 : Pos) (2 * r))) :=
        mul_le_mul_of_nonneg_left hmass zero_le

/-- The product law of a datum is absolutely continuous with respect to `volume`. -/
theorem smc_prod_ac {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) :
    productLaw f 0 N ≪ (volume : Measure (Config N)) := by
  have hmeas : Measurable (f 0) :=
    (fin_dens_chaos hf.toBaseData (t := 0) ⟨by linarith [hf.pad_pos, hf.T_pos], by linarith [hf.pad_pos, hf.T_pos]⟩).meas
  have e : productLaw f 0 N = (volume : Measure (Config N)).withDensity
      (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity (N := N) hmeas
  rw [e]
  exact withDensity_absolutelyContinuous _ _

/-- The core good set is conull, so it is `productLaw`-conull: its complement has probability zero. -/
theorem smc_good_null (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) {T pad C₀ c₀ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) :
    productLaw f 0 N (goodInitial ζ β)ᶜ = 0 := by
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hK := ChaosF.Proofs.tag_flowKernel ζ hζ hε
  have hnull := (BarrierProofs.bf_flow_general (coreForce ζ (coreRadius β N)) hK N (by omega)).2.1
  have hgI : General.goodInitial (N := N) (coreForce ζ (coreRadius β N)) = goodInitial ζ β := rfl
  rw [← hgI]
  exact smc_prod_ac hf N hnull

end ChaosF
