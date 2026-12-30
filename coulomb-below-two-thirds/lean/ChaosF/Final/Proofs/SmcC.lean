module

public import ChaosF.Final.Proofs.SmcB

/-! # Part F, `main_smooth_core` by coupling: L2 (`smc_lik_eq`).

On `smc_G` both log-likelihoods are `log ∏ f_0(Z_i) - log f_t^{⊗N}(Z(t))`: the density version `fin_density` (F2, for the `K`
flow and for the core flow, which is the `K`-flow with `K = coreForce`) gives the first term, `smc_flow_eq` the flow. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- L2 (`smc_lik_eq`): on `smc_G` the likelihood of the `K`-system is the core likelihood on `[0,T]`. -/
theorem smc_lik_eq (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 1 ≤ N) (K : Pos → Pos)
    (hK : smc_Core ζ β C₁ N K) (Z : Config N) (hZ : Z ∈ smc_G ζ β T K) :
    ∀ t ∈ Icc 0 T, General.likelihood K f t Z = likelihood ζ β f t Z := by
  intro t ht
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have h0 : fin_Dens f 0 := fin_dens_chaos hf.toBaseData (t := 0) ⟨by linarith [hf.pad_pos, hf.T_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hK' : General.FlowKernel K := smc_flowKernel ζ hζ β C₁ N hN K hK
  have hflow := smc_flow_eq ζ hζ β C₁ T N hN K hK Z hZ t ht
  have hZK : Z ∈ General.goodInitial K := hZ.2
  have hZC : Z ∈ goodInitial ζ β := hZ.1.1
  have hDK := (fin_density hK' h0 hN).2.2.2 t Z hZK
  have hDC := (fin_density (ChaosF.Proofs.tag_flowKernel ζ hζ hε) h0 hN).2.2.2 t Z hZC
  have hDC' : particleDensity ζ β f t (particleFlow ζ β t Z) = ∏ i, f 0 (Z i) := hDC
  unfold General.likelihood likelihood
  rw [if_pos hZK, if_pos hZC, hDK, hflow, hDC']

end ChaosF
