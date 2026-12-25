module
public import ChaosF.Section7.Proofs.SignedImpulseRates
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.S7
open Set Filter S6

/-- Fixed logarithmic losses from the class count, list entropy, and
geometric constants can all be absorbed in the frozen near rates.
The smallest of the four tree masses is the only mass needed here. -/
theorem signed_near_log_margins (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 1 ≤ N → ∀ L : Restart N, L.Outer →
      let x : ℝ := N
      let y := x^(-0.09:ℝ)
      let p := pPlus L.I.h N
      let q := charge N
      let τ := scTau N
      let Γ := scGam N
      let h := L.I.h
      let W := x*τ^5*ff N
      let B := q/scRf N^2
      ∀ t : ℝ, 0 ≤ t → t ≤ C*(logScale N)^m*p →
        t*Γ^2*B ≤ ε*W ∧ t*Γ*L.sq*y ≤ ε ∧ t*Γ^2*h*y^2 ≤ ε := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (2*C) (0.01:ℝ) ε m (by norm_num) hε)
  refine ⟨N₀,?_⟩
  intro N hN₀' hN L hOuter
  let x : ℝ := N
  let y := x^(-0.09:ℝ)
  let p := pPlus L.I.h N
  let q := charge N
  let τ := scTau N
  let Γ := scGam N
  let h := L.I.h
  let W := x*τ^5*ff N
  let B := q/scRf N^2
  have hx0 : 0 < x := by change (0:ℝ)<(N:ℝ); exact_mod_cast (show 0<N by omega)
  have hlog : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_nonneg
    have hN' : (1:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hΓ : 0 < Γ := by unfold Γ scGam powScale; positivity
  have hτ : 0 < τ := by unfold τ scTau powScale; positivity
  have hh : 0 < h := by unfold h; rw [hOuter.1]; unfold sch1 powScale; positivity
  have hR : 0 < scRf N := by unfold scRf powScale; positivity
  have hq : 0 < q := by unfold q charge; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hW : 0 < W := by unfold W ff τ; positivity
  have hy : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hlogs : 2*C*(logScale N)^m*x^(-0.01:ℝ) ≤ ε := hN₀ N hN₀'
  obtain ⟨h₁,h₂,h₃,_,_⟩ := signed_impulse_rate_margins L hOuter hN
  change ∀ t : ℝ, 0≤t → t≤C*(logScale N)^m*p →
    t*Γ^2*B≤ε*W ∧ t*Γ*L.sq*y≤ε ∧ t*Γ^2*h*y^2≤ε
  intro t ht ht'
  have hc : 0 ≤ C*(logScale N)^m := by positivity
  have h₁' : p*Γ^2*B ≤ 2*x^(-0.01:ℝ)*W := (div_le_iff₀ hW).mp h₁
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ((C*(logScale N)^m)*p)*Γ^2*B := by gcongr
      _ = (C*(logScale N)^m)*(p*Γ^2*B) := by ring
      _ ≤ (C*(logScale N)^m)*(2*x^(-0.01:ℝ)*W) := mul_le_mul_of_nonneg_left h₁' hc
      _ = (2*C*(logScale N)^m*x^(-0.01:ℝ))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlogs hW.le
  · calc
      _ ≤ ((C*(logScale N)^m)*p)*Γ*L.sq*y := by gcongr
      _ = (C*(logScale N)^m)*(p*Γ*L.sq*y) := by ring
      _ ≤ (C*(logScale N)^m)*(2*x^(-0.01:ℝ)) := mul_le_mul_of_nonneg_left h₂ hc
      _ = 2*C*(logScale N)^m*x^(-0.01:ℝ) := by ring
      _ ≤ _ := hlogs
  · calc
      _ ≤ ((C*(logScale N)^m)*p)*Γ^2*h*y^2 := by gcongr
      _ = (C*(logScale N)^m)*(p*Γ^2*h*y^2) := by ring
      _ ≤ (C*(logScale N)^m)*(2*x^(-0.01:ℝ)) := mul_le_mul_of_nonneg_left h₃ hc
      _ = 2*C*(logScale N)^m*x^(-0.01:ℝ) := by ring
      _ ≤ _ := hlogs

end ChaosF.S7
