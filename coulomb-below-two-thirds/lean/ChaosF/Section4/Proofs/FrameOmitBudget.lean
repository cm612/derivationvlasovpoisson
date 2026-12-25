module
public import ChaosF.Section4.Proofs.FrameOmitScaleCore
public import ChaosF.Section4.Proofs.FrameOmitBudgetCore
public import ChaosF.Section4.Proofs.FrameOmitScales

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S9

theorem frame_omit_step_budget (N : ℕ) (hN : 2≤N)
    (C₀ Cf C' Cp Cs P proj far : ℝ) (hC₀ : 0≤C₀) (hCf : 0≤Cf) (hCp : 0≤Cp) (hCs : 1≤Cs) (hP : 0≤P)
    (m₀ mf m' : ℕ)
    (hallow : P≤(1+C₀)*logScale N^m₀*pPlus (scH N) N)
    (hproj : proj≤scH N*(2*(C₀*logScale N^m₀)+(1+6*logScale N^2)*(C'*logScale N^m'))*P)
    (hfar : far≤(C'*logScale N^m'*P)*(Cf*logScale N^mf)*(2*scH N)*
      (scTau N+likelihoodScale N*charge N/dm N^2)) :
    let M := m₀+m₀+m'+mf+2
    let K := (1+C₀)*(3*Cp*(2*C₀+7*max 0 C')+12*Cs*max 0 C'*Cf)
    Cp*scTau N*proj+Cs*far≤K*logScale N^M*scH N*(likelihoodScale N*powScale (-80000) N) :=
  frame_omit_step_budget_num N hN C₀ Cf C' Cp Cs P proj far hC₀ hCf hCp hCs hP
    m₀ mf m' hallow hproj hfar

end ChaosF.Proofs
