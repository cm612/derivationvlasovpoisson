module
public import ChaosF.Section4.Proofs.FrameOmitScaleCore

@[expose] public section
namespace ChaosF.Proofs

/-- The projection and absolute far-row errors can be paid using the
nominal inner-step height and the frameOmitPPlus bound for the real allowance.
The constants of the further sublists enter only this final budget. -/
theorem frame_omit_step_budget_num (N : ℕ) (hN : 2≤N)
    (C₀ Cf C' Cp Cs P proj far : ℝ) (hC₀ : 0≤C₀) (hCf : 0≤Cf) (hCp : 0≤Cp) (hCs : 1≤Cs) (hP : 0≤P)
    (m₀ mf m' : ℕ)
    (hallow : P≤(1+C₀)*logScale N^m₀*frameOmitPPlus (scH N) N)
    (hproj : proj≤scH N*(2*(C₀*logScale N^m₀)+(1+6*logScale N^2)*(C'*logScale N^m'))*P)
    (hfar : far≤(C'*logScale N^m'*P)*(Cf*logScale N^mf)*(2*scH N)*
      (scTau N+likelihoodScale N*charge N/frameOmitDm N^2)) :
    let M := m₀+m₀+m'+mf+2
    let K := (1+C₀)*(3*Cp*(2*C₀+7*max 0 C')+12*Cs*max 0 C'*Cf)
    Cp*scTau N*proj+Cs*far≤K*logScale N^M*scH N*(likelihoodScale N*powScale (-80000) N) := by
  intro M K
  let L := logScale N
  let h := scH N
  let τ := scTau N
  let p := likelihoodScale N
  let pp := frameOmitPPlus (scH N) N
  let A := max 0 C'
  let B := τ+p*charge N/frameOmitDm N^2
  have hL : 1≤L := RepulsiveChaos.StepRest.step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  have hh : 0≤h := by unfold h scH powScale; positivity
  have hτ : 0≤τ := by unfold τ scTau powScale; positivity
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hpp : 0≤pp := (frame_omit_pplus_num_le N hN).1
  have hA : 0≤A := le_max_left _ _
  have hB : 0≤B := by
    unfold B
    exact add_nonneg hτ (div_nonneg (mul_nonneg hp (by unfold charge; positivity)) (sq_nonneg _))
  have hscale := frame_omit_scales_num N hN
  have hsmall₁ : pp*τ≤3*p*powScale (-80000) N := hscale.2.2.2.2.1
  have hsmall₂ : pp*B≤6*p*powScale (-80000) N := hscale.2.2.2.2.2
  have hpow (k k' : ℕ) (hk : k≤k') : L^k≤L^k' := pow_le_pow_right₀ hL hk
  have hL2 : 1≤L^2 := one_le_pow₀ hL
  have hdom : 2*(C₀*L^m₀)+(1+6*L^2)*(C'*L^m')≤(2*C₀+7*A)*L^(m₀+m'+2) := by
    have h₁ := mul_le_mul_of_nonneg_left (hpow m₀ (m₀+m'+2) (by omega)) (show 0≤2*C₀ by positivity)
    have h₂ : (1+6*L^2)*(C'*L^m')≤7*A*L^(m₀+m'+2) := by
      calc
        _ ≤ (1+6*L^2)*(A*L^m') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hL0 _)) (by positivity)
        _ ≤ (7*L^2)*(A*L^m') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 7*A*L^(2+m') := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (2+m') (m₀+m'+2) (by omega)) (by positivity)
    linarith only [h₁,h₂]
  have hproj' : proj≤h*((2*C₀+7*A)*L^(m₀+m'+2))*((1+C₀)*L^m₀*pp) := by
    refine hproj.trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdom hh) hP).trans ?_
    exact mul_le_mul_of_nonneg_left hallow (by positivity)
  have hPr : Cp*τ*proj≤(3*Cp*(2*C₀+7*A)*(1+C₀))*L^M*h*(p*powScale (-80000) N) := by
    calc
      _ ≤ Cp*τ*(h*((2*C₀+7*A)*L^(m₀+m'+2))*((1+C₀)*L^m₀*pp)) :=
        mul_le_mul_of_nonneg_left hproj' (mul_nonneg hCp hτ)
      _ = (Cp*(2*C₀+7*A)*(1+C₀))*L^(m₀+m'+2+m₀)*h*(pp*τ) := by rw [pow_add]; ring
      _ ≤ (Cp*(2*C₀+7*A)*(1+C₀))*L^M*h*(3*p*powScale (-80000) N) := by
        have hpow' := hpow (m₀+m'+2+m₀) M (by unfold M; omega)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (by positivity)) hh)
          hsmall₁ (mul_nonneg hpp hτ) (by positivity)
      _ = _ := by ring
  have hfar' : far≤(A*L^m'*((1+C₀)*L^m₀*pp))*(Cf*L^mf)*(2*h)*B := by
    refine hfar.trans ?_
    have hmul := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 C') (pow_nonneg hL0 _)) hP).trans
      (mul_le_mul_of_nonneg_left hallow (by positivity : 0≤A*L^m'))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity)) (by positivity)) hB
  have hFar : Cs*far≤(12*Cs*A*Cf*(1+C₀))*L^M*h*(p*powScale (-80000) N) := by
    calc
      _ ≤ Cs*((A*L^m'*((1+C₀)*L^m₀*pp))*(Cf*L^mf)*(2*h)*B) :=
        mul_le_mul_of_nonneg_left hfar' (by linarith)
      _ = (2*Cs*A*Cf*(1+C₀))*L^(m'+m₀+mf)*h*(pp*B) := by rw [pow_add,pow_add]; ring
      _ ≤ (2*Cs*A*Cf*(1+C₀))*L^M*h*(6*p*powScale (-80000) N) := by
        have hpow' := hpow (m'+m₀+mf) M (by unfold M; omega)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (by positivity)) hh) hsmall₂
          (mul_nonneg hpp hB) (by positivity)
      _ = _ := by ring
  exact (add_le_add hPr hFar).trans_eq (by unfold K; ring)


end ChaosF.Proofs
