module

public import RieszChaos.ProofsB.Cut.SubMiddleAssemble
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.SubMixtureMargin
public import RieszChaos.ProofsB.Cut.DefectDecay

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The shell kernel of the symbol of the trial at a subcritical midpoint scale. -/
noncomputable def cut_sub_mix_midpoint_kernel (D : CutTrial) (z : ℝ) (N : ℕ) :=
  cut_mix_q D ((expScalesSubcritical z).r N) N

/-- The midpoint estimate `cut_sub_midpoint_shells` for the shell kernel of the symbol. -/
def cut_sub_mix_midpoint_shells (D : CutTrial) : Prop :=
  ∃ P : ℝ → (N : ℕ) → ConfigObservable N, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_sub_midpoint_interval,
      SmoothSymmetricCorrection D.T (D.S N) (P z N) ∧ ∀ s ∈ Icc 0 D.T,
        MicroIntegrable D.T (D.F N) (D.S N) (P z N) (cut_sub_mix_midpoint_kernel D z N) s ∧
        cut_sub_stage_error D N (P z N) (cut_sub_mix_midpoint_kernel D z N) s ≤ C*(N:ℝ)^(-δ)

/-- Data for the midpoint argument with the law separate from the
generating field. The main residual may use the generating field.
The additional term is estimated before the (h^{-1}) normalization. -/
structure cut_sub_mixture_midpoint_core (D : CutTrial)
    (P main defect : ℝ → (N : ℕ) → ConfigObservable N) : Prop where
  regular : ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_sub_midpoint_interval,
    SmoothSymmetricCorrection D.T (D.S N) (P z N) ∧ ∀ s ∈ Icc 0 D.T,
      MicroIntegrable D.T (D.F N) (D.S N) (P z N) (cut_sub_mix_midpoint_kernel D z N) s
  sup : ∃ (δ : ℝ), 0 < δ ∧ ∃ (C : ℝ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ cut_sub_midpoint_interval, ∀ s ∈ Icc 0 D.T, ∀ Z,
      |P z N s Z| ≤ C*(N:ℝ)^(-δ)
  split : ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_sub_midpoint_interval, ∀ s ∈ Icc 0 D.T,
    let μ := productLaw (D.F N) s N
    Integrable (main z N s) μ ∧ Integrable (defect z N s) μ ∧
      ∀ᵐ Z ∂μ, particleTransportDerivative D.T (D.S N) (P z N) s Z +
        pairKernelAverage (cut_sub_mix_midpoint_kernel D z N s) Z =
      main z N s Z + ((expScalesSubcritical z).h N)⁻¹ * defect z N s Z
  main_bound : ∃ (σ : ℝ), 0 < σ ∧ UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s => configL1Norm (D.F N) s (main z N s))
    (fun z N => (expScalesSubcritical z).h N ^ (-(1:ℝ)/2) *
      (expScalesSubcritical z).r N ^ (expScalesSubcritical z).d +
      (N:ℝ)^(-σ) * (expScalesSubcritical z).H N)
  defect_bound : UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s => configL1Norm (D.F N) s (defect z N s))
    (fun z N => midD (expScalesSubcritical z) N)

private theorem cut_sub_mixture_l1_add {N : ℕ} (D : CutTrial) (s : ℝ)
    {P Q R : Config N → ℝ} (c : ℝ) (hc : 0 ≤ c)
    (hP : Integrable P (productLaw (D.F N) s N)) (hQ : Integrable Q (productLaw (D.F N) s N))
    (hEq : ∀ᵐ Z ∂productLaw (D.F N) s N, R Z = P Z + c*Q Z) :
    configL1Norm (D.F N) s R ≤
      configL1Norm (D.F N) s P + c*configL1Norm (D.F N) s Q := by
  unfold configL1Norm
  rw [integral_congr_ae (hEq.mono fun z hz => congrArg abs hz)]
  have hQ' := hQ.const_mul c
  have hi := integral_mono (hP.add hQ').abs (hP.abs.add (hQ.abs.const_mul c)) (fun z => by
    simpa only [Pi.add_apply,abs_mul,abs_of_nonneg hc] using abs_add_le (P z) (c*Q z))
  refine hi.trans_eq ?_
  change (∫ z, |P z| + c*|Q z| ∂productLaw (D.F N) s N) = _
  rw [integral_add hP.abs (hQ.abs.const_mul c),integral_const_mul]

set_option maxHeartbeats 680000 in
/-- The subcritical mesh is uniform down to the microscopic scale.
All star losses are fixed after choosing the retained decay exponent. -/
theorem cut_sub_mixture_midpoint_of_core (D : CutTrial)
    {P main defect : ℝ → (N : ℕ) → ConfigObservable N}
    (H : cut_sub_mixture_midpoint_core D P main defect) :
    cut_sub_mix_midpoint_shells D := by
  obtain ⟨δ₀,hδ₀,C₀,hC₀,H₀⟩ := H.sup
  obtain ⟨σ,hσ,Hσ⟩ := H.main_bound
  let γ := min δ₀ (min ((1:ℝ)/10000) σ)
  have hγ : 0 < γ := lt_min hδ₀ (lt_min (by norm_num) hσ)
  obtain ⟨C₁,hC₁,H₁⟩ := Hσ (γ/2) (by positivity)
  obtain ⟨C₂,hC₂,H₂⟩ := H.defect_bound (γ/2) (by positivity)
  have hγ₁ : γ ≤ δ₀ := min_le_left _ _
  have hγ₂ : γ ≤ min ((1:ℝ)/10000) σ := min_le_right _ _
  have hγ₃ : γ ≤ (1:ℝ)/10000 := hγ₂.trans (min_le_left _ _)
  refine ⟨P,C₀+2*C₁+C₂,by positivity,γ/2,by positivity,?_⟩
  filter_upwards [H.regular,H.split,H₀,H₁,H₂,eventually_ge_atTop (1:ℕ)] with N HR HS H₀ H₁ H₂ hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  intro z hz
  refine ⟨(HR z hz).1,fun s hs => ⟨(HR z hz).2 s hs,?_⟩⟩
  let sc := expScalesSubcritical z
  have hh : 0 < sc.h N := by dsimp [sc,expScalesSubcritical,expScales,lengthScale]; positivity
  have hr₀ : 0 ≤ sc.r N := by dsimp [sc,expScalesSubcritical,expScales,lengthScale]; positivity
  have hH₀ : 0 ≤ sc.H N := by dsimp [sc,expScalesSubcritical,expScales,lengthScale]; positivity
  have hD : 0 ≤ midD sc N := by unfold midD; positivity
  let M := sc.h N ^ (-(1:ℝ)/2)*sc.r N^sc.d + (N:ℝ)^(-σ)*sc.H N
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL₀ : configSupNorm (P z N s) ≤ C₀*(N:ℝ)^(-(γ/2)) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨Z,rfl⟩
    exact (H₀ z hz s hs Z).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hC₀)
  have hM' : M ≤ 2*(N:ℝ)^(-γ) :=
    (cut_sub_midpoint_rates z σ hz hσ hN).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hγ₂)) (by norm_num))
  have hL₁ : configL1Norm (D.F N) s (main z N s) ≤ 2*C₁*(N:ℝ)^(-(γ/2)) := by
    have he := H₁ z hz s hs
    change ‖configL1Norm (D.F N) s (main z N s)‖ ≤ C₁*(N:ℝ)^(γ/2)*‖M‖ at he
    rw [Real.norm_of_nonneg hM,Real.norm_eq_abs] at he
    calc
      _ ≤ C₁*(N:ℝ)^(γ/2)*M := (le_abs_self _).trans he
      _ ≤ (C₁*(N:ℝ)^(γ/2))*(2*(N:ℝ)^(-γ)) :=
        mul_le_mul_of_nonneg_left hM' (by positivity)
      _ = _ := by
        rw [show (C₁*(N:ℝ)^(γ/2))*(2*(N:ℝ)^(-γ)) =
          (2*C₁)*((N:ℝ)^(γ/2)*(N:ℝ)^(-γ)) by ring,
          ← Real.rpow_add hp,show γ/2 + -γ = -(γ/2) by ring]
  have hL₂ : (sc.h N)⁻¹ * configL1Norm (D.F N) s (defect z N s) ≤
      C₂*(N:ℝ)^(-(γ/2)) := by
    have he := H₂ z hz s hs
    change ‖configL1Norm (D.F N) s (defect z N s)‖ ≤ C₂*(N:ℝ)^(γ/2)*‖midD sc N‖ at he
    rw [Real.norm_of_nonneg hD,Real.norm_eq_abs] at he
    have hd := cut_defect_subcritical_decay (η := γ/2) hN hz (by linarith)
    calc
      _ ≤ (sc.h N)⁻¹*(C₂*(N:ℝ)^(γ/2)*midD sc N) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (by positivity)
      _ = C₂*((N:ℝ)^(γ/2)*midD sc N / sc.h N) := by rw [div_eq_mul_inv]; ring
      _ ≤ C₂*(N:ℝ)^(-(1:ℝ)/100) := mul_le_mul_of_nonneg_left hd hC₂
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hC₂
  obtain ⟨hMain,hDef,hEq⟩ := HS z hz s hs
  exact (add_le_add hL₀ ((cut_sub_mixture_l1_add D s _ (by positivity : 0 ≤ (sc.h N)⁻¹)
    hMain hDef hEq).trans (add_le_add hL₁ hL₂))).trans_eq (by ring)

end RieszChaos.ProofsB
