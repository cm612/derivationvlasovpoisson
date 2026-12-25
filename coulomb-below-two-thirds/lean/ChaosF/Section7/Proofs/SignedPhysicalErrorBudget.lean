module
public import ChaosF.Section7.Proofs.SignedPhysicalImpulseError

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Physical error budget using a normalized second moment, an actual
box tail, and the two independently centered far and true-law terms. -/
theorem signed_physical_error_budget {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (Q : Set Phase) (hQ : MeasurableSet Q)
    (s Γ : ℝ) (hs : 0 < s) (hΓ : 1 ≤ Γ)
    (Z : Fin N → Phase) (i : Fin N) (X F : Phase → Phase) (F₀ : Phase)
    (hXm : Measurable X) (hX : Integrable X μ) (hX₂ : Integrable (fun z => ‖X z‖^2) μ)
    (hF : Integrable F μ) (m : ℕ) (Cv Cb Cf Cc : ℝ) (hCv : 0 ≤ Cv)
    (hvar : (N:ℝ)*(∫ z, ‖X z‖^2 ∂μ) ≤ Cv*s^2)
    (hbox : (N:ℝ)*Γ*μ.real Qᶜ ≤ Cb)
    (hfar : ‖∑ j∈Finset.univ.erase i, (F (Z j)-∫ z, F z ∂μ)‖ ≤ Cf*s)
    (hbias : ‖((Finset.univ.erase i).card:ℝ) • (∫ z, (X z+F z) ∂μ)-F₀‖ ≤ Cc*s) :
    let p := Γ*s
    let n := ((Finset.univ.erase i).card:ℝ)
    let M := ∫ z, X z ∂μ
    let M' := ∫ z, rproj p (Q.indicator X z) ∂μ
    let β := (∑ j∈Finset.univ.erase i, F (Z j))-F₀+n • M
    (N:ℝ)*‖M'-M‖+(m:ℝ)*‖M‖+‖β‖ ≤ (Cv+Cb+(m:ℝ)*((Cv+1)/2)+Cf+Cc)*s := by
  dsimp only
  let M₂ := ∫ z, ‖X z‖^2 ∂μ
  let p := Γ*s
  have hγ : 0 < Γ := by linarith
  have hp : 0 < p := mul_pos hγ hs
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hM₂ : 0 ≤ M₂ := integral_nonneg (fun _ => sq_nonneg _)
  have hM : M₂ ≤ Cv*s^2 := (le_mul_of_one_le_left hM₂ hn).trans hvar
  have hMu : ‖∫ z, X z ∂μ‖ ≤ ((Cv+1)/2)*s := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun z => (‖X z‖^2/s+s)/2) μ :=
      ((hX₂.div_const s).add (integrable_const s)).div_const _
    have hh := integral_mono hX.norm hi (fun z => by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      rw [show ‖X z‖^2/s+s=(‖X z‖^2+s^2)/s by field_simp]
      exact (le_div_iff₀ hs).mpr (by nlinarith [sq_nonneg (‖X z‖-s)]))
    rw [integral_div,integral_add (hX₂.div_const s) (integrable_const s),integral_div] at hh
    simp only [integral_const,probReal_univ,one_smul] at hh
    refine hh.trans ?_
    change (M₂/s+s)/2 ≤ _
    have hc : M₂/s ≤ Cv*s := by
      apply (div_le_iff₀ hs).mpr
      simpa only [mul_assoc,←pow_two] using hM
    exact (div_le_div_of_nonneg_right (add_le_add hc le_rfl) (by norm_num)).trans_eq (by ring)
  have hV : (N:ℝ)*(M₂/p) ≤ Cv*s := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ Cv*s^2 := hvar
      _ ≤ (Cv*s)*p := by unfold p; nlinarith [mul_nonneg (mul_nonneg hCv (sq_nonneg s)) (sub_nonneg.mpr hΓ)]
  have hB : (N:ℝ)*(p*μ.real Qᶜ) ≤ Cb*s := by
    calc
      _ = ((N:ℝ)*Γ*μ.real Qᶜ)*s := by unfold p; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbox hs.le
  have herr := signed_physical_impulse_error μ Q hQ p hp Z i X F F₀ hXm hX hX₂ hF m
  refine herr.trans ?_
  rw [mul_add]
  refine (add_le_add (add_le_add (add_le_add (add_le_add hV hB)
    (mul_le_mul_of_nonneg_left hMu (Nat.cast_nonneg m))) hfar) hbias).trans_eq ?_
  ring

end ChaosF.S7
