module

public import RepulsiveChaos.Stress.Rest.Growing.RadialAC
public import RepulsiveChaos.Stress.Chord.Primitive
public import RepulsiveChaos.Stress.Chord.Calculus
public import RepulsiveChaos.Stress.Chord.Weights

/-! # Growing work: radial integration by parts on one pair (blueprint `G7`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open StressChord

/-- The pair distance `relR` is absolutely continuous on `[0,T]`. -/
theorem relR_ac {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (i j : Fin n)
    (hij : i ≠ j) : AbsolutelyContinuousOnInterval (fun τ => relR a τ i j) 0 p.T := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  obtain ⟨-, -, hxi, -⟩ := path_one a ha i
  obtain ⟨-, -, hxj, -⟩ := path_one a ha j
  have hX : AbsolutelyContinuousOnInterval (fun τ => a.x τ i - a.x τ j) 0 p.T := hxi.sub hxj
  have hne : ∀ τ ∈ Icc 0 p.T, a.x τ i - a.x τ j ≠ 0 := by
    intro τ hτ h0
    have h := ha.distinct τ hτ i j hij
    simp only [relR, relX, h0, norm_zero] at h
    exact lt_irrefl _ h
  have hnorm : ContDiffOn ℝ 1 (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} :=
    fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact ac_comp_contDiffOn (isOpen_ne) hnorm hT hX (fun τ hτ => hne τ hτ)

/-- Derivative of `relR` at a point of `(0,T)`: `⟨relN, relV⟩`. -/
theorem relR_hasDerivAt {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (i j : Fin n)
    (hij : i ≠ j) {τ : ℝ} (hτ : τ ∈ Ioo 0 p.T) :
    HasDerivAt (fun σ => relR a σ i j) (inner ℝ (relN a τ i j) (relV a τ i j)) τ := by
  have hτc := Ioo_subset_Icc_self hτ
  have hne : a.x τ i - a.x τ j ≠ 0 := by
    intro h0
    have h := ha.distinct τ hτc i j hij
    simp only [relR, relX, h0, norm_zero] at h
    exact lt_irrefl _ h
  have hxi := (path_one a ha i).2.2.2 τ hτ
  have hxj := (path_one a ha j).2.2.2 τ hτ
  have hd := norm_hasDerivAt (hxi.sub hxj) hne
  show HasDerivAt (fun σ => ‖a.x σ i - a.x σ j‖) _ τ
  convert hd using 1
  simp only [relN, relR, relX, relV, real_inner_smul_left, div_eq_inv_mul, Pi.sub_apply]

/-- (G7) Radial integration by parts on the membership interval `[t₀,T]` of one pair. -/
theorem radial_ibp {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p.T) :
    ∫ t in Icc t₀ p.T, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
      correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j - correctionC p 1 (relR a p.T i j) * scalarK g a p.T i j +
        (∫ t in Icc t₀ p.T, correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) +
        (corrC0 p) * p.lam * ∫ t in Icc t₀ p.T, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have ht0 : 0 ≤ t₀ := ht₀.1
  have ht_le : t₀ ≤ p.T := ht₀.2
  have hpos : ∀ t ∈ Icc 0 p.T, 0 < relR a t i j := fun t ht => ha.distinct t ht i j hij
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) :=
    (correction_primitive_facts p 1 ha.valid one_pos).1
  have hdc : ∀ r : ℝ, 0 < r → deriv (correctionC p 1) r =
      -dimForce p r / 1 ^ 2 + (corrC0 p) * ell p 1 * deriv stressTheta r :=
    fun r hr => ((correction_primitive_facts p 1 ha.valid one_pos).2 r hr).2
  have hr_ac := relR_ac a ha i j hij
  have hf_ac : AbsolutelyContinuousOnInterval (fun τ => correctionC p 1 (relR a τ i j)) 0 p.T :=
    ac_comp_contDiffOn isOpen_Ioi hcC hT hr_ac (fun t ht => hpos t ht)
  obtain ⟨hK_ac, hK_d⟩ := scalarK_ac_deriv a ha g hg i j hij
  have hf_d : ∀ τ ∈ Ioo 0 p.T, HasDerivAt (fun σ => correctionC p 1 (relR a σ i j))
      (deriv (correctionC p 1) (relR a τ i j) * inner ℝ (relN a τ i j) (relV a τ i j)) τ := by
    intro τ hτ
    have hdiff : HasDerivAt (correctionC p 1) (deriv (correctionC p 1) (relR a τ i j)) (relR a τ i j) :=
      ((hcC.differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (hpos τ (Ioo_subset_Icc_self hτ)))).hasDerivAt
    exact HasDerivAt.comp τ (h₂ := correctionC p 1) (h := fun σ => relR a σ i j) hdiff (relR_hasDerivAt a ha i j hij hτ)
  have hsub : uIcc t₀ p.T ⊆ uIcc 0 p.T := by
    rw [uIcc_of_le ht_le, uIcc_of_le hT]
    exact Icc_subset_Icc ht0 le_rfl
  have hf_sub := hf_ac.mono hsub
  have hK_sub := hK_ac.mono hsub
  have hfd_sub : ∀ᵐ t, t ∈ Ioo t₀ p.T → HasDerivAt (fun σ => correctionC p 1 (relR a σ i j))
      (deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j)) t :=
    ae_of_all _ (fun t ht => hf_d t ⟨lt_of_le_of_lt ht0 ht.1, ht.2⟩)
  have hgd_sub : ∀ᵐ t, t ∈ Ioo t₀ p.T → HasDerivAt (fun σ => scalarK g a σ i j) (scalarKDeriv p g a t i j) t := by
    filter_upwards [hK_d] with t ht hmem
    exact ht ⟨lt_of_le_of_lt ht0 hmem.1, hmem.2⟩
  obtain ⟨hi_fp, -, hibp⟩ := StressChord.ac_ibp ht_le hf_sub hK_sub hfd_sub hgd_sub
  have e : ∀ h : ℝ → ℝ, ∫ t in t₀..p.T, h t = ∫ t in Icc t₀ p.T, h t := fun h => by
    rw [intervalIntegral.integral_of_le ht_le, integral_Icc_eq_integral_Ioc]
  rw [e, e] at hibp
  have hsubI : Icc t₀ p.T ⊆ Icc 0 p.T := Icc_subset_Icc ht0 le_rfl
  have hcr : ContinuousOn (fun t => relR a t i j) (Icc t₀ p.T) :=
    (hr_ac.continuousOn).mono (by rw [uIcc_of_le hT]; exact hsubI)
  have hcK : ContinuousOn (fun t => scalarK g a t i j) (Icc t₀ p.T) :=
    (hK_ac.continuousOn).mono (by rw [uIcc_of_le hT]; exact hsubI)
  have hXi : ContinuousOn (fun t => a.x t i) (Icc t₀ p.T) := (ha.continuous_x i).mono hsubI
  have hXj : ContinuousOn (fun t => a.x t j) (Icc t₀ p.T) := (ha.continuous_x j).mono hsubI
  have hVi : ContinuousOn (fun t => a.v t i) (Icc t₀ p.T) := (ha.continuous_v i).mono hsubI
  have hVj : ContinuousOn (fun t => a.v t j) (Icc t₀ p.T) := (ha.continuous_v j).mono hsubI
  have hcN : ContinuousOn (fun t => relN a t i j) (Icc t₀ p.T) :=
    (hcr.inv₀ (fun t ht => (hpos t (hsubI ht)).ne')).smul (hXi.sub hXj)
  have hcV : ContinuousOn (fun t => relV a t i j) (Icc t₀ p.T) := hVi.sub hVj
  have hcrp : ContinuousOn (fun t => inner ℝ (relN a t i j) (relV a t i j)) (Icc t₀ p.T) :=
    hcN.inner hcV
  have hθC : ContDiff ℝ (⊤ : ℕ∞) stressTheta :=
    StressChord.smoothSwitch_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθd : Continuous (deriv stressTheta) := hθC.continuous_deriv (by simp)
  have hcθ : ContinuousOn (fun t => deriv stressTheta (relR a t i j)) (Icc t₀ p.T) :=
    hθd.comp_continuousOn hcr
  have hcont : ContinuousOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ p.T) :=
    (hcθ.mul hcrp).mul hcK
  have hθint : IntegrableOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ p.T) :=
    hcont.integrableOn_compact isCompact_Icc
  have hi_fp' : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j)) (Icc t₀ p.T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_le).1 hi_fp
  have hfK : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ p.T) :=
    hi_fp'.mul_continuousOn hcK isCompact_Icc
  have hpt : ∀ t ∈ Icc t₀ p.T,
      dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
        -(deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) +
          (corrC0 p) * p.lam * (deriv stressTheta (relR a t i j) *
            inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) := by
    intro t ht
    rw [hdc _ (hpos t (hsubI ht)), show ell p 1 = p.lam by simp [ell]]
    ring
  have hLHS : ∫ t in Icc t₀ p.T, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK g a t i j =
      -(∫ t in Icc t₀ p.T, deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK g a t i j) + (corrC0 p) * p.lam * ∫ t in Icc t₀ p.T, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
    have hneg : IntegrableOn (fun t => -(deriv (correctionC p 1) (relR a t i j) *
        inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j)) (Icc t₀ p.T) := hfK.neg
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_add hneg (hθint.const_mul _),
      integral_neg, integral_const_mul]
  rw [hLHS]
  linarith [hibp]

end RepulsiveChaos
