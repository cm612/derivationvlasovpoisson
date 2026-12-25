module
public import RepulsiveChaos.Fast.Impact.ImpactBound
public import RepulsiveChaos.Fast.PassageDefs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def forceDir {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l => l ≠ i),
      scaledForce p a H τ i l * crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) +
  (∑ l ∈ Finset.univ.filter (fun l => l ≠ j),
      scaledForce p a H τ j l * crossNorm (fastDirection a H τ i j) (scaledN a H τ j l))

noncomputable def fastPerp (ω x : Pos) : Pos := x-(inner ℝ x ω) • ω

theorem fastPerp_smul (ω x : Pos) (r : ℝ) :
    fastPerp ω (r • x) = r • fastPerp ω x := by unfold fastPerp; rw [real_inner_smul_left]; module

theorem fastPerp_sub (ω x y : Pos) :
    fastPerp ω (x-y) = fastPerp ω x-fastPerp ω y := by unfold fastPerp; rw [inner_sub_left]; module

theorem fastPerp_add (ω x y : Pos) :
    fastPerp ω (x+y) = fastPerp ω x+fastPerp ω y := by unfold fastPerp; rw [inner_add_left]; module

theorem fastPerp_sum {ι : Type*} (ω : Pos) (s : Finset ι) (f : ι → Pos) :
    fastPerp ω (∑ l ∈ s,f l) = ∑ l ∈ s,fastPerp ω (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fastPerp]
  | insert l s hl ih => rw [Finset.sum_insert hl,Finset.sum_insert hl,fastPerp_add,ih]

theorem fastPerp_norm (ω x : Pos) (hω : ‖ω‖=1) : ‖fastPerp ω x‖ = crossNorm ω x := by
  rw [crossNorm_symm,crossNorm_residual _ _ hω]
  rfl

theorem fast_scaledAccel_split {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i : Fin n) :
    scaledAccel p a H τ i =
      (∑ l ∈ Finset.univ.filter (fun l => l ≠ i),scaledForce p a H τ i l • scaledN a H τ i l) +
      (H^2)⁻¹ • a.f (τ/H) i := by
  unfold scaledAccel dimAccel
  rw [smul_add,Finset.smul_sum]
  congr 1
  have he : Finset.univ.filter (fun l : Fin n => i ≠ l) = Finset.univ.filter (fun l => l ≠ i) := by ext l; simp [ne_comm]
  rw [he]
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_smul]
  simp [scaledForce,scaledN,scaledR,div_eq_mul_inv,mul_comm]

theorem fast_force_rotation_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hlam : 0 ≤ p.lam) (H τ : ℝ) (i j : Fin n)
    (hω : ‖fastDirection a H τ i j‖=1) :
    ‖fastPerp (fastDirection a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j)‖ ≤
      forceDir p a H τ i j + (‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2 := by
  let ω := fastDirection a H τ i j
  let E (i : Fin n) := (H^2)⁻¹*‖a.f (τ/H) i‖
  have hsingle (k : Fin n) : ‖fastPerp ω (scaledAccel p a H τ k)‖ ≤
      (∑ l ∈ Finset.univ.filter (fun l => l ≠ k),scaledForce p a H τ k l*crossNorm ω (scaledN a H τ k l)) + E k := by
    rw [fast_scaledAccel_split,fastPerp_add,fastPerp_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      rw [fastPerp_smul,norm_smul,fastPerp_norm ω _ hω,Real.norm_of_nonneg]
      unfold scaledForce
      exact div_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (sq_nonneg _)
    · rw [fastPerp_smul,norm_smul,Real.norm_of_nonneg (by positivity),fastPerp_norm ω _ hω,crossNorm_symm]
      exact mul_le_mul_of_nonneg_left (crossNorm_le_norm _ _ hω) (by positivity)
  rw [fastPerp_sub]
  calc
    _ ≤ ‖fastPerp ω (scaledAccel p a H τ i)‖+‖fastPerp ω (scaledAccel p a H τ j)‖ := norm_sub_le _ _
    _ ≤ _ := by
      have h := add_le_add (hsingle i) (hsingle j)
      dsimp [ω,E] at h
      unfold forceDir
      rw [div_eq_mul_inv,add_mul]
      linarith

theorem fast_normalized_deriv {W : ℝ → Pos} {t : ℝ} {w' : Pos}
    (hW : HasDerivAt W w' t) (h0 : 0 < ‖W t‖) :
    HasDerivAt (fun τ => ‖W τ‖⁻¹ • W τ)
      (‖W t‖⁻¹ • fastPerp (‖W t‖⁻¹ • W t) w') t := by
  have hs := hW.norm_sq.sqrt (pow_ne_zero 2 h0.ne')
  have hfun : (fun τ => ‖W τ‖) = fun u => Real.sqrt (‖W u‖^2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg _)).symm
  have hval : 2*inner ℝ (W t) w'/(2*Real.sqrt (‖W t‖^2)) =
      ‖W t‖⁻¹ * inner ℝ (W t) w' := by rw [Real.sqrt_sq (norm_nonneg _)]; field_simp
  rw [← hfun,hval] at hs
  have hI := hs.inv h0.ne'
  have hn := hI.smul hW
  convert hn using 1
  unfold fastPerp
  rw [real_inner_smul_right,real_inner_comm w' (W t)]
  module

/-- P6.1: quantitative derivative bound on each good excursion. -/
theorem omega_deriv_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho : ℝ) (C : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 1 ≤ C →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        (∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) →
        ∀ᵐ τ ∂(volume.restrict (Icc e.1 e.2)),
          ‖deriv (fun u => fastDirection a H u i j) τ‖ ≤
            C₁ * C * (e.2 - e.1) *
              (forceDir p a H τ i j + (‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2) := by
  refine ⟨1,by norm_num,?_⟩
  intro n p a ha H s rho C hH hs hrho hC i j e hij he hv
  have hHp := StressChord.speedScale_pos hH
  have hd : 0 < e.2-e.1 := sub_pos.mpr he.1.2.1
  have hCD : 0 < C*(e.2-e.1) := mul_pos (by linarith) hd
  let G (t : ℝ) := scaledAccel p a H t i-scaledAccel p a H t j
  have hG : IntervalIntegrable G volume e.1 e.2 := by
    refine ((fast_scaledAccel_intervalIntegrable p a ha hHp hs i).sub
      (fast_scaledAccel_intervalIntegrable p a ha hHp hs j)).mono_set ?_
    rw [uIcc_of_le he.1.2.1.le,uIcc_of_le (mul_nonneg hHp.le hs.1)]
    exact retained_time_mem he
  have hrepr (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
      scaledW a H t i j = scaledW a H e.1 i j+∫ u in e.1..t,G u := by
    have h := scaledW_integral_repr p a ha H s hHp hs i j he.1.1 ht.1 (ht.2.trans he.1.2.2.1)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1] at h
    change scaledW a H t i j-scaledW a H e.1 i j=∫ u in e.1..t,G u at h
    rw [← h]
    abel
  have hae := StressChord.hasDerivAt_ae_of_integral_repr hG hrepr
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=e.1) (b:=e.2)),ae_restrict_of_ae hae] with t ht hdW
  have h0 : 0 < ‖scaledW a H t i j‖ := (one_div_pos.mpr hCD).trans_le (hv t (Ioo_subset_Icc_self ht))
  have hn : ‖fastDirection a H t i j‖ = 1 := by
    unfold fastDirection
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h0.le),inv_mul_cancel₀ h0.ne']
  have hder := fast_normalized_deriv (hdW ht) h0
  change HasDerivAt (fun u => fastDirection a H u i j)
    (‖scaledW a H t i j‖⁻¹ • fastPerp (fastDirection a H t i j) (G t)) t at hder
  rw [hder.deriv,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h0.le),one_mul]
  have hInv : ‖scaledW a H t i j‖⁻¹ ≤ C*(e.2-e.1) :=
    (inv_le_comm₀ h0 hCD).2 (by simpa [one_div] using hv t (Ioo_subset_Icc_self ht))
  exact (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (fast_force_rotation_pointwise p a ha.valid.2.2.2.2.2.2.2.1.le H t i j hn) hCD.le)

/-- P6.2: combine the exact constants of P3 and P4. -/
theorem impact_excursion_bound :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → p.sigma ≤ 1 / 2 → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1 / 2 : ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j →
        retainedExcursion a H s rho i j e → fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        impactParameter a H i j e + excursionDirection a H i j e ≤
          12 * C * ∫ τ in Icc e.1 e.2,
            (crossNorm (relX a (τ / H) i j) (scaledW a H τ i j) +
              ‖deriv (fun u => fastDirection a H u i j) τ‖) := by
  obtain ⟨c,C,hc,hc1,hC,h⟩ := fast_speed_geometry_checked
  refine ⟨c,C,hc,hc1,hC,?_⟩
  intro n p a ha hσ H s rho hH hs hrho i j e hij he hf hg
  have hv := (h p a ha hσ H s rho hH hs hrho i j e hij he hf hg).1
  obtain ⟨t,ht,hrt,hI⟩ := impact_geometry_checked a H (StressChord.speedScale_pos hH) s rho C hC hrho
    p ha hs i j e hij he (fun τ hτ => (hv τ hτ).1)
  exact hI

end RepulsiveChaos
