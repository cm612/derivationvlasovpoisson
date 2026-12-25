module
public import RepulsiveChaos.Fast.Impact.Endpoints

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Assembly of P4, same type as the frozen theorem. -/
theorem impact_geometry_checked {n : ℕ} (a : StressPaths n) (H : ℝ) (hH : 0 < H)
    (s rho C : ℝ) (hC : 1 ≤ C) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (p : StressParams) (ha : StressData p a) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j)
    (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖) :
    ∃ τ₀ ∈ Icc e.1 e.2, scaledR a H τ₀ i j ≤ impactParameter a H i j e ∧
    impactParameter a H i j e+excursionDirection a H i j e ≤
      12*C*(∫ τ in Icc e.1 e.2,
        crossNorm (relX a (τ/H) i j) (scaledW a H τ i j) +
          ‖deriv (fun u => fastDirection a H u i j) τ‖) := by
  obtain ⟨⟨t,ht,hrt⟩,hBd⟩ := min_radius_le_impact p a ha H s rho C hH hs hrho hC i j hij e he hv
  refine ⟨t,ht,hrt,?_⟩
  let g (τ : ℝ) := crossNorm (relX a (τ/H) i j) (fastDirection a H τ i j)
  let W (τ : ℝ) := crossNorm (relX a (τ/H) i j) (scaledW a H τ i j)
  let v (τ : ℝ) := ‖deriv (fun u => fastDirection a H u i j) τ‖
  let d := e.2-e.1
  let B := impactParameter a H i j e
  have hd : 0 < d := sub_pos.mpr he.1.2.1
  obtain ⟨hg,hder⟩ := impact_function_ac p a ha H s rho C hH hs hrho hC i j hij e he hv
  obtain ⟨_,hω,hvint,_⟩ := fastDirection_regular p a ha H s rho C hH hs hrho hC i j hij e he hv
  have hWi := crossNorm_relX_integrable p a ha H s hH hs i j he.1.1 he.1.2.2.1
  have hgi : IntegrableOn g (Icc e.1 e.2) := (hg.continuousOn.mono (by rw [uIcc_of_le he.1.2.1.le])).integrableOn_Icc
  have hVi : IntegrableOn v (Icc e.1 e.2) := hvint
  have hgn (τ : ℝ) (ht : τ ∈ Icc e.1 e.2) : g τ ≤ C*d*W τ := by
    have hc : 0 < C := by linarith
    have hh : 0 < C*d := mul_pos hc hd
    have hp : 0 < ‖scaledW a H τ i j‖ := (one_div_pos.mpr hh).trans_le (hv τ ht)
    have hi : ‖scaledW a H τ i j‖⁻¹ ≤ C*d := (inv_le_comm₀ hp hh).2 (by simpa only [one_div,d] using hv τ ht)
    unfold g fastDirection W
    rw [crossNorm_smul_right,abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_mul_of_nonneg_right hi (crossNorm_nonneg _ _)
  have hig : (∫ τ in Icc e.1 e.2,g τ) ≤ C*d*(∫ τ in Icc e.1 e.2,W τ) := by
    have h := setIntegral_mono_on hgi (hWi.const_mul (C*d)) measurableSet_Icc hgn
    change (∫ τ in Icc e.1 e.2,g τ) ≤ ∫ τ in Icc e.1 e.2,C*d*W τ at h
    rwa [integral_const_mul] at h
  have hB : B ≤ d⁻¹*(∫ τ in Icc e.1 e.2,g τ)+(∫ τ in Icc e.1 e.2,v τ) := by
    change sSup (Set.image g (Icc e.1 e.2)) ≤ _
    refine csSup_le ⟨g e.1,⟨e.1,⟨le_rfl,he.1.2.1.le⟩,rfl⟩⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    exact sup_le_avg_add_variation he.1.2.1 hg hvint hder u hu
  have hB' : B ≤ C*(∫ τ in Icc e.1 e.2,W τ)+(∫ τ in Icc e.1 e.2,v τ) := by
    refine hB.trans ?_
    have h := mul_le_mul_of_nonneg_left hig (inv_nonneg.mpr hd.le)
    have heq : d⁻¹*(C*d*(∫ τ in Icc e.1 e.2,W τ)) = C*(∫ τ in Icc e.1 e.2,W τ) := by field_simp
    rw [heq] at h
    linarith
  have hexc := excursionDirection_le p a ha H s rho C hH hs hrho hC i j hij e he hv
  change excursionDirection a H i j e ≤ 4*B+(∫ τ in Icc e.1 e.2,v τ) at hexc
  have hWn : 0 ≤ ∫ τ in Icc e.1 e.2,W τ := setIntegral_nonneg measurableSet_Icc (fun _ _ => crossNorm_nonneg _ _)
  have hvn : 0 ≤ ∫ τ in Icc e.1 e.2,v τ := setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
  change B+excursionDirection a H i j e ≤ 12*C*(∫ τ in Icc e.1 e.2,W τ+v τ)
  rw [integral_add hWi hVi]
  nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) hvn]

end RepulsiveChaos
