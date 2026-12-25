module
public import RepulsiveChaos.Fast.Impact.NearBudget
public import RepulsiveChaos.Fast.Impact.CrossBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def fastWorkPair {n : ℕ} (p : StressParams) (a : StressPaths n) (t : ℝ) (i l : Fin n) : ℝ :=
  dimForce p (relR a t i l)*‖relV a t i l‖*min 1 ‖relV a t i l‖

theorem fastWorkPair_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hlam : 0 ≤ p.lam)
    (t : ℝ) (i l : Fin n) : 0 ≤ fastWorkPair p a t i l := by
  unfold fastWorkPair
  exact mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))

theorem fastWorkPair_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (t : ℝ) (i l : Fin n) :
    fastWorkPair p a t i l = fastWorkPair p a t l i := by
  unfold fastWorkPair relV
  rw [pressure_relR_symm a t i l,norm_sub_rev]

theorem fastWorkPair_diag {n : ℕ} (p : StressParams) (a : StressPaths n) (t : ℝ) (i : Fin n) :
    fastWorkPair p a t i i = 0 := by simp [fastWorkPair,relV]

theorem fast_force_source_charge {n : ℕ} (p : StressParams) (a : StressPaths n) (hlam : 0 ≤ p.lam)
    (H τ : ℝ) (hH : 1 ≤ H) (i j l : Fin n) (hf : 1 < ‖scaledW a H τ i l‖) :
    scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l) ≤
      fastWorkPair p a (τ/H) i l/H^3 := by
  have hHp : 0 < H := by linarith
  have hF : 0 ≤ scaledForce p a H τ i l := div_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (sq_nonneg _)
  have hV : ‖scaledW a H τ i l‖ = ‖relV a (τ/H) i l‖/H := by
    unfold scaledW scaledV relV
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hHp.le)]
    ring
  rw [hV,lt_div_iff₀ hHp,one_mul] at hf
  have hV1 : 1 ≤ ‖relV a (τ/H) i l‖ := hH.trans (le_of_lt hf)
  refine (mul_le_of_le_one_right hF (fast_cross_direction_le_one a H τ i j l)).trans ?_
  unfold fastWorkPair scaledForce scaledR
  rw [min_eq_left hV1,mul_one]
  apply (le_div_iff₀ (by positivity : 0 < H^3)).2
  have hF0 : 0 ≤ dimForce p (relR a (τ/H) i l) := dimForce_nonneg hlam (norm_nonneg _)
  calc
    _ = dimForce p (relR a (τ/H) i l)*H := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hf.le hF0

theorem fast_forceDir_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c τ C : ℝ) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hrow : ∀ i : Fin n, ENNReal.ofReal (ell p H)*∑ j,activeGoodDurationENN p a H s rho c τ i j ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))) :
    forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)*2*(∑ i,∑ l ∈ Finset.Ioi i,
        fastWorkPair p a (τ/H) i l)/H^3) := by
  classical
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  let B := ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))
  let K (i : Fin n) := ∑ l, ENNReal.ofReal (fastWorkPair p a (τ/H) i l/H^3)
  have hK (i j : Fin n) :
      (∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ 1 < ‖scaledW a H τ i l‖),
        ENNReal.ofReal (scaledForce p a H τ i l * crossNorm (fastDirection a H τ i j) (scaledN a H τ i l))) ≤ K i := by
    calc
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n => l ≠ i ∧ 1 < ‖scaledW a H τ i l‖),
          ENNReal.ofReal (fastWorkPair p a (τ/H) i l/H^3) := by
        apply Finset.sum_le_sum
        intro l hl
        exact ENNReal.ofReal_le_ofReal (fast_force_source_charge p a hlam H τ hH i j l (Finset.mem_filter.mp hl).2.2)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
  unfold forceDirPart
  calc
    _ ≤ ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        activeGoodDurationENN p a H s rho c τ i j * K i := by
      gcongr
      exact hK _ _
    _ ≤ ENNReal.ofReal (ell p H) * ∑ i, ∑ j,activeGoodDurationENN p a H s rho c τ i j * K i := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ = ∑ i,(ENNReal.ofReal (ell p H)*∑ j,activeGoodDurationENN p a H s rho c τ i j)*K i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul,mul_assoc]
    _ ≤ ∑ i,B*K i := Finset.sum_le_sum (fun i _ => mul_le_mul_left (hrow i) _)
    _ = B*(∑ i, K i) := (Finset.mul_sum _ _ _).symm
    _ = _ := by
      unfold K B
      have hf (i l : Fin n) : 0 ≤ fastWorkPair p a (τ/H) i l/H^3 := div_nonneg (fastWorkPair_nonneg p a hlam _ _ _) (by positivity)
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hf _ l)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun l _ => hf i l),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*Real.sqrt (ell p H*p.k))]
      congr 1
      simp_rw [div_eq_mul_inv,← Finset.sum_mul]
      rw [← finiteDim_pair_double (fastWorkPair p a (τ*H⁻¹)) (fun i j => fastWorkPair_symm p a (τ*H⁻¹) i j) (fastWorkPair_diag p a (τ*H⁻¹))]
      ring

/-- P6.6: fast sources are charged to the existing physical work budget. -/
theorem omega_fastsource_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
        (∫⁻ τ in Icc 0 (H * s),
          forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ) ≤
          ENNReal.ofReal (C * Real.sqrt (ell p H * p.k) * budgetW p a s / H ^ 2) := by
  obtain ⟨C,hC,hrow⟩ := good_duration_row_bound
  refine ⟨2*C,by positivity,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1
  have hHp := StressChord.speedScale_pos hH
  have hH1 := hH.choose_spec.2.1
  let ψ (t : ℝ) := ∑ i,∑ l ∈ Finset.Ioi i,fastWorkPair p a t i l
  let G (τ : ℝ) := C*Real.sqrt (ell p H*p.k)*2*ψ (τ/H)/H^3
  have hψ (t : ℝ) : 0 ≤ ψ t := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun l _ => fastWorkPair_nonneg p a ha.valid.2.2.2.2.2.2.2.1.le t i l)
  have hψI : IntegrableOn ψ (Icc 0 s) := (StressRest.budget_integrable p a ha).1.mono_set (Icc_subset_Icc_right hs.2)
  have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 hψI
  have hx : IntervalIntegrable (fun t => ψ (H⁻¹*t)) volume (0/H⁻¹) (s/H⁻¹) := h0.comp_mul_left
  rw [zero_div,div_inv_eq_mul,mul_comm s H] at hx
  have hx' : IntervalIntegrable (fun τ => ψ (τ/H)) volume 0 (H*s) := by simpa [div_eq_inv_mul] using hx
  have hGI : IntegrableOn G (Icc 0 (H*s)) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hHp.le hs.1)).1 hx').const_mul _).div_const _
  have hGn : ∀ᵐ τ ∂(volume.restrict (Icc 0 (H*s))), 0 ≤ G τ :=
    Filter.Eventually.of_forall fun τ => by dsimp [G]; have hh := hψ (τ/H); positivity
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ENNReal.ofReal (G τ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ ht
      exact fast_forceDir_pointwise p a ha H s rho c τ C hH1 hC.le (hrow p a ha H s rho c hH hs hrho hc hc1 τ ht)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGI hGn]
      congr 1
      unfold G
      rw [integral_div,integral_const_mul,integral_scale_div ψ hHp hs.1]
      change _ = 2*C*Real.sqrt (ell p H*p.k)*(∫ t in Icc 0 s,ψ t)/H^2
      field_simp <;> ring

end RepulsiveChaos
