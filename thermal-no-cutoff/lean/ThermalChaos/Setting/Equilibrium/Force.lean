module

public import ThermalChaos.Setting.Equilibrium.Potential

/-! Part E, block EB, step EB1: continuity of the force `F(w) = ∫ ∇G(w − y) dμ(y)`.
Route: cut-off kernel `k_ε = θ_ε ∇G` (continuous, bounded), `w ↦ ∫ k_ε(w − y) dμ` continuous by
dominated convergence, and `‖F − ∫k_ε‖ ≤ M (2ε)^{1/2}` uniformly in `w` (row bound with exponent `5/2`),
so `F` is a uniform limit of continuous functions. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology

/-- `d(z) = distance g z 0` is continuous on `Pos`. -/
theorem ef_dist_cont (g : Geometry) : Continuous (fun z : Pos => distance g z 0) := by
  cases g with
  | trap ω => exact continuous_norm.comp (continuous_id.sub continuous_const)
  | torus =>
    have hc : Continuous (fun t : ℝ => ((t : AddCircle (1 : ℝ)))) := continuous_quotient_mk'
    have h1 : ∀ t : ℝ, ‖(t : AddCircle (1 : ℝ))‖ = |t - round t| := fun t => by
      simpa using AddCircle.norm_eq (p := (1 : ℝ)) (x := t)
    have hs : Continuous (fun t : ℝ => |t - round t|) :=
      (continuous_norm.comp hc).congr (fun t => h1 t)
    have hform : ∀ z : Pos, distance .torus z 0 = √(∑ i : Fin 3, |z i - round (z i)| ^ 2) := by
      intro z
      show ‖nearRepresentative (z - 0)‖ = _
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (nearRepresentative (z - 0)) i = z i - round (z i) := by
        simp [nearRepresentative, round_eq]
      rw [hi, Real.norm_eq_abs]
    simp_rw [hform]
    refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
    exact (hs.comp (by fun_prop : Continuous fun z : Pos => z i)).pow 2

/-- `d(z) = 0` exactly on the singular set. -/
theorem ef_dist_zero_iff (g : Geometry) (z : Pos) : distance g z 0 = 0 ↔ z ∈ singularSet g := by
  have := (GreenProofs.gf_props g z 0).2.2
  simpa using this

/-- Cut-off `θ_ε(z) = min 1 (max 0 (d(z)/ε − 1))`. -/
noncomputable def ef_cut (g : Geometry) (ε : ℝ) (z : Pos) : ℝ :=
  min 1 (max 0 (distance g z 0 / ε - 1))

/-- Cut-off kernel `k_ε(z) = θ_ε(z) • ∇G(z)`. -/
noncomputable def ef_kernel (g : Geometry) (ε : ℝ) (z : Pos) : Pos :=
  ef_cut g ε z • gradient (green g) z

theorem ef_cut_cont (g : Geometry) (ε : ℝ) (hε : 0 < ε) : Continuous (ef_cut g ε) := by
  unfold ef_cut
  exact continuous_const.min (continuous_const.max (((ef_dist_cont g).div_const ε).sub continuous_const))

theorem ef_cut_nonneg (g : Geometry) (ε : ℝ) (z : Pos) : 0 ≤ ef_cut g ε z :=
  le_min zero_le_one (le_max_left _ _)

theorem ef_cut_le_one (g : Geometry) (ε : ℝ) (z : Pos) : ef_cut g ε z ≤ 1 :=
  min_le_left _ _

theorem ef_cut_eq_zero (g : Geometry) (ε : ℝ) (hε : 0 < ε) (z : Pos) (h : distance g z 0 ≤ ε) :
    ef_cut g ε z = 0 := by
  have h1 : distance g z 0 / ε - 1 ≤ 0 := by
    have := (div_le_one hε).2 h
    linarith
  unfold ef_cut
  rw [max_eq_left h1, min_eq_right zero_le_one]

theorem ef_cut_eq_one (g : Geometry) (ε : ℝ) (hε : 0 < ε) (z : Pos) (h : 2 * ε ≤ distance g z 0) :
    ef_cut g ε z = 1 := by
  have h2 : 2 ≤ distance g z 0 / ε := (le_div_iff₀ hε).2 (by linarith)
  unfold ef_cut
  refine min_eq_left (le_max_of_le_right ?_)
  linarith

/-- EB1 kernel 1b: the cut-off kernel is continuous on all of `Pos`. -/
theorem ef_kernel_cont (g : Geometry) (ε : ℝ) (hε : 0 < ε) : Continuous (ef_kernel g ε) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q ∈ singularSet g
  · have hd0 : distance g q 0 = 0 := (ef_dist_zero_iff g q).2 hq
    have hev : ∀ᶠ z in 𝓝 q, distance g z 0 < ε :=
      ((ef_dist_cont g).continuousAt).eventually_lt continuousAt_const (by rw [hd0]; exact hε)
    refine (continuousAt_const (y := (0 : Pos))).congr ?_
    filter_upwards [hev] with z hz
    unfold ef_kernel
    rw [ef_cut_eq_zero g ε hε z hz.le, zero_smul]
  · have hcd := eb_green_cdAt g hq
    have hf : ContinuousAt (fderiv ℝ (green g)) q :=
      (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hgrad : ContinuousAt (gradient (green g)) q :=
      (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp hf
    exact (ef_cut_cont g ε hε).continuousAt.smul hgrad

/-- Uniform bound of the cut-off kernel: `‖k_ε(z)‖ ≤ K (1 + ε^(-2))` for all `z`. -/
theorem ef_kernel_bound (g : Geometry) (K : ℝ) (hK : 0 < K)
    (hb : ∀ w : Pos, w ∉ singularSet g → ‖gradient (green g) w‖ ≤ K * (1 + distance g w 0 ^ (-2 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) (z : Pos) : ‖ef_kernel g ε z‖ ≤ K * (1 + ε ^ (-2 : ℝ)) := by
  unfold ef_kernel
  have hpos : 0 ≤ K * (1 + ε ^ (-2 : ℝ)) := by positivity
  by_cases h : distance g z 0 < ε
  · rw [ef_cut_eq_zero g ε hε z h.le, zero_smul, norm_zero]
    exact hpos
  · push_neg at h
    have hz : z ∉ singularSet g := fun hs => by
      have := (ef_dist_zero_iff g z).2 hs
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ef_cut_nonneg g ε z)]
    have hθ : ef_cut g ε z ≤ 1 := ef_cut_le_one g ε z
    have hnorm := hb z hz
    have hpow : distance g z 0 ^ (-2 : ℝ) ≤ ε ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hε h (by norm_num)
    calc ef_cut g ε z * ‖gradient (green g) z‖
        ≤ 1 * ‖gradient (green g) z‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
      _ ≤ K * (1 + distance g z 0 ^ (-2 : ℝ)) := by linarith
      _ ≤ K * (1 + ε ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          linarith

/-- Continuity of `w ↦ ∫ k_ε(w − y) dμ(y)` (dominated convergence, constant bound). -/
theorem ef_approx_cont (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun w : Pos => ∫ y, ef_kernel g ε (w - y.val) ∂mu g ρ) := by
  have := eb_mu_finite g C ρ hρ
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  refine continuous_of_dominated (bound := fun _ => K * (1 + ε ^ (-2 : ℝ))) (fun w => ?_)
    (fun w => Filter.Eventually.of_forall fun y => ef_kernel_bound g K hK (fun w hw => (hb w hw).2) ε hε _)
    (integrable_const _) (Filter.Eventually.of_forall fun y => ?_)
  · exact ((ef_kernel_cont g ε hε).measurable.comp (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable
  · exact (ef_kernel_cont g ε hε).comp (continuous_id.sub continuous_const)

theorem ef_kernel_integrable (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (ε : ℝ) (hε : 0 < ε) (w : Pos) :
    Integrable (fun y : Position g => ef_kernel g ε (w - y.val)) (mu g ρ) := by
  have := eb_mu_finite g C ρ hρ
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  refine Integrable.mono' (integrable_const (K * (1 + ε ^ (-2 : ℝ)))) ?_ ?_
  · exact ((ef_kernel_cont g ε hε).measurable.comp (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => ef_kernel_bound g K hK (fun z hz => (hb z hz).2) ε hε _

/-- Pointwise estimate off the singular set: `‖∇G(z) − k_ε(z)‖ ≤ 2K (2ε)^{1/2} d(z)^{-5/2}` for `ε ≤ 1/2`. -/
theorem ef_pointwise (g : Geometry) (K : ℝ) (hK : 0 < K)
    (hb : ∀ w : Pos, w ∉ singularSet g → ‖gradient (green g) w‖ ≤ K * (1 + distance g w 0 ^ (-2 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (z : Pos) (hz : z ∉ singularSet g) :
    ‖gradient (green g) z - ef_kernel g ε z‖ ≤
      2 * K * (2 * ε) ^ (1 / 2 : ℝ) * distance g z 0 ^ (-(5 / 2 : ℝ)) := by
  have hd : 0 < distance g z 0 :=
    lt_of_le_of_ne (eb_dist_nonneg g z) (fun h => hz ((ef_dist_zero_iff g z).1 h.symm))
  have hsplit : gradient (green g) z - ef_kernel g ε z = (1 - ef_cut g ε z) • gradient (green g) z := by
    unfold ef_kernel
    rw [sub_smul, one_smul]
  have hR : 0 ≤ 2 * K * (2 * ε) ^ (1 / 2 : ℝ) * distance g z 0 ^ (-(5 / 2 : ℝ)) := by positivity
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ef_cut_le_one g ε z])]
  by_cases h2 : 2 * ε ≤ distance g z 0
  · rw [ef_cut_eq_one g ε hε z h2, sub_self, zero_mul]
    exact hR
  · push_neg at h2
    have h1' : 1 - ef_cut g ε z ≤ 1 := by linarith [ef_cut_nonneg g ε z]
    have hgr := hb z hz
    have hd1 : distance g z 0 ≤ 1 := by linarith
    have hone : 1 ≤ distance g z 0 ^ (-2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
    have hsplitpow : distance g z 0 ^ (-2 : ℝ) =
        distance g z 0 ^ (-(5 / 2 : ℝ)) * distance g z 0 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd]
      norm_num
    have hsq : distance g z 0 ^ (1 / 2 : ℝ) ≤ (2 * ε) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hd.le h2.le (by norm_num)
    have hpow5 : 0 ≤ distance g z 0 ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hd.le _
    have hmid : 1 + distance g z 0 ^ (-2 : ℝ) ≤
        2 * (distance g z 0 ^ (-(5 / 2 : ℝ)) * (2 * ε) ^ (1 / 2 : ℝ)) := by
      have e1 : 1 + distance g z 0 ^ (-2 : ℝ) ≤ 2 * distance g z 0 ^ (-2 : ℝ) := by linarith
      have e2 : distance g z 0 ^ (-2 : ℝ) ≤ distance g z 0 ^ (-(5 / 2 : ℝ)) * (2 * ε) ^ (1 / 2 : ℝ) := by
        rw [hsplitpow]
        exact mul_le_mul_of_nonneg_left hsq hpow5
      linarith
    have hbound : K * (1 + distance g z 0 ^ (-2 : ℝ)) ≤
        2 * K * (2 * ε) ^ (1 / 2 : ℝ) * distance g z 0 ^ (-(5 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hmid hK.le
      linarith
    calc (1 - ef_cut g ε z) * ‖gradient (green g) z‖
        ≤ 1 * ‖gradient (green g) z‖ := mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
      _ = ‖gradient (green g) z‖ := one_mul _
      _ ≤ K * (1 + distance g z 0 ^ (-2 : ℝ)) := hgr
      _ ≤ _ := hbound

/-- Uniform approximation of the force by the cut-off kernels, with a constant independent of `w`. -/
theorem ef_uniform (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ w : Pos,
      ‖(∫ y, gradient (green g) (w - y.val) ∂mu g ρ) - ∫ y, ef_kernel g ε (w - y.val) ∂mu g ρ‖ ≤
        M * (2 * ε) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  obtain ⟨B, hB, hrow⟩ := eb_row_pt g hg (5 / 2) (by norm_num) (by norm_num) C hC
  refine ⟨2 * K * B, fun ε hε hε2 w => ?_⟩
  have hk := ef_kernel_integrable g hg C hC ρ hρ ε hε w
  rw [← integral_sub (eb_int_grad g hg C hC ρ hρ w) hk]
  have hc : 0 ≤ 2 * K * (2 * ε) ^ (1 / 2 : ℝ) := by positivity
  refine (norm_integral_le_of_norm_le ((hrow ρ hρ w).1.const_mul (2 * K * (2 * ε) ^ (1 / 2 : ℝ))) ?_).trans ?_
  · filter_upwards [eb_ae_mu g ρ ((fun s => w - s) '' singularSet g)
      (((eb_sing_countable g).image _).measure_zero volume)] with y hy
    have hn : w - y.val ∉ singularSet g := fun h => hy ⟨w - y.val, h, by abel⟩
    exact ef_pointwise g K hK (fun z hz => (hb z hz).2) ε hε hε2 (w - y.val) hn
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hrow ρ hρ w).2 hc).trans (le_of_eq (by ring))

/-- EB1. Continuity of the force: for a probability density `ρ ≤ C` the map `w ↦ ∫ gradient (green g) (w − y) dμ(y)` is continuous on `Pos`. -/
theorem eb_force_continuous (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Continuous (fun w : Pos => ∫ y, gradient (green g) (w - y.val) ∂mu g ρ) := by
  obtain ⟨M, hM⟩ := ef_uniform g hg C hC ρ hρ
  have ht : Tendsto (fun ε : ℝ => M * (2 * ε) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => M * (2 * ε) ^ (1 / 2 : ℝ)) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr (by norm_num))
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    convert h using 2
    simp
  have hunif : TendstoUniformly
      (fun (ε : ℝ) (w : Pos) => ∫ y, ef_kernel g ε (w - y.val) ∂mu g ρ)
      (fun w : Pos => ∫ y, gradient (green g) (w - y.val) ∂mu g ρ) (𝓝[>] 0) := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), M * (2 * ε) ^ (1 / 2 : ℝ) < δ :=
      ht.eventually (gt_mem_nhds hδ)
    filter_upwards [hev1, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε1 hε2 w
    rw [dist_eq_norm]
    exact (hM ε hε2.1 hε2.2.le w).trans_lt hε1
  refine hunif.continuous ?_
  refine Filter.Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact ef_approx_cont g hg C hC ρ hρ ε hε.1

end ThermalChaos.EquilibriumProofs
