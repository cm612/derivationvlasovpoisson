module

public import RieszChaos.ProofsB.Cut.SwcMixField

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ContDiff

/-- Exact spatial-field difference, expressed using the two fixed profiles. -/
theorem cut_mix_field_affine (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) :
    (fun x => rieszField D.α (D.F N) t x - rieszField D.α D.g t x) =
      (fun x => (2*cut_mix_rate N) • (rieszField D.α (D.F 1) t x - rieszField D.α D.g t x)) := by
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨B,hB,HB⟩ := hm.schwartz.bound 0 8
  have hb (z : Phase) : D.g t z ≤ B*japaneseBracket z^(-(8:ℝ)) := by
    have h := HB t ht z
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hm.nonnegative t ht z)] at h
    rw [show (-8:ℝ) = -((8:ℕ):ℝ) by norm_num,Real.rpow_neg (japaneseBracket_pos z).le,
      Real.rpow_natCast,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) _)).2
    simpa only [mul_comm] using h
  funext x
  let K := fun y : Pos => rieszKernel D.α (x-y)
  let θ := 2*cut_mix_rate N
  have hm₀ := (hm.schwartz.contDiff t ht).continuous.measurable
  have hi₀ := cut_slice_riesz_row D.hα hm₀ (hm.nonnegative t ht) hB hb x
  have hi (n : ℕ) (hn : 1 ≤ n) := cut_slice_riesz_row D.hα (D.meas n hn t ht)
    (fun z => (HA n t ht z).1) hA (fun z => (HA n t ht z).2) x
  have hLeb₀ := (cut_slice_integrable_density hm₀ (hm.nonnegative t ht)
    (fun z : Phase => K (position z))).1 hi₀
  have hLeb₁ := (cut_slice_integrable_density (D.meas 1 le_rfl t ht)
    (fun z => (HA 1 t ht z).1) (fun z : Phase => K (position z))).1 (hi 1 le_rfl)
  have hμ (n : ℕ) (hn : 1 ≤ n) :
      (∫ z : Phase, K (position z) ∂vlasovMeasure (D.F n) t) =
        rieszField D.α (D.F n) t x :=
    cut_slice_kernel_fubini (D.meas n hn t ht) (fun z => (HA n t ht z).1) K (hi n hn)
  have hμ₀ : (∫ z : Phase, K (position z) ∂vlasovMeasure D.g t) = rieszField D.α D.g t x :=
    cut_slice_kernel_fubini hm₀ (hm.nonnegative t ht) K hi₀
  have hcomb : rieszField D.α (D.F N) t x =
      (1-θ) • rieszField D.α D.g t x + θ • rieszField D.α (D.F 1) t x := by
    rw [←hμ N hN,←hμ 1 le_rfl,←hμ₀,
      cut_slice_integral_density (D.meas N hN t ht) (fun z => (HA N t ht z).1),
      cut_slice_integral_density (D.meas 1 le_rfl t ht) (fun z => (HA 1 t ht z).1),
      cut_slice_integral_density hm₀ (hm.nonnegative t ht),cut_swc_mix_affine_slice D hm N ht]
    change (∫ z, ((1-θ)*D.g t z+θ*D.F 1 t z) • K (position z)) = _
    calc
      _ = ∫ z, (1-θ) • (D.g t z • K (position z)) + θ • (D.F 1 t z • K (position z)) := by
        congr 1
        funext z
        rw [add_smul,mul_smul,mul_smul]
      _ = (∫ z, (1-θ) • (D.g t z • K (position z))) +
          (∫ z, θ • (D.F 1 t z • K (position z))) :=
        integral_add (hLeb₀.smul (1-θ)) (hLeb₁.smul θ)
      _ = _ := by rw [integral_smul,integral_smul]
  change rieszField D.α (D.F N) t x - rieszField D.α D.g t x =
    θ • (rieszField D.α (D.F 1) t x - rieszField D.α D.g t x)
  rw [hcomb,sub_smul,one_smul,smul_sub]
  abel

/-- The spatial derivative of any fixed order of the field defect gains
the full mixture weight. -/
theorem cut_mix_field_jet_of_reference (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (m : ℕ)
    (h : ∃ B ≥ 0, ∀ t ∈ profileTimeInterval D.T,
      let E := fun x => rieszField D.α (D.F 1) t x - rieszField D.α D.g t x
      ContDiff ℝ (m : ℕ∞ω) E ∧ ∀ x, ‖iteratedFDeriv ℝ m E x‖ ≤ B) :
    ∃ B ≥ 0, ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
      ‖iteratedFDeriv ℝ m (fun y => rieszField D.α (D.F N) t y -
        rieszField D.α D.g t y) x‖ ≤ B*(N:ℝ)^(-2:ℝ) := by
  obtain ⟨B,hB,H⟩ := h
  refine ⟨2*B,by positivity,?_⟩
  intro N hN t ht x
  obtain ⟨hc,hD⟩ := H t ht
  rw [cut_mix_field_affine D hm hN ht,iteratedFDeriv_const_smul_apply' hc.contDiffAt,norm_smul]
  have hrate := (cut_mix_rate_pos hN).le
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2*cut_mix_rate N)*B := mul_le_mul_of_nonneg_left (hD x) (by positivity)
    _ ≤ (2*(N:ℝ)^(-2:ℝ))*B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hB
    _ = _ := by ring

end RieszChaos.ProofsB
