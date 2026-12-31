module

public import RieszChaos.ProofsB.Cut.PathBudget
public import RieszChaos.ProofsB.Cut.TreeImpulseTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_path_second_tail (D : CutTrial) (hamp : cut_path_amplitude_at D)
    (ht : cut_path_tail_at D) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal ((cut_raw D n N s i j u Z)^2) ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨K,E,hK,HK⟩ := hamp
  refine ⟨K^2,by positivity,?_⟩
  filter_upwards [HK,ht hδ (2*E+P),eventually_ge_atTop (1:ℕ)] with N HK H hn
  intro s hs n _ i j _ u _
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hbound (Z : Config N) :
      (cut_raw D n N s i j u Z)^2 ≤ K^2 * (N:ℝ)^(2*E) := by
    rw [mul_comm (2:ℝ) E, Real.rpow_mul hN.le, Real.rpow_two, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (HK s n i j Z u) _
  calc
    _ ≤ ∫⁻ _Z in Gᶜ, ENNReal.ofReal (K^2*(N:ℝ)^(2*E)) ∂μ :=
      lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hbound Z)
    _ ≤ ENNReal.ofReal (K^2*(N:ℝ)^(2*E)) * ENNReal.ofReal ((N:ℝ)^(-(2*E+P))) := by
      rw [setLIntegral_const]
      exact mul_le_mul' le_rfl (H s hs)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.rpow_add hN,
        show 2*E + -(2*E + P) = -P by ring]

theorem cut_path_impulse_tail (D : CutTrial) (hamp : cut_path_amplitude_at D)
    (ht : cut_path_tail_at D)
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ) (p : ℝ) :
    ∃ B ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j →
    let P := cut_triple_abs_visit D n N s i j
    let μ := productLaw (D.F N) s N
    let E := (cut_tri_good_marks D s N δ)ᶜ
    Integrable (fun Z => P Z^(2*r)) μ ∧
    (∫ Z in E, P Z^(2*r) ∂μ) ≤ B*(N:ℝ)^(-p) := by
  obtain ⟨C,e,hC,HC⟩ := hamp
  let m := 2*r
  let q := e*(m:ℝ)
  refine ⟨C^m,by positivity,?_⟩
  filter_upwards [HC,ht hδ (q+p),eventually_ge_atTop (1:ℕ)] with N HC H hN
  intro s hs n _ i j _ P μ E
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : IsFiniteMeasure μ := by unfold μ productLaw productMeasure; infer_instance
  have hh := (signH_pos D.row hN).le
  have hm : Measurable P := by
    have heq : P = fun Z => ∫ u in Ioc 0 (signH D.row N), |cut_raw D n N s i j u Z| := by
      funext Z
      exact intervalIntegral.integral_of_le hh
    rw [heq]
    exact ((cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable i j).abs.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 (signH D.row N)))).measurable
  have hb (Z : Config N) : ‖P Z ^ m‖ ≤ C^m * (N:ℝ)^q := by
    have h : ‖P Z‖ ≤ C * (N:ℝ)^e := by
      unfold P cut_triple_abs_visit
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C * (N:ℝ)^e) ?_).trans ?_
      · intro t _
        simpa only [Real.norm_eq_abs,abs_abs] using HC s n i j Z t
      · rw [sub_zero,abs_of_nonneg hh]
        exact mul_le_of_le_one_right (by positivity) (signH_le_one D.hrow hN)
    rw [norm_pow,show q = e*(m:ℝ) from rfl,Real.rpow_mul hN'.le,Real.rpow_natCast,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have hi : Integrable (fun Z => P Z ^ m) μ :=
    (integrable_const _).mono' (hm.pow_const m).aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hi,?_⟩
  have hE : μ.real E ≤ (N:ℝ)^(-(q+p)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (H s hs)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc
    _ ≤ ∫ _Z in E, C^m * (N:ℝ)^q ∂μ := integral_mono hi.integrableOn
      (integrable_const _) (fun Z => (le_abs_self _).trans (hb Z))
    _ = μ.real E * (C^m * (N:ℝ)^q) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ (N:ℝ)^(-(q+p)) * (C^m * (N:ℝ)^q) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hN',show -(q+p)+q = -p by ring]

end RieszChaos.ProofsB
