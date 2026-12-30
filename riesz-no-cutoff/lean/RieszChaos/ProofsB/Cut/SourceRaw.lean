module

public import RieszChaos.ProofsB.Cut.SourceAssembly
public import RieszChaos.ProofsB.Cut.SourceCenter
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal NNReal

theorem cut_source_mean_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) {C : ℝ}
    (hC : 0 ≤ C) (hb : eLpNorm f 2 μ ≤ ENNReal.ofReal C) : |∫ x, f x ∂μ| ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).1
  have hi := (hf.integrable (by norm_num)).norm
  calc
    _ ≤ ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) :=
      ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f)
    _ = eLpNorm f 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
      exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    _ ≤ _ := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans hb

theorem cut_source_square_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : eLpNorm f 2 μ ≤ ENNReal.ofReal C) : (∫ x, f x ^ 2 ∂μ) ≤ C^2 := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
  norm_num at h
  have heq (x : Ω) : ENNReal.ofReal (f x ^ 2) = ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [heq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [← h, ENNReal.ofReal_pow hC]
  gcongr

theorem cut_source_order (row : ScalesRow) (hr : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signRstar row N ^ (1 + (row.d : ℝ)) ≤ signA row N ^ (-1 / 2 + (row.d : ℝ)) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  change ((N : ℝ) ^ (-(row.Rstar : ℝ))) ^ (1 + (row.d : ℝ)) ≤
    ((N : ℝ) ^ (-(row.a : ℝ))) ^ (-1/2+(row.d : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- The source reduction needs only the raw two-mark second norm and
the second norm of its first projection. -/
def cut_source_raw_inputs : Prop := ∀ D : CutTrial, ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let μ := vlasovMeasure (D.F N) s
    let K := cut_Q D N s
    let J := fun x => ∫ y, K x y ∂μ
    let d := (D.row.d : ℝ)
    let C₁ := C * (N : ℝ) ^ ((1 : ℝ) / 200)
    Measurable (Function.uncurry K) ∧ (∀ z, Integrable (K z) μ) ∧
    MemLp (Function.uncurry K) 2 (μ.prod μ) ∧
    eLpNorm (Function.uncurry K) 2 (μ.prod μ) ≤ ENNReal.ofReal (C₁ * signA D.row N ^ (-1/2+d)) ∧
    MemLp J 2 μ ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal (C₁ * signRstar D.row N ^ (1+d))

theorem cut_source_of_raw_inputs (h : cut_source_raw_inputs) : cut_E8source := by
  apply cut_source_of_inputs
  intro D
  obtain ⟨C,hC,H⟩ := h D
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs
  dsimp only
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let K := cut_Q D N s
  let J := fun z => ∫ w, K z w ∂μ
  let m := ∫ z, J z ∂μ
  let q := separatelyCentredKernel μ K
  let C₁ := C * (N : ℝ) ^ ((1 : ℝ) / 200)
  let A := C₁ * signA D.row N ^ (-1/2+(D.row.d:ℝ))
  let B := C₁ * signRstar D.row N ^ (1+(D.row.d:ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hA : 0 ≤ A := mul_nonneg hC₁ (Real.rpow_nonneg (lengthScale_pos _ hN).le _)
  have hB : 0 ≤ B := mul_nonneg hC₁ (Real.rpow_nonneg (lengthScale_pos _ hN).le _)
  have hBA : B ≤ A := mul_le_mul_of_nonneg_left (cut_source_order D.row D.hrow hN) hC₁
  obtain ⟨hK,hi,hK₂,hKA,hJ,hJB⟩ := H s hs
  have hm : |m| ≤ B := cut_source_mean_bound hJ hB hJB
  obtain ⟨hq,hq₂,hqR,hqL,hqn⟩ :=
    cut_source_center (μ := μ) (cut_source_kernel_symm D N s) hK hi hK₂ hJ
  have hqA : eLpNorm (Function.uncurry q) 2 (μ.prod μ) ≤ ENNReal.ofReal (4 * A) := calc
    _ ≤ _ := hqn
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal A :=
      add_le_add (add_le_add (add_le_add hKA (hJB.trans (ENNReal.ofReal_le_ofReal hBA)))
        (hJB.trans (ENNReal.ofReal_le_ofReal hBA))) (ENNReal.ofReal_le_ofReal (hm.trans hBA))
    _ = _ := by
      rw [← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (by positivity) hA,
        ← ENNReal.ofReal_add (by positivity) hA]
      congr 1
      ring
  have hJB' : eLpNorm (fun x => J x - m) 2 μ ≤ ENNReal.ofReal (4 * B) := calc
    _ ≤ eLpNorm J 2 μ + eLpNorm (fun _ : Phase => m) 2 μ := eLpNorm_sub_le (by norm_num)
    _ = eLpNorm J 2 μ + ENNReal.ofReal |m| := by
      rw [eLpNorm_const m (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal (4 * B) := by
      refine (add_le_add hJB (ENNReal.ofReal_le_ofReal hm)).trans ?_
      rw [← ENNReal.ofReal_add hB hB]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hq, (memLp_two_iff_integrable_sq (hq₂.aestronglyMeasurable)).1 hq₂,
    hqL, hqR, ?_, hJ.sub (memLp_const m), ?_, ?_⟩
  · change (∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ _
    have he : 4 * A = (4 * C * (N : ℝ) ^ ((1 : ℝ) / 200)) *
        signA D.row N ^ (-1/2+(D.row.d:ℝ)) := by dsimp [A,C₁]; ring
    rw [← he]
    exact cut_source_square_bound hq₂ (by positivity : 0 ≤ 4 * A) hqA
  · change eLpNorm (fun x => J x - m) 2 μ ≤ _
    have he : 4 * B = (4 * C * (N : ℝ) ^ ((1 : ℝ) / 200)) *
        signRstar D.row N ^ (1+(D.row.d:ℝ)) := by dsimp [B,C₁]; ring
    rwa [← he]
  · calc
      _ ≤ B := hm
      _ ≤ 4 * B := by linarith
      _ = _ := by dsimp [B,C₁]; ring

end RieszChaos.ProofsB
