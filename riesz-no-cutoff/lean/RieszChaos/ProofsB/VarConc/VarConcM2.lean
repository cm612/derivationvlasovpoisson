module

public import RieszChaos.ProofsB.VarConc.VarConcM

/-! # Helpers M2: polynomial domination for the Vlasov density and its derivatives -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The dominating function `(1 + ‖z‖²)^{-4}`. -/
noncomputable def concDom (z : Phase) : ℝ := (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ))

lemma concDom_eq (z : Phase) : concDom z = ((1 + ‖z‖ ^ 2) ^ 4)⁻¹ := by
  unfold concDom
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma concDom_nonneg (z : Phase) : 0 ≤ concDom z := by
  rw [concDom_eq]; positivity

lemma concDom_integrable : Integrable concDom (volume : Measure Phase) := by
  have hdim : (Module.finrank ℝ Phase : ℝ) < 8 := by
    have : Module.finrank ℝ Phase = 6 := by
      simp [Phase, Pos, Module.finrank_prod, finrank_euclideanSpace]
    rw [this]; norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Phase)) (r := 8) hdim
  convert h using 2 with z
  unfold concDom
  norm_num

/-- The bracket dominates the norm: `‖z‖ ≤ ⟨z⟩`. -/
lemma conc_norm_sq_le_bracket (z : Phase) : 1 + ‖z‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
  rw [japaneseBracket_sq, phaseNormSq_def]
  have h1 : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.1]
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.2]
  linarith

lemma conc_norm_le_bracket (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
  have h := conc_norm_sq_le_bracket z
  have hb := japaneseBracket_pos z
  nlinarith [norm_nonneg z]

lemma conc_one_le_bracket (z : Phase) : 1 ≤ japaneseBracket z := one_le_japaneseBracket z

/-- Polynomial decay of the value of the density: `|f_t(z)| ≤ C (1+‖z‖²)^{-4}`. -/
lemma conc_val_dom {T : ℝ} {f : ℝ → Phase → ℝ} (hS : UniformSchwartz T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖f t z‖ ≤ K * concDom z := by
  obtain ⟨C, hC, hb⟩ := hS.bound 0 9
  refine ⟨C, hC, fun t ht z => ?_⟩
  have h := hb t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hb0 := japaneseBracket_pos z
  have hb1 := conc_one_le_bracket z
  rw [concDom_eq]
  have h8 : 1 + ‖z‖ ^ 2 ≤ japaneseBracket z ^ 2 := conc_norm_sq_le_bracket z
  have h84 : (1 + ‖z‖ ^ 2) ^ 4 ≤ japaneseBracket z ^ 8 := by
    calc (1 + ‖z‖ ^ 2) ^ 4 ≤ (japaneseBracket z ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h8 4
      _ = japaneseBracket z ^ 8 := by ring
  have hpos : 0 < (1 + ‖z‖ ^ 2) ^ 4 := by positivity
  have hb8 : 0 < japaneseBracket z ^ 8 := by positivity
  -- ‖f‖ ≤ C / ⟨z⟩^9 ≤ C / ⟨z⟩^8 ≤ C / (1+‖z‖²)^4
  have hle9 : japaneseBracket z ^ 8 ≤ japaneseBracket z ^ 9 := by
    have : japaneseBracket z ^ 8 * 1 ≤ japaneseBracket z ^ 8 * japaneseBracket z := by
      apply mul_le_mul_of_nonneg_left hb1 hb8.le
    rw [pow_succ]; linarith
  rw [le_mul_inv_iff₀ hpos]
  calc ‖f t z‖ * (1 + ‖z‖ ^ 2) ^ 4 ≤ ‖f t z‖ * japaneseBracket z ^ 8 := by
        apply mul_le_mul_of_nonneg_left h84 (norm_nonneg _)
    _ ≤ ‖f t z‖ * japaneseBracket z ^ 9 := by
        apply mul_le_mul_of_nonneg_left hle9 (norm_nonneg _)
    _ = japaneseBracket z ^ 9 * ‖f t z‖ := by ring
    _ ≤ C := h

/-- `⟨z⟩^8 ≥ (1 + ‖z‖²)^4`, hence `(⟨z⟩^8)⁻¹ ≤ concDom z`. -/
lemma conc_inv_bracket_le (z : Phase) : (japaneseBracket z ^ 8)⁻¹ ≤ concDom z := by
  rw [concDom_eq]
  have h8 : 1 + ‖z‖ ^ 2 ≤ japaneseBracket z ^ 2 := conc_norm_sq_le_bracket z
  have h84 : (1 + ‖z‖ ^ 2) ^ 4 ≤ japaneseBracket z ^ 8 := by
    calc (1 + ‖z‖ ^ 2) ^ 4 ≤ (japaneseBracket z ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h8 4
      _ = japaneseBracket z ^ 8 := by ring
  exact inv_anti₀ (by positivity) h84

/-- The velocity-field direction `(v, E)` has norm at most `(1 + C_E) ⟨z⟩`. -/
lemma conc_dir_norm (z : Phase) (E : Pos) (CE : ℝ) (hCE : 0 ≤ CE) (hE : ‖E‖ ≤ CE) :
    ‖((velocity z, E) : Phase)‖ ≤ (1 + CE) * japaneseBracket z := by
  have hb1 := conc_one_le_bracket z
  have hv : ‖velocity z‖ ≤ japaneseBracket z := by
    unfold velocity
    exact (norm_snd_le z).trans (conc_norm_le_bracket z)
  rw [Prod.norm_def]
  apply max_le
  · exact hv.trans (by nlinarith)
  · nlinarith

/-- Polynomial decay of the time derivative of the density along the characteristic field. -/
lemma conc_deriv_dom {T : ℝ} {f : ℝ → Phase → ℝ} (hS : UniformSchwartz T f)
    (hE : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField 2 f t (position z)‖ ≤ CE) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z))‖ ≤ K * concDom z := by
  obtain ⟨C, hC, hb⟩ := hS.bound 1 9
  obtain ⟨CE, hCE, hbE⟩ := hE
  refine ⟨C * (1 + CE), by positivity, fun t ht z => ?_⟩
  have hb9 := hb t ht z
  rw [norm_iteratedFDeriv_one] at hb9
  have hbz := conc_one_le_bracket z
  have hbpos := japaneseBracket_pos z
  have hdir := conc_dir_norm z (rieszField 2 f t (position z)) CE hCE (hbE t ht z)
  have hX : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ≤ C * concDom z := by
    have hb8 : 0 < japaneseBracket z ^ 8 := by positivity
    have h1 : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ≤ C * (japaneseBracket z ^ 8)⁻¹ := by
      rw [le_mul_inv_iff₀ hb8]
      calc ‖fderiv ℝ (f t) z‖ * japaneseBracket z * japaneseBracket z ^ 8
          = japaneseBracket z ^ 9 * ‖fderiv ℝ (f t) z‖ := by ring
        _ ≤ C := hb9
    calc ‖fderiv ℝ (f t) z‖ * japaneseBracket z
        ≤ C * (japaneseBracket z ^ 8)⁻¹ := h1
      _ ≤ C * concDom z := mul_le_mul_of_nonneg_left (conc_inv_bracket_le z) hC
  have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ (f t) z)
    (velocity z, rieszField 2 f t (position z))
  calc ‖fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z))‖
      ≤ ‖fderiv ℝ (f t) z‖ * ‖((velocity z, rieszField 2 f t (position z)) : Phase)‖ := hop
    _ ≤ ‖fderiv ℝ (f t) z‖ * ((1 + CE) * japaneseBracket z) :=
        mul_le_mul_of_nonneg_left hdir (norm_nonneg _)
    _ = (1 + CE) * (‖fderiv ℝ (f t) z‖ * japaneseBracket z) := by ring
    _ ≤ (1 + CE) * (C * concDom z) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C * (1 + CE) * concDom z := by ring

end RieszChaos.ProofsB
