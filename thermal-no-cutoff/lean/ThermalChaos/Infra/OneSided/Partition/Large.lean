module
public import ThermalChaos.Infra.OneSided.Partition.Split
public import ThermalChaos.Infra.OneSided.Partition.Small

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- D helper. Facts on `(1+s)^(1/2)`. -/
theorem oj_rpow_half_facts (s : ℝ) (hs : 0 ≤ s) :
    (1 + s) ^ (-(1 / 2 : ℝ)) = ((1 + s) ^ (1 / 2 : ℝ))⁻¹ ∧ 1 ≤ (1 + s) ^ (1 / 2 : ℝ) ∧
      ((1 + s) ^ (1 / 2 : ℝ)) ^ 2 = 1 + s := by
  refine ⟨Real.rpow_neg (by linarith) _, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow]
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + s by linarith)
    rwa [Real.sqrt_one] at this
  · rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]

/-- D2. Large `s`: `log E ≤ C (s² (1+s)^{-1/2} + s (1+s)^{1/2})` for all `s ≥ 0`, via `a = c'/√(1+s)`. -/
theorem oj_large_of (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (hsplit : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a)
    (hlow : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
        C * (s ^ 2 * (1 + s) ^ (-(1 / 2 : ℝ)) + s * (1 + s) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Csm, hCsm, hlowall⟩ := hlow
  obtain ⟨Cs, hCs, hKD⟩ := oj_kernelData_short_of g hg Cρ hC hsplit
  obtain ⟨cos, Cos, hcos, hCos, h4c, hlarge⟩ := one_sided_exponential_proof 1 le_rfl
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = min (1/32) (cos / Cs) := ⟨_, rfl⟩
  have hc'pos : 0 < c' := by rw [hc'def]; exact lt_min (by norm_num) (div_pos hcos hCs)
  have hc'le : c' ≤ 1/32 := by rw [hc'def]; exact min_le_left _ _
  have hc'Cs : c' ≤ cos / Cs := by rw [hc'def]; exact min_le_right _ _
  have hCsc : Cs * c' ≤ cos := by
    have := (le_div_iff₀ hCs).1 hc'Cs
    linarith [mul_comm Cs c']
  have hc'1 : c' ≤ 1 := by linarith
  have hc'sq : c' ^ 2 ≤ c' := by nlinarith
  refine ⟨Csm / c' + Cos * Cs * c', ?_, ?_⟩
  · have h1 := div_pos hCsm hc'pos
    have h2 := mul_pos (mul_pos hCos hCs) hc'pos
    linarith
  intro ρ hρ N hN s hs
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨hpow, ht1, htsq⟩ := oj_rpow_half_facts s hs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + s) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at hpow ht1 htsq
  rw [hpow, ← ht]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c' / t := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos hc'pos (by linarith)
  have haC : a ≤ c' := by rw [ha]; exact div_le_self hc'pos.le ht1
  have ha' : a < 1/16 := by linarith
  have hlamB : |(-s)| * (Cs * a ^ 2) ≤ cos := by
    rw [abs_neg, abs_of_nonneg hs]
    have ha2 : a ^ 2 = c' ^ 2 / (1 + s) := by rw [ha, div_pow, htsq]
    rw [ha2]
    have h2 : s / (1 + s) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    calc s * (Cs * (c' ^ 2 / (1 + s))) = (Cs * c' ^ 2) * (s / (1 + s)) := by ring
      _ ≤ (Cs * c' ^ 2) * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCs.le (sq_nonneg _))
      _ ≤ Cs * c' := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hc'sq hCs.le
      _ ≤ cos := hCsc
  have hKa := hKD a ha0 ha' ρ hρ
  have hsmallB : 4 * |(-s)| * (Cs * a ^ 2) ≤ 1 := by linarith [hlamB, h4c]
  have hrest := negative_restriction_proof (mu g ρ) _ (Cs * a ^ 2) (Cs * a) hKa N N (by omega) le_rfl
    (-s) 1 (by linarith) le_rfl hsmallB
  have hL := hlarge (Position g) (mu g ρ) _ (Cs * a ^ 2) (Cs * a) hKa N N (by omega) le_rfl (-s) hlamB
  rw [hrest, Measure.restrict_univ] at hL
  have hsplitA := oj_split_ae_of g hg Cρ hC ρ hρ a ha0 ha' N hsplit
  have hpt : ∀ᵐ X ∂(Measure.pi fun _ : Fin N => mu g ρ),
      ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ≤
        ENNReal.ofReal (Real.exp (s * (Csm / a))) *
          ENNReal.ofReal (Real.exp (-s * Bkernel (mu g ρ)
            (fun x y : Position g => shortGreen g a (x.val - y.val)) N X)) := by
    filter_upwards [hsplitA] with X hX
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, hX]
    apply Real.exp_le_exp.mpr
    have hb := hlowall a ha0 ha' ρ hρ N (by omega) X
    have hm := mul_le_mul_of_nonneg_left hb hs
    have e : s * (-Csm / a) = -(s * (Csm / a)) := by ring
    linarith
  have hLint : ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ENNReal.ofReal (Real.exp (s * (Csm / a) + Cos * (-s) ^ 2 * (Cs * a))) := by
    calc _ ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (s * (Csm / a))) * ENNReal.ofReal (Real.exp (-s * Bkernel (mu g ρ)
            (fun x y : Position g => shortGreen g a (x.val - y.val)) N X)) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (Real.exp (s * (Csm / a))) * ∫⁻ X, ENNReal.ofReal (Real.exp (-s * Bkernel (mu g ρ)
            (fun x y : Position g => shortGreen g a (x.val - y.val)) N X)) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (s * (Csm / a))) * ENNReal.ofReal (Real.exp (Cos * (-s) ^ 2 * (Cs * a))) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = ENNReal.ofReal (Real.exp (s * (Csm / a) + Cos * (-s) ^ 2 * (Cs * a))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hF := oj_integrable_lower g hg Cρ hC ρ hρ N hN s hs
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin N => mu g ρ] (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X)) :=
    ae_of_all _ fun X => (Real.exp_pos _).le
  have hconv := ofReal_integral_eq_lintegral_ofReal hF.1 hnn
  rw [← hconv, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hLint
  have hpos : 0 < ∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ) :=
    lt_of_lt_of_le one_pos hF.2
  rw [Real.log_le_iff_le_exp hpos]
  refine hLint.trans (Real.exp_le_exp.mpr ?_)
  have eM : s * (Csm / a) = (Csm / c') * (s * t) := by rw [ha, div_div_eq_mul_div]; ring
  have eK : Cos * (-s) ^ 2 * (Cs * a) = (Cos * Cs * c') * (s ^ 2 * t⁻¹) := by rw [ha]; ring
  rw [eM, eK]
  have hA : 0 ≤ Csm / c' := div_nonneg hCsm.le hc'pos.le
  have hB : 0 ≤ Cos * Cs * c' := mul_nonneg (mul_nonneg hCos.le hCs.le) hc'pos.le
  have hX1 : 0 ≤ s * t := mul_nonneg hs (by linarith)
  have hX2 : 0 ≤ s ^ 2 * t⁻¹ := mul_nonneg (sq_nonneg s) (inv_nonneg.2 (by linarith))
  nlinarith [mul_nonneg hA hX2, mul_nonneg hB hX1]

/-- D. Final partition estimate, with the exact conclusion of the frozen `partition_estimate`. -/
theorem partition_estimate_of (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (hsplit : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a)
    (hlow : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
        Integrable (fun X : Fin N → Position g => Real.exp (-s*BG g ρ X))
          (Measure.pi fun _ => mu g ρ) ∧
        1 ≤ (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ∧
        Real.log (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
          C*min (s^2) (s^(3/2 : ℝ)) := by
  obtain ⟨s₀, Cs0, hs₀, hCs0, hsmall⟩ := oj_small g hg Cρ hCρ
  obtain ⟨CL, hCL, hlarge⟩ := oj_large_of g hg Cρ hCρ hsplit hlow
  have hK1 : 0 ≤ CL * (1 + 2 / s₀) :=
    mul_nonneg hCL.le (by have := div_pos two_pos hs₀; linarith)
  refine ⟨Cs0 + CL * (1 + 2 / s₀) + 3 * CL, by linarith, fun ρ hρ N hN s hs => ?_⟩
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hF := oj_integrable_lower g hg Cρ hCρ ρ hρ N hN s hs
  refine ⟨hF.1, hF.2, ?_⟩
  have hlogL := hlarge ρ hρ N hN s hs
  obtain ⟨hpow, ht1, htsq⟩ := oj_rpow_half_facts s hs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + s) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at hpow ht1 htsq
  rw [hpow, ← ht] at hlogL
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt s := ⟨_, rfl⟩
  have hr2 : r ^ 2 = s := by rw [hr]; exact Real.sq_sqrt hs
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg s
  have hs32 : s ^ (3 / 2 : ℝ) = s * r := by
    rw [hr, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hs (by norm_num), Real.rpow_one]
  rw [hs32]
  have ht0 : 0 ≤ t := by linarith
  rcases le_total s 1 with h1 | h1
  · have hr1 : r ≤ 1 := by nlinarith
    have hsr : s ≤ r := by nlinarith
    have hmin : min (s ^ 2) (s * r) = s ^ 2 := min_eq_left (by nlinarith)
    rw [hmin]
    rcases le_total s s₀ with h2 | h2
    · have hsm := hsmall ρ hρ N hN s hs h2
      have hK0 : 0 ≤ (CL * (1 + 2 / s₀)) + 3 * CL := by linarith
      nlinarith [mul_nonneg hK0 (sq_nonneg s)]
    · have hT1 : s ^ 2 * t⁻¹ ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ ht1) (sq_nonneg s)
        linarith
      have ht2 : t ≤ 2 := by nlinarith
      have hT2 : s * t ≤ 2 * s := by nlinarith
      have hs1 : s ≤ s ^ 2 / s₀ := by
        rw [le_div_iff₀ hs₀]
        nlinarith
      have hT3 : 2 * s ≤ 2 / s₀ * s ^ 2 := by
        have : 2 * (s ^ 2 / s₀) = 2 / s₀ * s ^ 2 := by ring
        linarith
      have hB' : s ^ 2 * t⁻¹ + s * t ≤ (1 + 2 / s₀) * s ^ 2 := by nlinarith
      have hK0 : 0 ≤ Cs0 := hCs0.le
      have hfin := mul_le_mul_of_nonneg_left hB' hCL.le
      have hK3 : 0 ≤ Cs0 + 3 * CL := by linarith
      nlinarith [mul_nonneg hK3 (sq_nonneg s), mul_nonneg hK1 (sq_nonneg s)]
  · have hmin : min (s ^ 2) (s * r) = s * r := by
      apply min_eq_right
      have hrs : r ≤ s := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hrs hs]
    rw [hmin]
    have hr1 : 1 ≤ r := by nlinarith
    have hrpos : 0 < r := by linarith
    have htr : r ≤ t := by nlinarith
    have ht2 : t ≤ 2 * r := by nlinarith
    have hT1 : s ^ 2 * t⁻¹ ≤ s * r := by
      have h3 : s ^ 2 * r⁻¹ = s * r := by
        rw [← hr2]
        field_simp
      calc s ^ 2 * t⁻¹ ≤ s ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hrpos htr) (sq_nonneg s)
        _ = s * r := h3
    have hT2 : s * t ≤ 2 * (s * r) := by nlinarith
    have hsum : s ^ 2 * t⁻¹ + s * t ≤ 3 * (s * r) := by linarith
    have hfin := mul_le_mul_of_nonneg_left hsum hCL.le
    have hsr0 : 0 ≤ s * r := mul_nonneg hs hr0
    nlinarith [mul_nonneg (add_nonneg hCs0.le hK1) hsr0]

end ThermalChaos.OneSidedProofs
