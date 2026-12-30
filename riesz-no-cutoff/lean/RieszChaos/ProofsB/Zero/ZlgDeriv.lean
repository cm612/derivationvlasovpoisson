module

public import RieszChaos.ProofsB.Zero.ZlgG

/-! # Weighted derivative bounds for the mixture `zlgF η t = (1-η) f_t + η G_t` (PLAN-ZERO Z3 (ii)). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace ENNReal

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- The mixture `F = (1-η) f_t + η G_t`. -/
noncomputable def zlgF {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) (g0 : Phase → ℝ) (η : ℝ) (t : ℝ) (z : Phase) : ℝ :=
  (1 - η) * f t z + η * zlgG hα h g0 t z

theorem zlg_comb_norm {u v : Phase → ℝ} {n : ℕ} (hu : ContDiff ℝ (n : WithTop ℕ∞) u)
    (hv : ContDiff ℝ (n : WithTop ℕ∞) v) (a b : ℝ) (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun w => a * u w + b * v w) z‖ ≤
      |a| * ‖iteratedFDeriv ℝ n u z‖ + |b| * ‖iteratedFDeriv ℝ n v z‖ := by
  have e : (fun w => a * u w + b * v w) = (a • u) + (b • v) := by
    funext w
    simp [smul_eq_mul]
  have hadd : iteratedFDeriv ℝ n (a • u + b • v) z =
      iteratedFDeriv ℝ n (a • u) z + iteratedFDeriv ℝ n (b • v) z :=
    iteratedFDeriv_add_apply (hu.const_smul a).contDiffAt (hv.const_smul b).contDiffAt
  rw [e, hadd, iteratedFDeriv_const_smul_apply hu.contDiffAt,
    iteratedFDeriv_const_smul_apply hv.contDiffAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Real-power estimate with a bounded `F`. -/
theorem zlg_rpow1 {A F C0 lam : ℝ} (hA : 0 ≤ A) (hF : 0 < F) (hAF : A ≤ 2 * F) (hFC : F ≤ C0)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    A ^ (1 - lam) ≤ 2 * F ^ (1 - lam) ∧ F ≤ C0 ^ lam * F ^ (1 - lam) := by
  constructor
  · have h1 : A ^ (1 - lam) ≤ (2 * F) ^ (1 - lam) :=
      Real.rpow_le_rpow hA hAF (by linarith)
    rw [Real.mul_rpow (by norm_num) hF.le] at h1
    have h2 : (2 : ℝ) ^ (1 - lam) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - lam) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc A ^ (1 - lam) ≤ 2 ^ (1 - lam) * F ^ (1 - lam) := h1
      _ ≤ 2 * F ^ (1 - lam) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hF.le _)
  · have h3 : F = F ^ (1 - lam) * F ^ lam := by
      rw [← Real.rpow_add hF]
      simp
    have h4 : F ^ lam ≤ C0 ^ lam := Real.rpow_le_rpow hF.le hFC hlam0.le
    calc F = F ^ (1 - lam) * F ^ lam := h3
      _ ≤ F ^ (1 - lam) * C0 ^ lam := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hF.le _)
      _ = C0 ^ lam * F ^ (1 - lam) := mul_comm _ _

/-- Real-power estimate with the weight `η^{-2λ}`. -/
theorem zlg_rpow2 {A G F η lam Cd : ℝ} (hA : 0 ≤ A) (hG : 0 < G) (hη : 0 < η) (_hη1 : η ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hCd : 0 ≤ Cd) (hAle : A ≤ Cd * G ^ 2)
    (hAF : A ≤ 2 * F) (hFG : η * G ≤ F) :
    A ^ (1 - lam) ≤ 2 * Cd ^ lam * η ^ (-(2 * lam)) * F := by
  have hF : 0 < F := lt_of_lt_of_le (mul_pos hη hG) hFG
  have hnn : 0 ≤ 2 * Cd ^ lam * η ^ (-(2 * lam)) * F :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hCd _))
      (Real.rpow_nonneg hη.le _)) hF.le
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0, Real.zero_rpow (by linarith)]
    exact hnn
  have hsplit : A ^ (1 - lam) = A ^ (1 - 2 * lam) * A ^ lam := by
    rw [← Real.rpow_add hApos]
    congr 1
    ring
  have h1 : A ^ (1 - 2 * lam) ≤ 2 * F ^ (1 - 2 * lam) := by
    have h1' : A ^ (1 - 2 * lam) ≤ (2 * F) ^ (1 - 2 * lam) :=
      Real.rpow_le_rpow hA hAF (by linarith)
    rw [Real.mul_rpow (by norm_num) hF.le] at h1'
    have h2' : (2 : ℝ) ^ (1 - 2 * lam) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - 2 * lam) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc A ^ (1 - 2 * lam) ≤ 2 ^ (1 - 2 * lam) * F ^ (1 - 2 * lam) := h1'
      _ ≤ 2 * F ^ (1 - 2 * lam) := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hF.le _)
  have h2 : A ^ lam ≤ Cd ^ lam * G ^ (2 * lam) := by
    have h2' : A ^ lam ≤ (Cd * G ^ 2) ^ lam := Real.rpow_le_rpow hA hAle hlam0.le
    rw [Real.mul_rpow hCd (sq_nonneg G)] at h2'
    have hG2 : (G ^ 2) ^ lam = G ^ (2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]
      norm_num
    rw [hG2] at h2'
    exact h2'
  have h3 : F ^ (1 - 2 * lam) = F * F ^ (-(2 * lam)) := by
    rw [show (1 - 2 * lam) = 1 + (-(2 * lam)) by ring, Real.rpow_add hF, Real.rpow_one]
  have h4 : F ^ (-(2 * lam)) ≤ (η * G) ^ (-(2 * lam)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hη hG) hFG (by linarith)
  have h5 : (η * G) ^ (-(2 * lam)) = η ^ (-(2 * lam)) * G ^ (-(2 * lam)) :=
    Real.mul_rpow hη.le hG.le
  have h6 : G ^ (-(2 * lam)) * G ^ (2 * lam) = 1 := by
    rw [← Real.rpow_add hG]
    simp
  have h4' : F ^ (-(2 * lam)) ≤ η ^ (-(2 * lam)) * G ^ (-(2 * lam)) := h4.trans_eq h5
  calc A ^ (1 - lam) = A ^ (1 - 2 * lam) * A ^ lam := hsplit
    _ ≤ (2 * F ^ (1 - 2 * lam)) * (Cd ^ lam * G ^ (2 * lam)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hA _) (by positivity)
    _ = 2 * Cd ^ lam * (F * F ^ (-(2 * lam))) * G ^ (2 * lam) := by rw [h3]; ring
    _ ≤ 2 * Cd ^ lam * (F * (η ^ (-(2 * lam)) * G ^ (-(2 * lam)))) * G ^ (2 * lam) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hG.le _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h4' hF.le
    _ = 2 * Cd ^ lam * η ^ (-(2 * lam)) * F * (G ^ (-(2 * lam)) * G ^ (2 * lam)) := by ring
    _ = 2 * Cd ^ lam * η ^ (-(2 * lam)) * F := by rw [h6, mul_one]

/-- **Z3 (ii)**: uniform weighted bounds for the mixture `zlgF η t`, `η ∈ (0,1/2]`. -/
theorem zlg_deriv {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) {n : ℕ} (hn : 0 < n)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (zlgF hα h g0 η t) z‖ ≤ C * zlgF hα h g0 η t z ^ (1 - lam) ∧
      ‖iteratedFDeriv ℝ n (zlgF hα h g0 η t) z‖ ≤ C * η ^ (-(2 * lam)) * zlgF hα h g0 η t z := by
  obtain ⟨Cf, hCf0, hCf⟩ := flat_propagation hα h n hn lam ⟨hlam0, by linarith⟩
  obtain ⟨CG, hCG0, hCG⟩ := zlgG_iter hα h hE n
  obtain ⟨Cd, hCd0, hCd⟩ := zlgG_dom hα h hE
  obtain ⟨Mc, hMc⟩ := hE.decay 0 0
  have hg0le : ∀ w, g0 w ≤ Mc := fun w => by
    have := hMc w
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.pos w).le] at this
    exact this
  have hMc0 : 0 ≤ Mc := (hE.pos 0).le.trans (hg0le 0)
  let C0 : ℝ := Cd * Mc ^ 2 + Mc
  have hC00 : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  let C1 : ℝ := 2 * Cf + CG * C0 ^ lam
  let C2 : ℝ := 2 * Cf * Cd ^ lam + CG
  have hC1 : 0 ≤ C1 := by
    dsimp [C1]
    exact add_nonneg (by linarith) (mul_nonneg hCG0 (Real.rpow_nonneg hC00 _))
  have hC2 : 0 ≤ C2 := by
    dsimp [C2]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf0) (Real.rpow_nonneg hCd0 _)) hCG0
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun η hη t ht z => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη1 : η ≤ 1 / 2 := hη.2
  have hA0 : 0 ≤ f t z := h.nonnegative t ht z
  have hG : 0 < zlgG hα h g0 t z := zlgG_pos hα h hE t z
  have hGle : zlgG hα h g0 t z ≤ Mc := hg0le _
  have hFdef : zlgF hα h g0 η t z = (1 - η) * f t z + η * zlgG hα h g0 t z := rfl
  have hFpos : 0 < zlgF hα h g0 η t z := by
    rw [hFdef]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hA0
    have := mul_pos hη0 hG
    linarith
  have hAF : f t z ≤ 2 * zlgF hα h g0 η t z := by
    rw [hFdef]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * η) hA0
    have := mul_pos hη0 hG
    nlinarith
  have hηGF : η * zlgG hα h g0 t z ≤ zlgF hα h g0 η t z := by
    rw [hFdef]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hA0
    linarith
  have hFC0 : zlgF hα h g0 η t z ≤ C0 := by
    have hAG : f t z ≤ Cd * Mc ^ 2 := by
      have h1 := hCd t ht z
      have h2 : zlgG hα h g0 t z ^ 2 ≤ Mc ^ 2 := pow_le_pow_left₀ hG.le hGle 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd0)
    rw [hFdef]
    have e1 : (1 - η) * f t z ≤ f t z := by nlinarith
    have e2 : η * zlgG hα h g0 t z ≤ Mc := by nlinarith
    dsimp [C0]
    linarith
  have hcf : ContDiff ℝ (n : WithTop ℕ∞) (f t) :=
    (h.schwartz.contDiff t ht).of_le (by exact_mod_cast le_top)
  have hcG : ContDiff ℝ (n : WithTop ℕ∞) (zlgG hα h g0 t) :=
    (zlgG_contDiff hα h hE ht).of_le (by exact_mod_cast le_top)
  have hcomb := zlg_comb_norm hcf hcG (1 - η) η z
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - η), abs_of_nonneg hη0.le] at hcomb
  have hD : ‖iteratedFDeriv ℝ n (zlgF hα h g0 η t) z‖ ≤
      (1 - η) * ‖iteratedFDeriv ℝ n (f t) z‖ +
        η * ‖iteratedFDeriv ℝ n (zlgG hα h g0 t) z‖ := hcomb
  have hX : ‖iteratedFDeriv ℝ n (f t) z‖ ≤ Cf * f t z ^ (1 - lam) := hCf t ht z
  have hY : ‖iteratedFDeriv ℝ n (zlgG hα h g0 t) z‖ ≤ CG * zlgG hα h g0 t z := hCG t ht z
  set Fv := zlgF hα h g0 η t z with hFv
  set G := zlgG hα h g0 t z with hGv
  set A := f t z with hAv
  have hX0 : 0 ≤ ‖iteratedFDeriv ℝ n (f t) z‖ := norm_nonneg _
  have hXη : (1 - η) * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ Cf * A ^ (1 - lam) := by
    nlinarith
  have hYη : η * ‖iteratedFDeriv ℝ n (zlgG hα h g0 t) z‖ ≤ η * (CG * G) :=
    mul_le_mul_of_nonneg_left hY hη0.le
  have hsum : ‖iteratedFDeriv ℝ n (zlgF hα h g0 η t) z‖ ≤
      Cf * A ^ (1 - lam) + CG * (η * G) := by
    nlinarith
  have hpow1 := zlg_rpow1 (A := A) (F := Fv) (C0 := C0) hA0 hFpos hAF hFC0 hlam0 hlam1
  have hpow2 := zlg_rpow2 (A := A) (G := G) (F := Fv) (η := η) (lam := lam) (Cd := Cd)
    hA0 hG hη0 (by linarith) hlam0 hlam1 hCd0 (by simpa [hGv] using hCd t ht z) hAF hηGF
  have hη_pow : 1 ≤ η ^ (-(2 * lam)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 (by linarith) (by linarith)
  have hFpow : 0 ≤ Fv ^ (1 - lam) := Real.rpow_nonneg hFpos.le _
  have hFη : 0 ≤ η ^ (-(2 * lam)) * Fv := mul_nonneg (by linarith) hFpos.le
  constructor
  · -- first bound: C1 * Fv^(1-lam)
    have hA' : Cf * A ^ (1 - lam) ≤ Cf * (2 * Fv ^ (1 - lam)) :=
      mul_le_mul_of_nonneg_left hpow1.1 hCf0
    have hB' : CG * (η * G) ≤ CG * (C0 ^ lam * Fv ^ (1 - lam)) :=
      mul_le_mul_of_nonneg_left (hηGF.trans hpow1.2) hCG0
    have hC1F : C1 * Fv ^ (1 - lam) ≤ (C1 + C2) * Fv ^ (1 - lam) :=
      mul_le_mul_of_nonneg_right (by linarith) hFpow
    have hfin : C1 * Fv ^ (1 - lam) = Cf * (2 * Fv ^ (1 - lam)) + CG * (C0 ^ lam * Fv ^ (1 - lam)) := by
      dsimp [C1]; ring
    nlinarith
  · -- second bound: C2 * η^(-2lam) * Fv
    have hA' : Cf * A ^ (1 - lam) ≤ Cf * (2 * Cd ^ lam * η ^ (-(2 * lam)) * Fv) :=
      mul_le_mul_of_nonneg_left hpow2 hCf0
    have hB' : CG * (η * G) ≤ CG * (η ^ (-(2 * lam)) * Fv) :=
      mul_le_mul_of_nonneg_left ((hηGF).trans (le_mul_of_one_le_left hFpos.le hη_pow)) hCG0
    have hC2F : C2 * (η ^ (-(2 * lam)) * Fv) ≤ (C1 + C2) * (η ^ (-(2 * lam)) * Fv) :=
      mul_le_mul_of_nonneg_right (by linarith) hFη
    have hfin : C2 * (η ^ (-(2 * lam)) * Fv) =
        Cf * (2 * Cd ^ lam * η ^ (-(2 * lam)) * Fv) + CG * (η ^ (-(2 * lam)) * Fv) := by
      dsimp [C2]; ring
    have hfin2 : (C1 + C2) * η ^ (-(2 * lam)) * Fv = (C1 + C2) * (η ^ (-(2 * lam)) * Fv) := by ring
    nlinarith

end RieszChaos
