module

public import RieszChaos.ProofsB.SoftReverse.RvsSamGReplace
public import RieszChaos.ProofsB.SoftReverse.RvsSamGDiag
public import RieszChaos.ProofsB.SoftReverse.RvsLindWire
public import RieszChaos.ProofsB.SoftReverse.RvsSamGBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The coordinate projection `y ↦ y 0` on `Fin 1 → ℝ` has norm at most one. -/
lemma rvsWir_proj_norm :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  simpa using norm_le_pi_norm v 0

/-- Composition with the projection: `y ↦ ψ (y 0)` has derivatives bounded as those of `ψ`. -/
lemma rvsWir_phi_bound (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (K : ℝ)
    (hK : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K) :
    ContDiff ℝ 3 (fun y : Fin 1 → ℝ => ψ (y 0)) ∧
      ∀ i ≤ 3, ∀ y, ‖iteratedFDeriv ℝ i (fun y : Fin 1 → ℝ => ψ (y 0)) y‖ ≤ K := by
  set g := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) with hg
  have e : (fun y : Fin 1 → ℝ => ψ (y 0)) = ψ ∘ g := rfl
  refine ⟨?_, fun i hi y => ?_⟩
  · rw [e]
    exact hψ.comp (ContinuousLinearMap.contDiff g)
  · rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right g hψ y (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hP : ∏ _ : Fin i, ‖g‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) rvsWir_proj_norm
    have hf : ‖iteratedFDeriv ℝ i ψ (g y)‖ ≤ K := hK i hi _
    calc _ ≤ ‖iteratedFDeriv ℝ i ψ (g y)‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ ≤ K := by rw [mul_one]; exact hf

/-- A `K`-bounded first derivative makes `ψ` `K`-Lipschitz. -/
lemma rvsWir_lip (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (K0 : ℝ)
    (h1 : ∀ x, ‖iteratedFDeriv ℝ 1 ψ x‖ ≤ K0) (u v : ℝ) :
    |ψ u - ψ v| ≤ K0 * |u - v| := by
  have hd : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ ψ x := fun x _ =>
    (hψ.differentiable (by norm_num)) x
  have hb : ∀ x ∈ (univ : Set ℝ), ‖fderiv ℝ ψ x‖ ≤ K0 := fun x _ => by
    rw [← norm_iteratedFDeriv_one]
    exact h1 x
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hd hb convex_univ (mem_univ v) (mem_univ u)
  simp only [Real.norm_eq_abs] at this
  exact this

/-- Change of variables for the normalised sum: `∫ f((√n)⁻¹ ∑ x_i) dγ^n = ∫ f dγ`. -/
lemma rvsWir_sum_integral {m n : ℕ} (f : RvsV m → ℝ) (hf : Continuous f) (hn : 1 ≤ n) :
    ∫ x : Fin n → RvsV m, f ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i)
        ∂(Measure.pi fun _ : Fin n => rvsGamma m)
      = ∫ y, f y ∂(rvsGamma m) := by
  have hT : Measurable (fun x : Fin n → RvsV m => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i) := by
    fun_prop
  calc ∫ x : Fin n → RvsV m, f ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i)
        ∂(Measure.pi fun _ : Fin n => rvsGamma m)
      = ∫ y, f y ∂((Measure.pi fun _ : Fin n => rvsGamma m).map
          (fun x : Fin n → RvsV m => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i)) :=
        (integral_map hT.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(rvsGamma m) := by rw [rvs_samg_sum hn]

/-- Uniform Lindeberg-replacement bound for one form and a `C³` test function `ψ`. -/
theorem rvsWir_repl_bound (hL : RvsLindStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m N : ℕ) (P : Measure (RvsV m)) [IsProbabilityMeasure P]
      (hp : RvsV m →L[ℝ] RvsV m) (K R L K0 : ℝ) (ψ : ℝ → ℝ),
      ContDiff ℝ 3 ψ → (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K0) →
      1 ≤ N → (∫ x, x ∂P = 0) →
      (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
      (∀ᵐ x ∂P, ‖x‖ ≤ K) → RvsSymm hp → 0 ≤ R →
      (∀ᵐ x ∂P, ‖hp x‖ ≤ R) → (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (hp y)| ≤ L) →
      rvsHS hp ≤ R ^ 2 →
      |∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => P)
          - ∫ y, ψ (rvsQuad hp y) ∂(rvsGamma m)|
        ≤ C * K0 * (N : ℝ) * ((N : ℝ) ^ (-2 : ℝ) * R ^ 4 + (N : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
              ^ (3 / 4 : ℝ) + K0 * (R / Real.sqrt (N : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := hL
  refine ⟨|Cs 1|, abs_nonneg _, ?_⟩
  intro m N P _ hp K R L K0 ψ hψ hψb hN hmean hcov hK hsym hR0 hPR hPL hHS
  have hK0 : 0 ≤ K0 := (norm_nonneg _).trans (hψb 0 (by norm_num) 0)
  obtain ⟨hφ, hφb⟩ := rvsWir_phi_bound ψ hψ K0 hψb
  have hψ0 : ∀ x, |ψ x| ≤ K0 := fun x => by
    have := hψb 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- Lindeberg for the form `F x = rvsForm hp univ x` against `φ y = ψ (y 0)`
  have hLin := hCs m N 1 N P (fun _ => Finset.univ) (fun _ => hp) K R L K0
    (fun y : Fin 1 → ℝ => ψ (y 0)) hmean hcov hK (fun _ => hsym) hN (fun _ => by simp)
    (fun _ => hPR) (fun _ => hPL) (fun _ => hHS) hφ (fun y => hφb 3 le_rfl y)
    ⟨K0, fun y => hψ0 (y 0)⟩
  have hLip : ∀ x, ‖iteratedFDeriv ℝ 1 ψ x‖ ≤ K0 := fun x => hψb 1 (by norm_num) x
  have hψ1 : ∀ u v, |ψ u - ψ v| ≤ K0 * |u - v| := fun u v => rvsWir_lip ψ hψ K0 hLip u v
  have hQnn : 0 ≤ (N : ℝ) ^ (-2 : ℝ) * R ^ 4 + (N : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    positivity
  have hQ34 : 0 ≤ ((N : ℝ) ^ (-2 : ℝ) * R ^ 4 + (N : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
      ^ (3 / 4 : ℝ) := Real.rpow_nonneg hQnn _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : |∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => P)
      - ∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)|
      ≤ |Cs 1| * K0 * (N : ℝ) * ((N : ℝ) ^ (-2 : ℝ) * R ^ 4 + (N : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
          ^ (3 / 4 : ℝ) := by
    refine hLin.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hK0) hN0) hQ34
  -- Gaussian side
  have hFc : Continuous (fun x : Fin N → RvsV m => rvsForm hp Finset.univ x) :=
    rvs_samg_form_cont hp Finset.univ
  have hGc : Continuous (fun x : Fin N → RvsV m =>
      rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)) := by
    have := rvsQuadY_cont hp (Finset.univ : Finset (Fin N))
    simpa using this
  have hQc : Continuous (fun y : RvsV m => rvsQuad hp y) := by
    unfold rvsQuad
    fun_prop
  have hψF : Continuous (fun x : Fin N → RvsV m => ψ (rvsForm hp Finset.univ x)) :=
    hψ.continuous.comp hFc
  have hψG : Continuous (fun x : Fin N → RvsV m =>
      ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))) :=
    hψ.continuous.comp hGc
  have hcardU : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hdiag0 := rvs_samg_diag rvsDiagStmt_holds Finset.univ hp hsym
    (by rw [hcardU]; exact hN)
  rw [hcardU] at hdiag0
  obtain ⟨hdint, hdbd⟩ := hdiag0
  have hfm : AEStronglyMeasurable (fun x : Fin N → RvsV m =>
      rvsForm hp Finset.univ x - rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))
      (Measure.pi fun _ : Fin N => rvsGamma m) :=
    ((hFc.sub hGc)).aestronglyMeasurable
  have hb : ∫ x : Fin N → RvsV m, (rvsForm hp Finset.univ x
      - rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => rvsGamma m) ≤ R ^ 2 / (N : ℝ) :=
    hdbd.trans (div_le_div_of_nonneg_right hHS hN0)
  have hl1 := rvs_l1_bound (Measure.pi fun _ : Fin N => rvsGamma m) hfm hdint hR0
    (by exact_mod_cast hN) hb
  have hint2 : Integrable (fun x : Fin N → RvsV m => K0 * |rvsForm hp Finset.univ x
      - rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)|) (Measure.pi fun _ : Fin N => rvsGamma m) :=
    (rvs_abs_integrable _ hfm hdint).const_mul K0
  have hint1 : Integrable (fun x : Fin N → RvsV m =>
      |ψ (rvsForm hp Finset.univ x) - ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))|)
      (Measure.pi fun _ : Fin N => rvsGamma m) :=
    Integrable.mono' hint2 ((hψF.sub hψG).abs.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hψ1 _ _)
  have hlip : |∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)
      - ∫ x, ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))
          ∂(Measure.pi fun _ : Fin N => rvsGamma m)| ≤ K0 * (R / Real.sqrt (N : ℝ)) := by
    have hI1 : Integrable (fun x : Fin N → RvsV m => ψ (rvsForm hp Finset.univ x))
        (Measure.pi fun _ : Fin N => rvsGamma m) :=
      Integrable.of_bound hψF.aestronglyMeasurable K0
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact (by simpa using hψb 0 (by norm_num) (rvsForm hp Finset.univ x)))
    have hI2 : Integrable (fun x : Fin N → RvsV m =>
        ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)))
        (Measure.pi fun _ : Fin N => rvsGamma m) :=
      Integrable.of_bound hψG.aestronglyMeasurable K0
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact (by simpa using hψb 0 (by norm_num) _))
    rw [← integral_sub hI1 hI2]
    calc |∫ x, (ψ (rvsForm hp Finset.univ x) - ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)))
          ∂(Measure.pi fun _ : Fin N => rvsGamma m)|
        ≤ ∫ x, |ψ (rvsForm hp Finset.univ x) - ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))|
            ∂(Measure.pi fun _ : Fin N => rvsGamma m) := abs_integral_le_integral_abs
      _ ≤ ∫ x, K0 * |rvsForm hp Finset.univ x - rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)|
            ∂(Measure.pi fun _ : Fin N => rvsGamma m) :=
          integral_mono hint1 hint2 (fun x => hψ1 _ _)
      _ = K0 * ∫ x, |rvsForm hp Finset.univ x - rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)|
            ∂(Measure.pi fun _ : Fin N => rvsGamma m) := integral_const_mul _ _
      _ ≤ K0 * (R / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hl1.trans (le_of_eq (div_eq_mul_inv _ _).symm)) hK0
  -- change of variables for the normalised sum
  have hsum := rvsWir_sum_integral (fun y => ψ (rvsQuad hp y)) (hψ.continuous.comp hQc) hN
  have hsplit : ∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => P)
      - ∫ y, ψ (rvsQuad hp y) ∂(rvsGamma m)
      = (∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => P)
          - ∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m))
        + (∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)
          - ∫ x, ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))
              ∂(Measure.pi fun _ : Fin N => rvsGamma m)) := by
    rw [← hsum]
    ring
  rw [hsplit]
  calc _ ≤ |∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => P)
          - ∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)|
        + |∫ x, ψ (rvsForm hp Finset.univ x) ∂(Measure.pi fun _ : Fin N => rvsGamma m)
          - ∫ x, ψ (rvsQuad hp ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))
              ∂(Measure.pi fun _ : Fin N => rvsGamma m)| := abs_add_le _ _
    _ ≤ |Cs 1| * K0 * (N : ℝ) * ((N : ℝ) ^ (-2 : ℝ) * R ^ 4 + (N : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
          ^ (3 / 4 : ℝ) + K0 * (R / Real.sqrt (N : ℝ)) := add_le_add hA hlip

/-- Sequence form of the replacement hypothesis of `rvs_val_fin`. -/
theorem rvs_wir_repl (m k : ℕ → ℕ) (P : (j : ℕ) → Measure (RvsV (m j)))
    [∀ j, IsProbabilityMeasure (P j)] (hk : ∀ j, 1 ≤ k j)
    (hp : (j : ℕ) → RvsV (m j) →L[ℝ] RvsV (m j)) (hps : ∀ j, RvsSymm (hp j))
    (K R L : ℕ → ℝ)
    (hmean : ∀ j, ∫ x, x ∂(P j) = 0)
    (hcov : ∀ j (a b : RvsV (m j)), ∫ x, inner ℝ x a * inner ℝ x b ∂(P j) = inner ℝ a b)
    (hK : ∀ j, ∀ᵐ x ∂(P j), ‖x‖ ≤ K j) (hR0 : ∀ j, 0 ≤ R j)
    (hPR : ∀ j, ∀ᵐ x ∂(P j), ‖hp j x‖ ≤ R j)
    (hPL : ∀ j, ∀ᵐ x ∂(P j), ∀ᵐ y ∂(P j), |inner ℝ x (hp j y)| ≤ L j)
    (hHS : ∀ j, rvsHS (hp j) ≤ R j ^ 2)
    (hconv1 : Tendsto (fun j => (k j : ℝ) * (((k j : ℝ)) ^ (-2 : ℝ) * R j ^ 4
        + ((k j : ℝ)) ^ (-3 : ℝ) * R j ^ 2 * L j ^ 2) ^ (3 / 4 : ℝ)) atTop (𝓝 0))
    (hconv2 : Tendsto (fun j => R j / Real.sqrt (k j : ℝ)) atTop (𝓝 0))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (K0 : ℝ)
    (hψb : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K0) :
    Tendsto (fun j => ∫ x, ψ (rvsForm (hp j) Finset.univ x)
        ∂(Measure.pi fun _ : Fin (k j) => P j)
      - ∫ y, ψ (rvsQuad (hp j) y) ∂(rvsGamma (m j))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hbd⟩ := rvsWir_repl_bound rvsLindStmt_holds
  have hbj : ∀ j, ‖∫ x, ψ (rvsForm (hp j) Finset.univ x)
        ∂(Measure.pi fun _ : Fin (k j) => P j)
      - ∫ y, ψ (rvsQuad (hp j) y) ∂(rvsGamma (m j))‖
      ≤ C * K0 * ((k j : ℝ) * (((k j : ℝ)) ^ (-2 : ℝ) * R j ^ 4
        + ((k j : ℝ)) ^ (-3 : ℝ) * R j ^ 2 * L j ^ 2) ^ (3 / 4 : ℝ))
        + K0 * (R j / Real.sqrt (k j : ℝ)) := by
    intro j
    have h := hbd (m j) (k j) (P j) (hp j) (K j) (R j) (L j) K0 ψ hψ hψb (hk j)
      (hmean j) (hcov j) (hK j) (hps j) (hR0 j) (hPR j) (hPL j) (hHS j)
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := h
      _ = _ := by ring
  have ha : Tendsto (fun j => C * K0 * ((k j : ℝ) * (((k j : ℝ)) ^ (-2 : ℝ) * R j ^ 4
        + ((k j : ℝ)) ^ (-3 : ℝ) * R j ^ 2 * L j ^ 2) ^ (3 / 4 : ℝ))
        + K0 * (R j / Real.sqrt (k j : ℝ))) atTop (𝓝 0) := by
    have h := (hconv1.const_mul (C * K0)).add (hconv2.const_mul K0)
    rw [mul_zero, mul_zero, add_zero] at h
    exact h
  exact squeeze_zero_norm hbj ha

end RieszChaos.ProofsB
