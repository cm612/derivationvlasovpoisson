module

public import ChaosF.Section3.Proofs.MxAddA2
public import ChaosF.Section3.Proofs.MxPermA2

/-! # Part F, Section 3: the additional test, the bounds of the balance (FILE MxAddA3, prefix `mxd7_`)

The `∂_v`-term (`mxd7_I2_bound`), the exterior term (`mxd7_I5_bound`) and the lower bound of the `∂_x`-term
(`mxd7_I1_lower`) of the balance `mx_b3` for the test `mxe_gE`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

set_option maxHeartbeats 600000 in
/-- The `∂_v`-term of the balance for the additional test, with the sources up to their first marking. -/
lemma mxd7_I2_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      |∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
        fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
          (E f (x.D.t₀ + u) (x.D.bar u j).1)| ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨Cb, hCb0, hab⟩ := mxd7_fd_abs M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ns, hsc⟩ := mxd7_scales
  refine ⟨2 * Cb * CL * |CE| * max Cs 0, pL + ps, max Nh Ns,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCb0) hCL) (abs_nonneg _))
      (le_max_right _ _), fun f N hN hN2 x hx hcount => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans hN
  have hNs : Ns ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hhpos, hA0, hbb0, hε, hs2, hWp, hW1, hWr, hWWr, hvs⟩ := mxd7_facts x hN2 hx
  obtain ⟨-, -, -, -, -, -, -, -, hk0, hcard, htsc, htpos, -⟩ := mxa_std hN2 hx (hhle N hNh hN2 x.κ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hLg' := hLg N hN2 x.hh x.D.ε hhpos (hhle N hNh hN2 x.κ) hεb hε
  have hsc2 : x.hh ≤ sc eWr N ^ 2 := (hsc N hNs x.κ).2.1
  have hWrinv : (sc eWr N ^ 2)⁻¹ ≤ x.hh⁻¹ := inv_anti₀ hhpos hsc2
  have hhne : x.hh ≠ 0 := hhpos.ne'
  have hG : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => mxd7_gam0 x.vs (sc eW N) M v
  have hLog := mxd7_L0 x.hh x.D.ε hhpos hε
  have hK1 : 0 ≤ Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hLog) hs2) (inv_nonneg.2 (sq_nonneg _))
  have hM0L : 0 ≤ max Cs 0 * logScale N ^ ps := mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _)
  have hKc0 : 0 ≤ Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE| :=
    mul_nonneg hK1 (abs_nonneg _)
  -- the velocity derivative of one source, in any direction
  have hfdw : ∀ (u : ℝ) (i j : Fin N) (w : Pos),
      ‖fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u) w‖ ≤
        Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * mxd7_ann x M u i j * ‖w‖ := by
    intro u i j w
    have h := hab x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u)
      ((x.D.γ u i).2 - x.V j u) w hWp hWr hWWr hW1 hvs hA0 hbb0 hhpos hε hs2
    have hann : (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb (sc eW N) ((x.D.γ u i).2 - x.V j u)
        then mx_Gam x.vs (sc eW N) M ((x.D.γ u i).2 - x.V j u) else 0) = mxd7_ann x M u i j := rfl
    rw [hann] at h
    exact h
  -- the sum over the sources of one particle
  have hinner : ∀ u ∈ Icc 0 x.t, ∀ i ∈ x.B u,
      ‖∑ j ∈ x.J.filter (fun j => u < x.tau j), fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v))
        ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)‖ ≤
        Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE| * (max Cs 0 * logScale N ^ ps) := by
    intro u hu i _
    have hc := mxd7_count hx hN2 M Cs ps hcount hu i
    calc _ ≤ ∑ j ∈ x.J.filter (fun j => u < x.tau j), ‖fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v))
          ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ x.J.filter (fun j => u < x.tau j),
          Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * mxd7_ann x M u i j * |CE| :=
          Finset.sum_le_sum fun j _ => (hfdw u i j _).trans (mul_le_mul_of_nonneg_left
            ((hx.acc_ref j u hu).trans (le_abs_self _)) (mul_nonneg hK1 (mxd7_ann_nonneg x M u i j hG)))
      _ ≤ ∑ j ∈ x.J, Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * mxd7_ann x M u i j * |CE| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg (mul_nonneg hK1 (mxd7_ann_nonneg x M u i j hG)) (abs_nonneg _)
      _ = (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
            ∑ j ∈ x.J, mxd7_ann x M u i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hKc0
  -- the bound of the integrand at each point
  have hpt : ∀ u ∈ Icc 0 x.t, ‖∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
      fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
        (E f (x.D.t₀ + u) (x.D.bar u j).1)‖ ≤
      x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
        (max Cs 0 * logScale N ^ ps)) := by
    intro u hu
    have hBA : (x.B u).card ≤ x.A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcB : ((x.B u).card : ℝ) ≤ x.D.k := le_trans (Nat.cast_le.2 hBA) hcard
    calc _ ≤ ∑ i ∈ x.B u, ‖∑ j ∈ x.J.filter (fun j => u < x.tau j),
          fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
            (E f (x.D.t₀ + u) (x.D.bar u j).1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ x.B u, ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
            (max Cs 0 * logScale N ^ ps)) := Finset.sum_le_sum fun i hi => hinner u hu i hi
      _ = ((x.B u).card : ℝ) * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
            (max Cs 0 * logScale N ^ ps)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
            (max Cs 0 * logScale N ^ ps)) := mul_le_mul_of_nonneg_right hcB (mul_nonneg hKc0 hM0L)
  -- the integral over `[0, t]`
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x.t)
    (C := x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
        (max Cs 0 * logScale N ^ ps)))
    (f := fun u => ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
      fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
        (E f (x.D.t₀ + u) (x.D.bar u j).1))
    (fun u hu => by
      rw [Set.uIoc_of_le hx.tpos.le] at hu
      exact hpt u ⟨hu.1.le, hu.2⟩)
  have hI' : |∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
      fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
        (E f (x.D.t₀ + u) (x.D.bar u j).1)| ≤
      x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
        (max Cs 0 * logScale N ^ ps)) * x.t := by
    have h := hI
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx.tpos] at h
    exact h
  -- the constants
  have hK1le : Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ ≤
      Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹ := by
    have A1 : Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) ≤ Cb * (CL * logScale N ^ pL) :=
      mul_le_mul_of_nonneg_left hLg' hCb0
    have A2 := mul_le_mul_of_nonneg_right A1 hs2
    exact mul_le_mul A2 hWrinv (inv_nonneg.2 (sq_nonneg _))
      (mul_nonneg (mul_nonneg hCb0 (mul_nonneg hCL (pow_nonneg hL0 _))) hs2)
  have hs1 : x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
      (max Cs 0 * logScale N ^ ps)) ≤
      x.D.k * ((Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹ * |CE|) * (max Cs 0 * logScale N ^ ps)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1le (abs_nonneg _)) hM0L) hk0
  have hs2' := mul_le_mul_of_nonneg_right hs1 (mul_nonneg zero_le_two (mx_sc_nonneg eH N))
  have eq : x.D.k * ((Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹ * |CE|) * (max Cs 0 * logScale N ^ ps)) *
      (2 * sc eH N) = 2 * Cb * CL * |CE| * max Cs 0 * logScale N ^ (pL + ps) * x.Zz := by
    unfold mx_Par.Zz
    rw [pow_add]
    field_simp
  have hfinal := hs2'.trans (le_of_eq eq)
  calc _ ≤ x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
        (max Cs 0 * logScale N ^ ps)) * x.t := hI'
    _ ≤ x.D.k * ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * |CE|) *
        (max Cs 0 * logScale N ^ ps)) * (2 * sc eH N) :=
          mul_le_mul_of_nonneg_left htsc (mul_nonneg hk0 (mul_nonneg hKc0 hM0L))
    _ ≤ _ := hfinal

set_option maxHeartbeats 600000 in
/-- The exterior term of the balance for the additional test. -/
lemma mxd7_I5_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      |∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u,
        Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2 (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)|
        ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨Cb, hCb0, hab⟩ := mxd7_fd_abs M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ns, hsc⟩ := mxd7_scales
  refine ⟨Cb * CL * |C₀| * max Cs 0, pL + ps, max Nh Ns,
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hCL) (abs_nonneg _)) (le_max_right _ _),
    fun f N hN hN2 x hx hcount => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans hN
  have hNs : Ns ≤ N := (le_max_right _ _).trans hN
  have hz := hx.zeta
  subst hz
  obtain ⟨hhpos, hA0, hbb0, hε, hs2, hWp, hW1, hWr, hWWr, hvs⟩ := mxd7_facts x hN2 hx
  obtain ⟨-, -, -, -, -, -, -, -, hk0, hcard, htsc, htpos, -⟩ := mxa_std hN2 hx (hhle N hNh hN2 x.κ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hLg' := hLg N hN2 x.hh x.D.ε hhpos (hhle N hNh hN2 x.κ) hεb hε
  have hsc2 : x.hh ≤ sc eWr N ^ 2 := (hsc N hNs x.κ).2.1
  have hWrinv : (sc eWr N ^ 2)⁻¹ ≤ x.hh⁻¹ := inv_anti₀ hhpos hsc2
  have hhne : x.hh ≠ 0 := hhpos.ne'
  have hG : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => mxd7_gam0 x.vs (sc eW N) M v
  have hLog := mxd7_L0 x.hh x.D.ε hhpos hε
  have hK1 : 0 ≤ Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hLog) hs2) (inv_nonneg.2 (sq_nonneg _))
  have hM0L : 0 ≤ max Cs 0 * logScale N ^ ps := mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _)
  have hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_gk x M) :=
    mx_ge_contDiff x.vs (sc eW N) (sc eWr N) M x.hh x.A0 x.bb x.D.ε x.s2 hWp hWr hW1 hvs hA0 hbb0 hhpos hε
  have hdiff : Differentiable ℝ (mxe_gk x M) := hk.differentiable (by simp)
  -- the exterior acceleration of one particle, as a sum over the sources
  have hAg : ∀ (u : ℝ) (i : Fin N), Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
      (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i) = ∑ j ∈ x.J.filter (fun j => u < x.tau j),
        fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
          (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i) := by
    intro u i
    unfold mxe_gE
    rw [mx_fam_Ag x.J (mxe_gk x M) hk x.tau x.X x.V u _ _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mx_fd_snd hdiff]
  -- the velocity derivative of one source, in any direction
  have hfdw : ∀ (u : ℝ) (i j : Fin N) (w : Pos),
      ‖fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u) w‖ ≤
        Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ * mxd7_ann x M u i j * ‖w‖ := by
    intro u i j w
    have h := hab x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u)
      ((x.D.γ u i).2 - x.V j u) w hWp hWr hWWr hW1 hvs hA0 hbb0 hhpos hε hs2
    have hann : (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb (sc eW N) ((x.D.γ u i).2 - x.V j u)
        then mx_Gam x.vs (sc eW N) M ((x.D.γ u i).2 - x.V j u) else 0) = mxd7_ann x M u i j := rfl
    rw [hann] at h
    exact h
  -- the bound of one particle's exterior acceleration
  have hterm : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ‖Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
      (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
      (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) * (max Cs 0 * logScale N ^ ps) *
        ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
    intro u hu i
    rw [hAg u i]
    calc _ ≤ ∑ j ∈ x.J.filter (fun j => u < x.tau j),
          ‖fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
            (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ x.J.filter (fun j => u < x.tau j), Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 *
          (sc eWr N ^ 2)⁻¹ * mxd7_ann x M u i j * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
          Finset.sum_le_sum fun j _ => hfdw u i j _
      _ ≤ ∑ j ∈ x.J, Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ *
          mxd7_ann x M u i j * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg (mul_nonneg hK1 (mxd7_ann_nonneg x M u i j hG)) (norm_nonneg _)
      _ = (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
            (∑ j ∈ x.J, mxd7_ann x M u i j) * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
            (max Cs 0 * logScale N ^ ps) * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mxd7_count hx hN2 M Cs ps hcount hu i) hK1) (norm_nonneg _)
  -- the sum over the particles
  have hsumi : ∀ u ∈ Icc 0 x.t, ‖∑ i ∈ x.B u, Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
      (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
      ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) * (max Cs 0 * logScale N ^ ps)) *
        ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
    intro u hu
    calc _ ≤ ∑ i ∈ x.B u, ‖Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
          (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ x.B u, ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
            (max Cs 0 * logScale N ^ ps)) * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
          Finset.sum_le_sum fun i _ => hterm u hu i
      _ = _ := by rw [Finset.mul_sum]
  -- the integral
  have hint : ‖∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
      (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
      ∫ u in (0 : ℝ)..x.t, ((Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
        (max Cs 0 * logScale N ^ ps)) * ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
    intervalIntegral.norm_integral_le_of_norm_le hx.tpos.le
      (Filter.Eventually.of_forall fun u (hu : u ∈ Ioc 0 x.t) => hsumi u ⟨hu.1.le, hu.2⟩)
      ((mxa_acc_int hx).const_mul _)
  rw [intervalIntegral.integral_const_mul] at hint
  have hext := hx.ext
  have hC₀ : C₀ * x.D.k * sc eH N ≤ |C₀| * (x.D.k * sc eH N) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hk0 (mx_sc_nonneg eH N))
  have hcnn : 0 ≤ (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
      (max Cs 0 * logScale N ^ ps) := mul_nonneg hK1 hM0L
  have hbig := mul_le_mul_of_nonneg_left (hext.trans hC₀) hcnn
  -- the constants
  have hK1le : Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹ ≤
      Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹ := by
    have A1 : Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) ≤ Cb * (CL * logScale N ^ pL) :=
      mul_le_mul_of_nonneg_left hLg' hCb0
    have A2 := mul_le_mul_of_nonneg_right A1 hs2
    exact mul_le_mul A2 hWrinv (inv_nonneg.2 (sq_nonneg _))
      (mul_nonneg (mul_nonneg hCb0 (mul_nonneg hCL (pow_nonneg hL0 _))) hs2)
  have s1 : (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (sc eWr N ^ 2)⁻¹) *
      (max Cs 0 * logScale N ^ ps) ≤
      (Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹) * (max Cs 0 * logScale N ^ ps) :=
    mul_le_mul_of_nonneg_right hK1le hM0L
  have s2' := mul_le_mul_of_nonneg_right s1
    (mul_nonneg (abs_nonneg C₀) (mul_nonneg hk0 (mx_sc_nonneg eH N)))
  have eq : (Cb * (CL * logScale N ^ pL) * x.s2 * x.hh⁻¹) * (max Cs 0 * logScale N ^ ps) *
      (|C₀| * (x.D.k * sc eH N)) = Cb * CL * |C₀| * max Cs 0 * logScale N ^ (pL + ps) * x.Zz := by
    unfold mx_Par.Zz
    rw [pow_add]
    field_simp
  have hfinal := s2'.trans (le_of_eq eq)
  calc _ = ‖∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2
          (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := hint
    _ ≤ _ := hbig
    _ ≤ _ := hfinal

/-- Integrability of a sum over the sources, weighted by the current particles. -/
lemma mxd7_Sm_int {N : ℕ} (x : mx_Par N) (q : ℝ → Fin N → Fin N → ℝ)
    (hq : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, q u i j) volume 0 x.t) :
    IntervalIntegrable (fun u => x.Sm q u) volume 0 x.t := by
  have e : (fun u => x.Sm q u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, q u i j := by
    funext u
    unfold mx_Par.Sm
    exact Finset.sum_comm
  rw [e]
  have := IntervalIntegrable.sum (f := fun j u => ∑ i ∈ x.B u, q u i j) x.J (fun j hj => hq j hj)
  convert this using 1
  funext u
  simp [Finset.sum_apply]

/-- The lower bound of the `∂_x`-term of the balance, from the pointwise bound. -/
lemma mxd7_I1_lower {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hN2 : 2 ≤ N) (x : mx_Par N) (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (M : ℕ) (Cs : ℝ) (ps : ℕ)
    (c₁ C : ℝ) (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hpt : mxd7_PtStmt c₁ C) (hhb : x.hh ≤ 1)
    (hbb : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb)
    (hprov : ∀ j ∈ x.J, ∀ u ∈ Ioo 0 x.t, ∀ i ∈ x.B u, ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) →
        C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
          ‖(if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u‖ ≤ ‖x.vr u i j‖)
    (hcount : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps)
    (hqe : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qe M u i j) volume 0 x.t)
    (hI : IntervalIntegrable (fun u => ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
        fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
          ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2))) volume 0 x.t) :
    c₁ * x.Qe M - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (x.D.k * (max Cs 0 * logScale N ^ ps)) * x.t ≤
      ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
        fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
          ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) := by
  obtain ⟨hhpos, hA0, hbb0, hε, hs2, hW, hW1, hWr, hWW, hvs⟩ := mxd7_facts x hN2 hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hcardA, -, htpos, -⟩ := mxa_std hN2 hx hhb
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hLog : 0 ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := mxd7_L0 x.hh x.D.ε hhpos hε
  have hG : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => mxd7_gam0 x.vs (sc eW N) M v
  have hκ0 : 0 ≤ C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) :=
    mul_nonneg (mul_nonneg hC hLog) (div_nonneg hs2 (by linarith))
  have hM0L : 0 ≤ max Cs 0 * logScale N ^ ps := mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _)
  have hpw : ∀ v : Pos, ‖v‖ ≤ 2 * sc eW N → 2 * x.hh ≤ mx_pw x.hh x.A0 x.bb (sc eW N) v :=
    fun v hv => mx_pw_ge_two x.hh x.A0 x.bb (sc eW N) v hhpos hA0 hbb0 hW hW1 hbb (hv.trans (by linarith))
  -- the pointwise bound for one particle, summed over the sources
  have hpart : ∀ u ∈ Ioo 0 x.t, ∀ i ∈ x.B u,
      c₁ * (∑ j ∈ x.J, x.qe M u i j) - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (∑ j ∈ x.J, mxd7_ann x M u i j) ≤
      ∑ j ∈ x.J.filter (fun j => u < x.tau j), fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u))
        ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) := by
    intro u hu i hi
    have e : c₁ * (∑ j ∈ x.J, x.qe M u i j) - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (∑ j ∈ x.J, mxd7_ann x M u i j) = ∑ j ∈ x.J, (c₁ * x.qe M u i j -
          C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) * mxd7_ann x M u i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [e, Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hτ : u < x.tau j
    · rw [if_pos hτ]
      have e1 : x.qe M u i j = x.s2 * mx_Fe x.vs (sc eW N) (sc eWr N) M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 /
          (x.D.ε + ‖x.xr u i j‖) * (if ‖x.xr u i j‖ ≤ mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u i j) then 1 else 0) := by
        unfold mx_Par.qe
        rw [if_pos hτ] <;> rfl
      have e2 : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) * mxd7_ann x M u i j =
          C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 * mx_Gam x.vs (sc eW N) M (x.vr u i j) / (2 * x.hh)) *
            (if ‖x.xr u i j‖ ≤ 2 * mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u i j) then 1 else 0) := by
        unfold mxd7_ann mx_Par.xr mx_Par.vr mx_Par.pwv mx_Par.Gam
        split_ifs <;> ring
      have hp := hpt M x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u i j) (x.vr u i j)
        ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u) hW hW1 hWr hWW hvs hA0 hbb0 hhpos
        hε hs2 hpw (hprov j hj u hu i hi)
      have hdir : x.vr u i j - ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u) =
          (x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) := by
        unfold mx_Par.vr
        abel
      rw [hdir] at hp
      rw [e1, e2]
      exact hp
    · rw [if_neg hτ]
      have e0 : x.qe M u i j = 0 := by
        unfold mx_Par.qe
        rw [if_neg hτ]
      have hnn := mul_nonneg hκ0 (mxd7_ann_nonneg x M u i j hG)
      rw [e0]
      linarith
  have hcB : ∀ u : ℝ, ((x.B u).card : ℝ) ≤ x.D.k := fun u =>
    le_trans (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))) hcardA
  have hlow : ∀ u ∈ Ioo 0 x.t, c₁ * x.Sm (x.qe M) u - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
      (x.s2 / (2 * x.hh)) * (x.D.k * (max Cs 0 * logScale N ^ ps)) ≤
      ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
        fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
          ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) := by
    intro u hu
    have hu' : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2.le⟩
    have hcnt : ∑ i ∈ x.B u, ∑ j ∈ x.J, mxd7_ann x M u i j ≤ x.D.k * (max Cs 0 * logScale N ^ ps) := by
      calc ∑ i ∈ x.B u, ∑ j ∈ x.J, mxd7_ann x M u i j
          ≤ ∑ i ∈ x.B u, (max Cs 0 * logScale N ^ ps) :=
            Finset.sum_le_sum fun i _ => mxd7_count hx hN2 M Cs ps hcount hu' i
        _ = ((x.B u).card : ℝ) * (max Cs 0 * logScale N ^ ps) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x.D.k * (max Cs 0 * logScale N ^ ps) := mul_le_mul_of_nonneg_right (hcB u) hM0L
    have h1 : ∑ i ∈ x.B u, (c₁ * (∑ j ∈ x.J, x.qe M u i j) - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
        (x.s2 / (2 * x.hh)) * (∑ j ∈ x.J, mxd7_ann x M u i j)) ≤
        ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
          fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
            ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) :=
      Finset.sum_le_sum fun i hi => hpart u hu i hi
    have h2 : ∑ i ∈ x.B u, (c₁ * (∑ j ∈ x.J, x.qe M u i j) - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
        (x.s2 / (2 * x.hh)) * (∑ j ∈ x.J, mxd7_ann x M u i j)) =
        c₁ * x.Sm (x.qe M) u - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
          (∑ i ∈ x.B u, ∑ j ∈ x.J, mxd7_ann x M u i j) := by
      unfold mx_Par.Sm
      simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    have h3 : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (∑ i ∈ x.B u, ∑ j ∈ x.J, mxd7_ann x M u i j) ≤
        C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
          (x.D.k * (max Cs 0 * logScale N ^ ps)) := mul_le_mul_of_nonneg_left hcnt hκ0
    linarith
  have hf : IntervalIntegrable (fun u => c₁ * x.Sm (x.qe M) u - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
      (x.s2 / (2 * x.hh)) * (x.D.k * (max Cs 0 * logScale N ^ ps))) volume 0 x.t :=
    ((mxd7_Sm_int x (x.qe M) hqe).const_mul c₁).sub intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo htpos.le hf hI (fun u hu => hlow u hu)
  have e2 : ∫ u in (0 : ℝ)..x.t, (c₁ * x.Sm (x.qe M) u - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
      (x.s2 / (2 * x.hh)) * (x.D.k * (max Cs 0 * logScale N ^ ps))) =
      c₁ * x.Qe M - C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (x.D.k * (max Cs 0 * logScale N ^ ps)) * x.t := by
    unfold mx_Par.Qe
    rw [intervalIntegral.integral_sub ((mxd7_Sm_int x (x.qe M) hqe).const_mul c₁) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith [hmono, e2]
