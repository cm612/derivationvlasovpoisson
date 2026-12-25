module

public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxPermA3
public import ChaosF.Section3.Proofs.CpBalB

/-! # Part F, Section 3: the terms of the permanent balance (FILE MxPermA2, prefix `mxa_`)

The jump sum `mxa_J0`, the `∂_x`-integral `mxa_I1`, the `∂_v`-integral `mxa_I2` (reference acceleration), and
the exterior term `mxa_I5`, with their bounds `|·| ≤ C L^p Zz`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-! ### The pieces of the balance identity `mx_b3` for the test `gs` -/

/-- The endpoint and entry terms of `mx_b3` (the jump sum). -/
noncomputable def mxa_J0 (x : mx_Par N) (M : ℕ) : ℝ :=
  ∑ j ∈ x.J, ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.t),
    (mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ x.t i).1 - x.X j x.t)
        ((x.D.γ x.t i).2 - x.V j x.t)
      - mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ (x.H.entry x.D i) i).1 - x.X j (x.H.entry x.D i))
        ((x.D.γ (x.H.entry x.D i) i).2 - x.V j (x.H.entry x.D i)))

/-- The `∂_x`-integral of `mx_b3`. -/
noncomputable def mxa_I1 (x : mx_Par N) (M : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
    fderiv ℝ (fun y => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 y ((x.D.γ u i).2 - x.V j u))
      ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2))

/-- The `∂_v`-integral of `mx_b3` against the reference acceleration. -/
noncomputable def mxa_I2 (f : ℝ → Phase → ℝ) (x : mx_Par N) (M : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
    fderiv ℝ (fun v => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) v)
      ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)

/-- The exterior term of `mx_b3`. -/
noncomputable def mxa_I5 (ζ : ℝ → ℝ) (x : mx_Par N) (M : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u,
    Work.Ag (x.gP M) u (x.D.γ u i).1 (x.D.γ u i).2 (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)

/-! ### The bounds -/

/-- The endpoint bound (`ay:pos` with the counting sum). -/
lemma mxa_J0_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      |mxa_J0 x M| ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs0 M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ni, hNi⟩ := mxa_invW (2 * C * CL * |Cs|) (pL + ps)
  refine ⟨1, 0, max Nh Ni, zero_le_one, fun f N hN hN2 x hx hs => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans hN
  have hNi' : Ni ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  obtain ⟨hWp, hW1, hvs, hA0, hbb, hhpos, hε, hs2, hk0, hcard, htH, htpos, hbox⟩ :=
    mxa_std hN2 hx hhb
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hLp0 : 0 ≤ logScale N := by linarith
  set W := sc eW N with hWdef
  set L := logScale N with hLdef
  -- the pointwise bound at one time for one particle
  have hterm : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N,
      ∑ j ∈ x.J, |mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - x.V j u)|
        ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * (Cs * L ^ ps) := by
    intro u hu i
    have hq := hs u hu (x.D.γ u i) (hbox u hu i)
    have hterm1 : ∀ j ∈ x.J, |mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u)
        ((x.D.γ u i).2 - x.V j u)| ≤ C * CL * L ^ pL * x.s2 * W⁻¹ *
          (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
            x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := by
      intro j _
      have h1 := hC x.vs W x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u)
        ((x.D.γ u i).2 - x.V j u) hWp hW1 hvs hA0 hbb hhpos hε hs2
      rw [Real.norm_eq_abs] at h1
      have hLc : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ CL * L ^ pL := hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
      have hK : 0 ≤ C * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * W⁻¹ *
          (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then (1:ℝ) else 0) := by
        apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hs2) (mxa_gam_nonneg _ _ _ _))
          (inv_nonneg.mpr hWp.le))
        split_ifs <;> norm_num
      have hLK := mul_le_mul_of_nonneg_right hLc hK
      have hGI : (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
            x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) =
          x.Gam M ((x.D.γ u i).2 - x.V j u) * (if ‖(x.D.γ u i).1 - x.X j u‖ ≤
            2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then (1:ℝ) else 0) := by
        unfold mx_Par.pwv
        split_ifs <;> simp
      rw [hGI]
      calc _ ≤ C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * W⁻¹ *
            (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then (1:ℝ) else 0) := h1
        _ = (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (C * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * W⁻¹ *
            (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then (1:ℝ) else 0)) := by
              split_ifs <;> ring
        _ ≤ (CL * L ^ pL) * (C * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * W⁻¹ *
            (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then (1:ℝ) else 0)) := hLK
        _ = _ := by
          rw [show x.Gam M ((x.D.γ u i).2 - x.V j u) = mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) from rfl]
          split_ifs <;> ring
    calc ∑ j ∈ x.J, |mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - x.V j u)|
        ≤ ∑ j ∈ x.J, C * CL * L ^ pL * x.s2 * W⁻¹ *
            (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
              x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := Finset.sum_le_sum hterm1
      _ = C * CL * L ^ pL * x.s2 * W⁻¹ * ∑ j ∈ x.J, (if ‖(x.D.γ u i).1 - x.X j u‖ ≤
            2 * x.pwv ((x.D.γ u i).2 - x.V j u) then x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * (Cs * L ^ ps) := by
          apply mul_le_mul_of_nonneg_left hq
          have : 0 ≤ C * CL * L ^ pL * x.s2 * W⁻¹ := by
            apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hCL) (pow_nonneg hLp0 _)) hs2)
              (inv_nonneg.mpr hWp.le)
          exact this
  obtain ⟨Dt, hDt⟩ : ∃ Dt : ℝ, Dt = C * CL * |Cs| * L ^ (pL + ps) * x.s2 * W⁻¹ := ⟨_, rfl⟩
  have hDt0 : 0 ≤ Dt := by
    rw [hDt]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hCL) (abs_nonneg Cs))
      (pow_nonneg hLp0 _)) hs2) (inv_nonneg.mpr hWp.le)
  have hcmp : C * CL * L ^ pL * x.s2 * W⁻¹ * (Cs * L ^ ps) ≤ Dt := by
    have h0 : 0 ≤ C * CL * L ^ pL * x.s2 * W⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hCL) (pow_nonneg hLp0 _)) hs2)
        (inv_nonneg.mpr hWp.le)
    have h2 : Cs * L ^ ps ≤ |Cs| * L ^ ps := mul_le_mul_of_nonneg_right (le_abs_self Cs) (pow_nonneg hLp0 _)
    rw [hDt]
    calc C * CL * L ^ pL * x.s2 * W⁻¹ * (Cs * L ^ ps)
        ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * (|Cs| * L ^ ps) := mul_le_mul_of_nonneg_left h2 h0
      _ = C * CL * |Cs| * L ^ (pL + ps) * x.s2 * W⁻¹ := by rw [pow_add]; ring
  have hpt : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ∑ j ∈ x.J,
      |mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - x.V j u)| ≤ Dt :=
    fun u hu i => (hterm u hu i).trans hcmp
  have hpos : ∀ i, 0 ≤ x.H.entry x.D i := fun i =>
    ChaosF.Proofs.entry_nonneg x.D hx.ready.physical.range.1 x.H hx.hist.range i
  have hJ : |mxa_J0 x M| ≤ ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.t), 2 * Dt := by
    unfold mxa_J0
    rw [← hWdef]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => abs_sub _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_add_distrib]
    have ha := hpt x.t ⟨htpos.le, le_rfl⟩ i
    have hb := hpt (x.H.entry x.D i) ⟨hpos i, (Finset.mem_filter.1 hi).2⟩ i
    linarith
  have hc1 : ((x.A.filter (fun i => x.H.entry x.D i ≤ x.t)).card : ℝ) ≤ x.D.k :=
    ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (x.A.card : ℝ))).trans hcard
  have hfin : x.D.k * (2 * Dt) * x.hh ≤ x.D.k * sc eH N * x.s2 := by
    have hK : 2 * C * CL * |Cs| * L ^ (pL + ps) * W⁻¹ * x.hh ≤ sc eH N := hNi N hNi' hN2 x.κ
    have h1 := mul_le_mul_of_nonneg_left hK (mul_nonneg hk0 hs2)
    rw [hDt]
    calc x.D.k * (2 * (C * CL * |Cs| * L ^ (pL + ps) * x.s2 * W⁻¹)) * x.hh
        = (x.D.k * x.s2) * (2 * C * CL * |Cs| * L ^ (pL + ps) * W⁻¹ * x.hh) := by ring
      _ ≤ (x.D.k * x.s2) * sc eH N := h1
      _ = x.D.k * sc eH N * x.s2 := by ring
  have hfin' : x.D.k * (2 * Dt) ≤ x.D.k * sc eH N * x.s2 / x.hh := (le_div_iff₀ hhpos).2 hfin
  calc |mxa_J0 x M| ≤ ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.t), 2 * Dt := hJ
    _ = ((x.A.filter (fun i => x.H.entry x.D i ≤ x.t)).card : ℝ) * (2 * Dt) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x.D.k * (2 * Dt) := mul_le_mul_of_nonneg_right hc1 (by linarith)
    _ ≤ x.D.k * sc eH N * x.s2 / x.hh := hfin'
    _ = 1 * L ^ 0 * x.Zz := by unfold mx_Par.Zz; ring

/-- The `∂_v`-term: the acceleration is bounded by `CE`. -/
lemma mxa_I2_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      |mxa_I2 f x M| ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs1_apply M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ni, hNi⟩ := mxa_invW2 (2 * C * CL * |CE| * |Cs|) (pL + ps)
  refine ⟨1, 0, max Nh Ni, zero_le_one, fun f N hN hN2 x hx hs => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans hN
  have hNi' : Ni ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  obtain ⟨hWp, hW1, hvs, hA0, hbb, hhpos, hε, hs2, hk0, hcard, htH, htpos, hbox⟩ :=
    mxa_std hN2 hx hhb
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hLp0 : 0 ≤ logScale N := by linarith
  have hLc0 : 0 ≤ CL * logScale N ^ pL := mul_nonneg hCL (pow_nonneg hLp0 _)
  have hhne : x.hh ≠ 0 := hhpos.ne'
  set W := sc eW N with hWdef
  set L := logScale N with hLdef
  have hK : 2 * C * CL * |CE| * |Cs| * L ^ (pL + ps) * W⁻¹ * W⁻¹ * x.hh ≤ 1 :=
    hNi N hNi' hN2 x.κ
  have hZn : 0 ≤ x.D.k * sc eH N * x.s2 / x.hh :=
    div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg eH N)) hs2) hhpos.le
  have hKc : 0 ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ * |CE| :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hCL)
      (pow_nonneg hLp0 _)) hs2) (inv_nonneg.mpr hWp.le)) (inv_nonneg.mpr hWp.le)) (abs_nonneg _)
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ * |CE| * (|Cs| * L ^ ps) :=
    ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    exact mul_nonneg hKc (mul_nonneg (abs_nonneg _) (pow_nonneg hLp0 _))
  -- the pointwise bound of one source and one particle
  have hpt2 : ∀ u ∈ Icc 0 x.t, ∀ i j : Fin N,
      |fderiv ℝ (fun v => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) v)
          ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)|
        ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ * |CE| *
          (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
            x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := by
    intro u hu i j
    have h1 := hC x.vs W x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - x.V j u)
      (E f (x.D.t₀ + u) (x.D.bar u j).1) hWp hW1 hvs hA0 hbb hhpos hε hs2
    have hE : ‖E f (x.D.t₀ + u) (x.D.bar u j).1‖ ≤ |CE| :=
      (hx.acc_ref j u hu).trans (le_abs_self CE)
    have hLc : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ CL * L ^ pL :=
      hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
    have hP0 : 0 ≤ C * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * (W⁻¹) ^ 2 *
        (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then
          (1:ℝ) else 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hs2) (mxa_gam_nonneg _ _ _ _))
        (pow_nonneg (inv_nonneg.mpr hWp.le) 2)) (by split_ifs <;> norm_num)
    have key := mxa_mul3 hLc hP0 hE hLc0 (norm_nonneg _)
    have hGI : (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
        x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) =
        mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) *
          (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u)
            then (1:ℝ) else 0) := by
      unfold mx_Par.pwv mx_Par.Gam
      rw [← hWdef]
      split_ifs <;> simp
    rw [hGI]
    refine (h1.trans (le_of_eq ?_)).trans (key.trans (le_of_eq ?_))
    · ring
    · ring
  -- the sum over the sources and particles at one time
  have hgi : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N,
      |∑ j ∈ x.J.filter (fun j => u < x.t), fderiv ℝ
          (fun v => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u) v)
          ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)| ≤ Bd := by
    intro u hu i
    have hite : ∀ j, 0 ≤ (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
        x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := fun j => by
      split_ifs
      · exact mxa_gam_nonneg _ _ _ _
      · exact le_rfl
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hpt2 u hu i j).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg hKc (hite j)).trans ?_
    rw [← Finset.mul_sum, hBd]
    exact mul_le_mul_of_nonneg_left
      ((hs u hu (x.D.γ u i) (hbox u hu i)).trans (mul_le_mul_of_nonneg_right (le_abs_self Cs) (pow_nonneg hLp0 _)))
      hKc
  have hcardB : ∀ u, ((x.B u).card : ℝ) ≤ x.D.k := fun u =>
    ((by exact_mod_cast (Finset.card_filter_le x.A _) : ((x.B u).card : ℝ) ≤ (x.A.card : ℝ))).trans hcard
  unfold mxa_I2
  rw [← hWdef, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := x.D.k * Bd) (fun u hu => ?_)).trans ?_
  · rw [Set.uIoc_of_le htpos.le] at hu
    have hu' : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hgi u hu' i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcardB u) hBd0
  · rw [sub_zero, abs_of_pos htpos]
    have hB : x.D.k * Bd * x.t ≤ x.D.k * Bd * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left htH (mul_nonneg hk0 hBd0)
    have hE : x.D.k * Bd * (2 * sc eH N) = (x.D.k * sc eH N * x.s2 / x.hh) *
        (2 * C * CL * |CE| * |Cs| * L ^ (pL + ps) * W⁻¹ * W⁻¹ * x.hh) := by
      rw [hBd]
      field_simp
      ring
    calc x.D.k * Bd * x.t ≤ x.D.k * Bd * (2 * sc eH N) := hB
      _ = (x.D.k * sc eH N * x.s2 / x.hh) * (2 * C * CL * |CE| * |Cs| * L ^ (pL + ps) * W⁻¹ * W⁻¹ * x.hh) := hE
      _ ≤ (x.D.k * sc eH N * x.s2 / x.hh) * 1 := mul_le_mul_of_nonneg_left hK hZn
      _ = 1 * L ^ 0 * x.Zz := by unfold mx_Par.Zz; ring

/-- The exterior term: `hx.ext` and the velocity derivative bound. -/
lemma mxa_I5_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      |mxa_I5 ζ x M| ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs1_apply M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ni, hNi⟩ := mxa_invW2 (C * CL * |Cs| * |C₀|) (pL + ps)
  refine ⟨1, 0, max Nh Ni, zero_le_one, fun f N hN hN2 x hx hs => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans hN
  have hNi' : Ni ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  obtain ⟨hWp, hW1, hvs, hA0, hbb, hhpos, hε, hs2, hk0, hcard, htH, htpos, hbox⟩ :=
    mxa_std hN2 hx hhb
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hLp0 : 0 ≤ logScale N := by linarith
  have hLc0 : 0 ≤ CL * logScale N ^ pL := mul_nonneg hCL (pow_nonneg hLp0 _)
  set W := sc eW N with hWdef
  set L := logScale N with hLdef
  have hK5 : C * CL * |Cs| * |C₀| * L ^ (pL + ps) * W⁻¹ * W⁻¹ * x.hh ≤ 1 :=
    hNi N hNi' hN2 x.κ
  have hZn : 0 ≤ x.D.k * sc eH N * x.s2 / x.hh :=
    div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg eH N)) hs2) hhpos.le
  have hKc : 0 ≤ C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hCL)
      (pow_nonneg hLp0 _)) hs2) (inv_nonneg.mpr hWp.le)) (inv_nonneg.mpr hWp.le)
  obtain ⟨KI, hKI⟩ : ∃ KI : ℝ, KI = C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ * (|Cs| * L ^ ps) :=
    ⟨_, rfl⟩
  have hKI0 : 0 ≤ KI := by
    rw [hKI]
    exact mul_nonneg hKc (mul_nonneg (abs_nonneg _) (pow_nonneg hLp0 _))
  have hkc := mx_gs_contDiff x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 hWp hW1 hvs hA0 hbb hhpos hε
  have hdiff : Differentiable ℝ (fun z : Phase => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) :=
    hkc.differentiable (by simp)
  -- the velocity derivative of the permanent test at one source and one particle
  have hgi5 : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N,
      |Work.Ag (x.gP M) u (x.D.γ u i).1 (x.D.γ u i).2 (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)| ≤
        KI * ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
    intro u hu i
    have hite : ∀ j, 0 ≤ (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
        x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) := fun j => by
      split_ifs
      · exact mxa_gam_nonneg _ _ _ _
      · exact le_rfl
    have hpt5 : ∀ j : Fin N,
        |fderiv ℝ (fun z : Phase => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)
            ((x.D.γ u i).1 - x.X j u, (x.D.γ u i).2 - x.V j u)
            (0, Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)| ≤
          C * CL * L ^ pL * x.s2 * W⁻¹ * W⁻¹ * (if ‖(x.D.γ u i).1 - x.X j u‖ ≤
            2 * x.pwv ((x.D.γ u i).2 - x.V j u) then x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) *
            ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
      intro j
      have e := mx_fd_snd hdiff ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - x.V j u)
        (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)
      rw [← e]
      have h1 := hC x.vs W x.hh x.A0 x.bb x.D.ε x.s2 ((x.D.γ u i).1 - x.X j u)
        ((x.D.γ u i).2 - x.V j u) (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)
        hWp hW1 hvs hA0 hbb hhpos hε hs2
      have hLc : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ CL * L ^ pL :=
        hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
      have hP0 : 0 ≤ C * x.s2 * mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) * (W⁻¹) ^ 2 *
          (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u) then
            (1:ℝ) else 0) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hs2) (mxa_gam_nonneg _ _ _ _))
          (pow_nonneg (inv_nonneg.mpr hWp.le) 2)) (by split_ifs <;> norm_num)
      have key := mxa_mul3 hLc hP0 (le_refl ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖) hLc0
        (norm_nonneg _)
      have hGI : (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
          x.Gam M ((x.D.γ u i).2 - x.V j u) else 0) =
          mx_Gam x.vs W M ((x.D.γ u i).2 - x.V j u) *
            (if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W ((x.D.γ u i).2 - x.V j u)
              then (1:ℝ) else 0) := by
        unfold mx_Par.pwv mx_Par.Gam
        rw [← hWdef]
        split_ifs <;> simp
      rw [hGI]
      refine (h1.trans (le_of_eq ?_)).trans (key.trans (le_of_eq ?_))
      · ring
      · ring
    unfold mx_Par.gP
    rw [← hWdef, mx_fam_Ag x.J _ hkc (fun _ => x.t) x.X x.V]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hpt5 j).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg (mul_nonneg hKc (hite j)) (norm_nonneg _)).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hKI]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((hs u hu (x.D.γ u i) (hbox u hu i)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self Cs) (pow_nonneg hLp0 _))) hKc)
      (norm_nonneg _)
  have hI5 : ∀ u ∈ Icc 0 x.t, ‖∑ i ∈ x.B u, Work.Ag (x.gP M) u (x.D.γ u i).1 (x.D.γ u i).2
      (Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
        KI * ∑ i ∈ x.B u, ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hgi5 u hu i
  unfold mxa_I5
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le htpos.le
    (Filter.Eventually.of_forall fun u hu => ?_) ((mxa_acc_int hx).const_mul KI)).trans ?_
  · exact hI5 u ⟨hu.1.le, hu.2⟩
  · rw [intervalIntegral.integral_const_mul]
    calc KI * ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖
        ≤ KI * (|C₀| * x.D.k * sc eH N) :=
          mul_le_mul_of_nonneg_left (hx.ext.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) hk0)
              (mx_sc_nonneg eH N))) hKI0
      _ = (x.D.k * sc eH N * x.s2 / x.hh) * (C * CL * |Cs| * |C₀| * L ^ (pL + ps) * W⁻¹ * W⁻¹ * x.hh) := by
          rw [hKI]
          field_simp
          ring
      _ ≤ (x.D.k * sc eH N * x.s2 / x.hh) * 1 := mul_le_mul_of_nonneg_left hK5 hZn
      _ = 1 * L ^ 0 * x.Zz := by unfold mx_Par.Zz; ring

end ChaosF.Proofs
