module

public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxIntA
public import ChaosF.Section3.Proofs.CpCapB1

/-! # Part F, Section 3: the sources of the permanent test (FILE MxPermS, prefix `mxa_`)

`mxa_src_cd`: the family of sources `mx_Src` of the window (the reference path `X̄_j` continued after the stop
`σ_j`, its velocity `V̄_j`), with the `ChaosData` hypothesis needed for the continuity of the reference acceleration.
`mxa_prov`: the provision `C Lg |e| ≤ |v|` before the stop, near the particle. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The sources on `[0,t]` with the stops `σ j ∈ [0,t]`, with the `ChaosData` hypothesis which gives the
continuity of the reference acceleration `E f (t₀+u) (X̄_j u)` along the path. -/
lemma mxa_src_cd {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) (D : Block N)
    (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (t : ℝ) (ht : t ≤ D.tf) (σ : Fin N → ℝ) (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ t) (S : Finset (Fin N)) :
    mx_Src t S (S.image σ) (fun j u => mx_X D (σ j) j (max u 0)) (fun j u => (D.bar (max u 0) j).2)
      (fun j u => if u < σ j then (D.γ u j).2 else (D.bar u j).2)
      (fun j u => E f (D.t₀ + u) (D.bar u j).1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht'
    exact hσ j
  · intro j hj
    exact ⟨(mxi_Xc D hD hpad (σ j) (hσ j).1 ((hσ j).2.trans ht) j).mono (Icc_subset_Icc le_rfl ht),
      (mxi_Vc D hD hpad j).mono (Icc_subset_Icc le_rfl ht)⟩
  · intro j hj a b ha hab hb hdisj
    have hsa : σ j ∉ Ioo a b := fun h =>
      (Set.disjoint_left.mp hdisj h) (Finset.mem_coe.mpr (Finset.mem_image_of_mem σ hj))
    refine ⟨?_, ?_⟩
    · obtain ⟨X', hX'c, hX'd⟩ := mx_X_c1 D hD hpad (σ j) j ha hab (hb.trans ht) hsa
      have h1 : ContDiffOn ℝ 1 (mx_X D (σ j) j) (Icc a b) :=
        cp_cap_contDiffOn_of_deriv hab (fun u hu => hX'd u hu) hX'c
      refine h1.congr (fun u hu => ?_)
      show mx_X D (σ j) j (max u 0) = mx_X D (σ j) j u
      rw [max_eq_left (ha.trans hu.1)]
    · have hE := (cp_cap_E_path hf hD.range.1 hpad hD.start (mxi_bar1_c D hD hpad j)).mono
        (Icc_subset_Icc ha (hb.trans ht))
      have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).2) (Icc a b) :=
        cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_snd_hasDeriv D hD hpad j
          ⟨ha.trans hu.1, hu.2.trans (hb.trans ht)⟩).hasDerivWithinAt) hE
      refine h1.congr (fun u hu => ?_)
      show (D.bar (max u 0) j).2 = (D.bar u j).2
      rw [max_eq_left (ha.trans hu.1)]
  · intro j hj u hu hnot
    have hne : u ≠ σ j := fun h => hnot (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
    have hu' : u ∈ Ioo 0 D.tf := ⟨hu.1, hu.2.trans_le ht⟩
    have hev : (fun v => mx_X D (σ j) j (max v 0)) =ᶠ[𝓝 u] mx_X D (σ j) j := by
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]
    have hevV : (fun v => (D.bar (max v 0) j).2) =ᶠ[𝓝 u] (fun v => (D.bar v j).2) := by
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]
    constructor
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := ((mx_X_deriv D hD hpad (σ j) j).1 u hu' hlt).congr_of_eventuallyEq hev
        simp only [if_pos hlt]
        exact h
      · have h := ((mx_X_deriv D hD hpad (σ j) j).2 u hu' hgt).congr_of_eventuallyEq hev
        simp only [if_neg (not_lt.mpr hgt.le)]
        exact h
    · have h := (mx_bar_snd_hasDeriv D hD hpad j ⟨hu.1.le, hu.2.le.trans ht⟩).congr_of_eventuallyEq hevV
      exact h

/-- The exponent bound of the guards, uniform in the class: `guard ≤ 4 sc a` for one `a < Wr`. -/
lemma mxa_guard_exp : ∃ a : ℝ, a < eWr ∧ ∀ (κ : Cls) (N : ℕ), (1 : ℝ) ≤ N →
    0 ≤ S3.guard N κ ∧ S3.guard N κ ≤ 4 * sc a N := by
  refine ⟨max (max (eD EStar) (eD aStar)) eds, max_lt (max_lt mx_exps2.1 mx_exps2.2.1) mx_exps2.2.2.1,
    fun κ N hN1 => ?_⟩
  have hmono : ∀ a b : ℝ, a ≤ b → sc a N ≤ sc b N := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have hpos : 0 ≤ sc (max (max (eD EStar) (eD aStar)) eds) N := mx_sc_nonneg _ N
  have hA1 : eD EStar ≤ max (max (eD EStar) (eD aStar)) eds :=
    le_max_of_le_left (le_max_left _ _)
  have hA2 : eD aStar ≤ max (max (eD EStar) (eD aStar)) eds :=
    le_max_of_le_left (le_max_right _ _)
  have hA3 : eds ≤ max (max (eD EStar) (eD aStar)) eds := le_max_right _ _
  cases κ
  · have h1 := hmono _ _ hA1
    have h0 : 0 ≤ sc (eD EStar) N := mx_sc_nonneg _ N
    simp only [S3.guard]
    constructor <;> linarith
  · have h1 := hmono _ _ hA2
    have h0 : 0 ≤ sc (eD aStar) N := mx_sc_nonneg _ N
    simp only [S3.guard]
    constructor <;> linarith
  · have h1 := hmono _ _ hA3
    have h0 : 0 ≤ sc eds N := mx_sc_nonneg _ N
    simp only [S3.guard]
    constructor <;> linarith

/-- The provision `C Lg |e| ≤ |v|` for the velocity shift `e = X'_j - V_j` (before the stop, near the particle). -/
lemma mxa_prov (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ x : mx_Par N,
      mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      ∀ j ∈ x.J, ∀ u ∈ Ioo 0 x.t, ∀ i ∈ x.B u, ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) →
        C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
          ‖(if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u‖ ≤ ‖x.vr u i j‖ := by
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨a, ha, hga⟩ := mxa_guard_exp
  obtain ⟨Na, hNa⟩ := mx_logabs (4 * |C| * CL + 4) pL a eWr ha
  refine ⟨max (max Nh Na) 2, fun f N hN hN2 x hx => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNa' : Na ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hII := mxi_hh_facts N hN0 x.κ
  have hhpos : 0 < x.hh := hII.1
  have hA0' : 0 ≤ x.A0 := hII.2.1
  have hbb : 0 < x.bb := hII.2.2
  have hWp : 0 < sc eW N := mx_sc_pos eW N hN0
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hεpos : 0 < x.D.ε := block_eps_pos x.D hN2
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hLg' : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ CL * logScale N ^ pL :=
    hLg N hN2 x.hh x.D.ε hhpos hhb hεb hεpos
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hLp1 : 1 ≤ logScale N ^ pL := one_le_pow₀ hL1
  have hLgnn : 0 ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := by
    have : 0 ≤ Real.log (1 + 8 * x.hh / x.D.ε) :=
      Real.log_nonneg (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hhpos.le) hεpos.le])
    linarith
  intro j hj u hu i hi hxle
  by_cases hlt : u < x.σ j
  · have hu0 : (0 : ℝ) < u := hu.1
    have hsig : u ≤ x.σ j := hlt.le
    have hVj : x.V j u = (x.D.bar u j).2 := by
      unfold mx_Par.V; rw [max_eq_left hu0.le]
    have hcur := hx.cur u ⟨hu.1.le, hu.2⟩
    rw [hcur] at hi
    have hxr : x.xr u i j = (x.D.γ u i).1 - (x.D.γ u j).1 := by
      unfold mx_Par.xr mx_Par.X
      rw [max_eq_left hu0.le, mx_X_before x.D (x.σ j) j hsig]
    have hpw : x.pwv (x.vr u i j) ≤ 4 * x.hh := mx_pw_le_hh hhpos hA0' hbb hWp (x.vr u i j)
    have hhe : x.hh ≤ sc ehe N := by
      rw [show x.hh = sc (mx_ehh x.κ) N from mx_hh_eq N x.κ]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (mx_exps x.κ).2.2.1
    have hpw' : 2 * x.pwv (x.vr u i j) ≤ 10 * sc ehe N := by
      linarith [mx_sc_nonneg ehe N]
    have hxr_le : ‖(x.D.γ u i).1 - (x.D.γ u j).1‖ ≤ 10 * sc ehe N := by
      rw [← hxr]; linarith
    have henc := hx.enc j hj u ⟨hu.1.le, hu.2.le⟩ hlt i hi hxr_le
    have hdev := hx.vel j hj u ⟨hu.1.le, hu.2.le⟩ hsig
    have e1 : (x.D.γ u i).2 - (x.D.γ u j).2 = x.vr u i j - ((x.D.γ u j).2 - x.V j u) := by
      unfold mx_Par.vr; abel
    have e2 : ‖(x.D.γ u i).2 - (x.D.γ u j).2‖ ≤ ‖x.vr u i j‖ + ‖(x.D.γ u j).2 - x.V j u‖ := by
      rw [e1]; exact norm_sub_le _ _
    have e3 : ‖(x.D.γ u j).2 - x.V j u‖ ≤ S3.guard N x.κ := by
      rw [hVj]; exact hdev
    have hvr : sc eWr N - S3.guard N x.κ ≤ ‖x.vr u i j‖ := by linarith
    obtain ⟨hg0, hg⟩ := hga x.κ N hN1
    have hkey : |C| * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * S3.guard N x.κ + S3.guard N x.κ ≤ sc eWr N := by
      have h1 : |C| * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * S3.guard N x.κ ≤
          |C| * (CL * logScale N ^ pL) * (4 * sc a N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLg' (abs_nonneg C)) hg hg0
          (mul_nonneg (abs_nonneg C) (mul_nonneg hCL (pow_nonneg (by linarith) pL)))
      have h2 : S3.guard N x.κ ≤ 4 * sc a N * logScale N ^ pL :=
        hg.trans (le_mul_of_one_le_right (by linarith [mx_sc_nonneg a N]) hLp1)
      have h3 : |C| * (CL * logScale N ^ pL) * (4 * sc a N) + 4 * sc a N * logScale N ^ pL =
          (4 * |C| * CL + 4) * logScale N ^ pL * sc a N := by ring
      have h4 := hNa N hNa'
      linarith
    have hE : (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u =
        (x.D.γ u j).2 - x.V j u := by rw [if_pos hlt]
    rw [hE]
    have hA : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * ‖(x.D.γ u j).2 - x.V j u‖ ≤
        |C| * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * S3.guard N x.κ := by
      calc C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * ‖(x.D.γ u j).2 - x.V j u‖
          ≤ |C| * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * ‖(x.D.γ u j).2 - x.V j u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLgnn) (norm_nonneg _)
        _ ≤ |C| * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * S3.guard N x.κ :=
            mul_le_mul_of_nonneg_left e3 (mul_nonneg (abs_nonneg C) hLgnn)
    linarith
  · have hVj : x.V j u = (x.D.bar u j).2 := by
      unfold mx_Par.V; rw [max_eq_left hu.1.le]
    have hE : (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u = 0 := by
      rw [if_neg hlt, hVj, sub_self]
    rw [hE, norm_zero, mul_zero]
    exact norm_nonneg _

end ChaosF.Proofs
