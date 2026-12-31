module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrD

/-! # zsp_11_err, part E: the triple term `m2` and the measurability of the weight `h`

`m2 z z' z'' = ⟪beG Q z z', K(z - z'') - E(z)⟫`. Integrate `z''` first with the row bound, which
is uniform in `z`; the remaining pair integral of `h` is `O(N^(-2))` by `zsp11e_hh` with `κ = 1`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}

theorem zsp11e_h_meas {G : Phase → ℝ} (hG : Measurable G) (N : ℕ) :
    Measurable (fun p : Phase × Phase => zsp11e_h G N p.1 p.2) := by
  unfold zsp11e_h
  have h1 : Measurable (fun p : Phase × Phase =>
      if G p.1 < 2 * (N : ℝ) ^ (-(8 : ℝ)) then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (hG.comp measurable_fst) measurable_const)
      measurable_const measurable_const
  have h2 : Measurable (fun p : Phase × Phase =>
      if G p.2 < 2 * (N : ℝ) ^ (-(8 : ℝ)) then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (hG.comp measurable_snd) measurable_const)
      measurable_const measurable_const
  have h3 : Measurable (fun p : Phase × Phase => G p.1 ^ (-(1 / 64 : ℝ))) :=
    (hG.comp measurable_fst).pow_const _
  have h4 : Measurable (fun p : Phase × Phase => G p.2 ^ (-(1 / 64 : ℝ))) :=
    (hG.comp measurable_snd).pow_const _
  exact (((h1.add h2).add measurable_const).mul h3).mul h4

theorem zsp11e_h_pointwise_eq (G : Phase → ℝ) (N : ℕ) (z z' : Phase) (W : ℝ) (hW : 0 ≤ W)
    (hG : ∀ z, 0 ≤ G z) :
    ENNReal.ofReal (W * zsp11e_h G N z z') =
      ENNReal.ofReal W * (ENNReal.ofReal (if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
            G z ^ (-(1 / 64 : ℝ)) else 0) * ENNReal.ofReal (G z' ^ (-(1 / 64 : ℝ)))
        + ENNReal.ofReal (G z ^ (-(1 / 64 : ℝ))) * ENNReal.ofReal (if G z' <
            2 * (N : ℝ) ^ (-(8 : ℝ)) then G z' ^ (-(1 / 64 : ℝ)) else 0)
        + ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (G z ^ (-(1 / 64 : ℝ))) * ENNReal.ofReal (G z' ^ (-(1 / 64 : ℝ))))) := by
  have hva : 0 ≤ (if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z ^ (-(1 / 64 : ℝ)) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (hG z) _
    · exact le_rfl
  have hvb : 0 ≤ (if G z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z' ^ (-(1 / 64 : ℝ)) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (hG z') _
    · exact le_rfl
  have hexp := zsp11e_ofReal_expand hva (Real.rpow_nonneg (hG z') (-(1 / 64 : ℝ)))
    (Real.rpow_nonneg (hG z) (-(1 / 64 : ℝ))) hvb
    (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ))) zero_le_one hW
  simp only [mul_one, ENNReal.ofReal_one] at hexp
  rw [zsp11e_h_split G N z z']
  exact hexp

/-- The triple term of `beErr`: `⟪beG Q z z', K(z - z'') - E(z)⟫`. -/
noncomputable def zsp11e_m2 (α : ℝ) (E : Pos → Pos) (Q : Phase → Phase → ℝ) (z z' z'' : Phase) :
    ℝ :=
  inner ℝ (beG Q z z') (RieszChaos.rieszKernel α (z.1 - z''.1) - E z.1)

/-- **The triple term `m2`.** -/
theorem zsp11e_m2_bound (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ I, ∀ (Q : Phase → Phase → ℝ) (W : ℝ), 0 ≤ W →
      ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z', |Q z z'| ≤ W * zsp11e_h (F N s) N z z' ∧
        ‖beG Q z z'‖ ≤ W * zsp11e_h (F N s) N z z') →
      Integrable (fun q : Phase × (Phase × Phase) =>
          zsp11e_m2 α (rieszField α (F N) s) Q q.1 q.2.1 q.2.2)
        ((vlasovMeasure (F N) s).prod ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))) ∧
      ∫ q, |zsp11e_m2 α (rieszField α (F N) s) Q q.1 q.2.1 q.2.2|
          ∂((vlasovMeasure (F N) s).prod ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)))
        ≤ A * W * (N : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨CE, hCE, hfield⟩ := hS.field
  obtain ⟨c0, hc0, hw0⟩ := zsp11e_weight hS hα0 hα3 (q := 0) (by norm_num) (by norm_num)
  obtain ⟨c64, hc64, hw64⟩ := zsp11e_weight hS hα0 hα3 (q := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨cs64, hcs64, hs64⟩ := zsp11e_small hS hα0 hα3 (p := 1 / 64) (by norm_num) (by norm_num)
  have hRow := zsp11e_RowC_nonneg α
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set C64 : ENNReal := ENNReal.ofReal c64 with hC64
  set Cs64 : ENNReal := ENNReal.ofReal cs64 with hCs64
  set T : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) with hT
  set Kh : ENNReal := 2 * Cs64 * T * C64 + C64 * C64 with hKh
  have hKh_ne : Kh ≠ ⊤ := by
    simp [hKh, hC64, hCs64, hT, ENNReal.mul_eq_top, ENNReal.add_eq_top]
  refine ⟨c0 * (zsp11e_RowC α + CE) * Kh.toReal,
    mul_nonneg (mul_nonneg hc0 (by linarith)) ENNReal.toReal_nonneg, fun N hN s hs Q W hW hQc hQ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N hN1 s hs
  set μ := vlasovMeasure (F N) s with hμ
  set E := rieszField α (F N) s with hE
  have hFm : Measurable (F N s) := (hS.smooth N hN1 s hs).continuous.measurable
  have hF0 : ∀ z, 0 ≤ F N s z := fun z => (hS.pos N hN1 s hs z).le
  have hEm : Measurable E := hS.field_meas N hN1 s hs
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hbeG : Measurable (fun p : Phase × Phase => beG Q p.1 p.2) := be_beG_measurable hQc
  have hx : Measurable (fun q : Phase × (Phase × Phase) => q.1.1) :=
    measurable_fst.comp measurable_fst
  have hz'' : Measurable (fun q : Phase × (Phase × Phase) => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm : Measurable (fun q : Phase × (Phase × Phase) =>
      zsp11e_m2 α E Q q.1 q.2.1 q.2.2) := by
    unfold zsp11e_m2
    have hbq : Measurable (fun q : Phase × (Phase × Phase) => beG Q q.1 q.2.1) :=
      hbeG.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd))
    exact Measurable.inner hbq ((hKm.comp (hx.sub hz'')).sub (hEm.comp hx))
  have hKE : ∀ z z'' : Phase, ‖RieszChaos.rieszKernel α (z.1 - z''.1) - E z.1‖
      ≤ ‖RieszChaos.rieszKernel α (z.1 - z''.1)‖ + CE := by
    intro z z''
    have hE' : ‖E z.1‖ ≤ CE := hfield N hN1 s hs z.1
    calc ‖RieszChaos.rieszKernel α (z.1 - z''.1) - E z.1‖
        ≤ ‖RieszChaos.rieszKernel α (z.1 - z''.1)‖ + ‖E z.1‖ := norm_sub_le _ _
      _ ≤ ‖RieszChaos.rieszKernel α (z.1 - z''.1)‖ + CE := by linarith
  set A : Phase × Phase → ENNReal := fun p =>
    ENNReal.ofReal (W * zsp11e_h (F N s) N p.1 p.2) with hA_def
  set B : Phase × Phase → ENNReal := fun p =>
    ENNReal.ofReal (‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖ + CE) with hB_def
  have hA : Measurable A :=
    ENNReal.measurable_ofReal.comp ((zsp11e_h_meas hFm N).const_mul W)
  have hB : Measurable B :=
    ENNReal.measurable_ofReal.comp
      ((((hKm.comp (measurable_fst.comp measurable_fst |>.sub
        (measurable_fst.comp measurable_snd))).norm)).add_const _)
  set Φ : Phase × (Phase × Phase) → ENNReal := fun q => A (q.1, q.2.1) * B (q.1, q.2.2) with hΦ_def
  have hΦm : Measurable Φ :=
    (hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hB.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hR0 : ∀ z : Phase, ∫⁻ z'', B (z, z'') ∂μ ≤ ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) := by
    intro z
    have h := (hw0 CE hCE N hN1 s hs).2 z.1
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    rw [ENNReal.ofReal_mul hc0]
    exact h
  have hin : ∀ z : Phase, ∫⁻ r, Φ (z, r) ∂(μ.prod μ)
      ≤ (∫⁻ z', A (z, z') ∂μ) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) := by
    intro z
    have hΦz : Measurable (fun r : Phase × Phase => Φ (z, r)) :=
      hΦm.comp (measurable_const.prodMk measurable_id)
    have hAz : Measurable (fun z' : Phase => A (z, z')) := hA.comp (measurable_const.prodMk measurable_id)
    have hBz : Measurable (fun z'' : Phase => B (z, z'')) := hB.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hΦz.aemeasurable]
    calc ∫⁻ z', ∫⁻ z'', Φ (z, (z', z'')) ∂μ ∂μ
        = ∫⁻ z', A (z, z') * ∫⁻ z'', B (z, z'') ∂μ ∂μ :=
          lintegral_congr fun z' => lintegral_const_mul (A (z, z')) hBz
      _ ≤ ∫⁻ z', A (z, z') * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) ∂μ :=
          lintegral_mono fun z' => mul_le_mul' le_rfl (hR0 z)
      _ = (∫⁻ z', A (z, z') ∂μ) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) :=
          lintegral_mul_const _ hAz
  have hint : ∫⁻ q, Φ q ∂(μ.prod (μ.prod μ))
      ≤ (∫⁻ p, A p ∂(μ.prod μ)) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) := by
    calc ∫⁻ q, Φ q ∂(μ.prod (μ.prod μ))
        = ∫⁻ z, ∫⁻ r, Φ (z, r) ∂(μ.prod μ) ∂μ := lintegral_prod _ hΦm.aemeasurable
      _ ≤ ∫⁻ z, (∫⁻ z', A (z, z') ∂μ) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) ∂μ :=
          lintegral_mono fun z => hin z
      _ = (∫⁻ z, ∫⁻ z', A (z, z') ∂μ ∂μ) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) :=
          lintegral_mul_const _ hA.lintegral_prod_right'
      _ = (∫⁻ p, A p ∂(μ.prod μ)) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) := by
          rw [lintegral_prod _ hA.aemeasurable]
  set ε : ENNReal := ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) with hε
  set uu : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) with huu_def
  set vv : Phase → ENNReal := fun z => ENNReal.ofReal
    (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(1 / 64 : ℝ)) else 0) with hvv_def
  have hu_m : Measurable uu :=
    ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hv_m : Measurable vv :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hbq : ENNReal.ofReal ((2 * (N : ℝ) ^ (-(8 : ℝ))) ^ (1 / 4 : ℝ)) = T * ε := by
    rw [zsp11e_beta_quarter hN1, ENNReal.ofReal_mul hT0]
  have hRa : ∀ z : Phase, ∫⁻ z', uu z' * 1 ∂μ ≤ C64 := fun z => by
    simpa only [mul_one] using (hw64 0 le_rfl N hN1 s hs).1
  have hRb : ∀ z : Phase, ∫⁻ z', vv z' * 1 ∂μ ≤ Cs64 * (T * ε) := by
    intro z
    have h2 := (hs64 0 le_rfl N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ))) (by positivity)).1
    rw [hbq] at h2
    simpa only [mul_one] using h2
  have hA1 : ∫⁻ z, uu z ∂μ ≤ C64 := (hw64 0 le_rfl N hN1 s hs).1
  have hB1 : ∫⁻ z, vv z ∂μ ≤ Cs64 * (T * ε) := by
    have h2 := (hs64 0 le_rfl N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ))) (by positivity)).1
    rw [hbq] at h2
    exact h2
  have hhb := zsp11e_hh (μ := μ) (u1 := uu) (v1 := vv) (u2 := uu) (v2 := vv) hu_m hv_m hu_m hv_m
    (measurable_const (a := (1 : ENNReal))) (κ := fun _ _ => (1 : ENNReal)) (ε := ε)
    (Ra := C64) (Rb := Cs64 * (T * ε)) (A1 := C64) (B1 := Cs64 * (T * ε))
    hRa hRb hA1 hB1
  have hnum : Cs64 * (T * ε) * C64 + C64 * (Cs64 * (T * ε)) + ε * C64 * C64 = ε * Kh := by
    rw [hKh]; ring
  have hYm : Measurable (fun p : Phase × Phase =>
      vv p.1 * uu p.2 + uu p.1 * vv p.2 + ε * (uu p.1 * uu p.2)) :=
    (((hv_m.comp measurable_fst).mul (hu_m.comp measurable_snd)).add
      ((hu_m.comp measurable_fst).mul (hv_m.comp measurable_snd))).add
      (measurable_const.mul ((hu_m.comp measurable_fst).mul (hu_m.comp measurable_snd)))
  have hAY : ∀ p : Phase × Phase, A p = ENNReal.ofReal W *
      (vv p.1 * uu p.2 + uu p.1 * vv p.2 + ε * (uu p.1 * uu p.2)) :=
    fun p => zsp11e_h_pointwise_eq (F N s) N p.1 p.2 W hW hF0
  have hAint : ∫⁻ p, A p ∂(μ.prod μ) ≤ ENNReal.ofReal W * (ε * Kh) := by
    calc ∫⁻ p, A p ∂(μ.prod μ)
        = ∫⁻ p, ENNReal.ofReal W *
            (vv p.1 * uu p.2 + uu p.1 * vv p.2 + ε * (uu p.1 * uu p.2)) ∂(μ.prod μ) :=
          lintegral_congr fun p => hAY p
      _ = ENNReal.ofReal W * ∫⁻ p, (vv p.1 * uu p.2 + uu p.1 * vv p.2 + ε * (uu p.1 * uu p.2))
            ∂(μ.prod μ) := lintegral_const_mul _ hYm
      _ ≤ ENNReal.ofReal W * (ε * Kh) := by
          refine mul_le_mul' le_rfl ?_
          simp only [mul_one] at hhb
          exact hhb.trans_eq hnum
  have hM : ENNReal.ofReal W * (ε * Kh) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by rw [hε]; exact ENNReal.ofReal_ne_top) hKh_ne)) ENNReal.ofReal_ne_top
  have hΦbd : ∫⁻ q, Φ q ∂(μ.prod (μ.prod μ))
      ≤ ENNReal.ofReal W * (ε * Kh) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE)) :=
    hint.trans (mul_le_mul' hAint le_rfl)
  have hpt : ∀ q : Phase × (Phase × Phase),
      ENNReal.ofReal |zsp11e_m2 α E Q q.1 q.2.1 q.2.2| ≤ Φ q := by
    intro q
    have hb := hQ q.1 q.2.1
    have hnn : 0 ≤ W * zsp11e_h (F N s) N q.1 q.2.1 := le_trans (abs_nonneg _) hb.1
    have hreal : |zsp11e_m2 α E Q q.1 q.2.1 q.2.2| ≤
        (W * zsp11e_h (F N s) N q.1 q.2.1) *
          (‖RieszChaos.rieszKernel α (q.1.1 - q.2.2.1)‖ + CE) := by
      unfold zsp11e_m2
      calc |inner ℝ (beG Q q.1 q.2.1) (RieszChaos.rieszKernel α (q.1.1 - q.2.2.1) - E q.1.1)|
          ≤ ‖beG Q q.1 q.2.1‖ * ‖RieszChaos.rieszKernel α (q.1.1 - q.2.2.1) - E q.1.1‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (W * zsp11e_h (F N s) N q.1 q.2.1) *
              (‖RieszChaos.rieszKernel α (q.1.1 - q.2.2.1)‖ + CE) :=
            mul_le_mul hb.2 (hKE q.1 q.2.2) (norm_nonneg _) (le_trans (norm_nonneg _) hb.2)
    calc ENNReal.ofReal |zsp11e_m2 α E Q q.1 q.2.1 q.2.2|
        ≤ ENNReal.ofReal ((W * zsp11e_h (F N s) N q.1 q.2.1) *
            (‖RieszChaos.rieszKernel α (q.1.1 - q.2.2.1)‖ + CE)) := ENNReal.ofReal_le_ofReal hreal
      _ = Φ q := ENNReal.ofReal_mul hnn
  have hmabs : Measurable (fun q : Phase × (Phase × Phase) =>
      |zsp11e_m2 α E Q q.1 q.2.1 q.2.2|) :=
    continuous_abs.measurable.comp hm
  obtain ⟨hI, hbd⟩ := be_integral_le_of_lintegral
    (μ := μ.prod (μ.prod μ))
    (G := fun q : Phase × (Phase × Phase) => |zsp11e_m2 α E Q q.1 q.2.1 q.2.2|)
    (fun q => abs_nonneg _) hmabs.aestronglyMeasurable hM
    ((lintegral_mono hpt).trans hΦbd)
  refine ⟨(integrable_norm_iff hm.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs] using hI), ?_⟩
  calc ∫ q, |zsp11e_m2 α E Q q.1 q.2.1 q.2.2| ∂(μ.prod (μ.prod μ))
      ≤ (ENNReal.ofReal W * (ε * Kh) * ENNReal.ofReal (c0 * (zsp11e_RowC α + CE))).toReal := hbd
    _ = c0 * (zsp11e_RowC α + CE) * Kh.toReal * W * (N : ℝ) ^ (-(2 : ℝ)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hW, hε, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (mul_nonneg hc0 (by linarith))]
        ring

end RieszChaos.ProofsB
