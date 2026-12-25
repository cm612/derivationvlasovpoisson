module

public import ChaosF.Section7.Proofs.MkrMeanRow
public import ChaosF.Section7.Proofs.MkrMeanPath
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet
public import ChaosF.Section7.Proofs.SignedIncrParameterJets
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section6.Proofs.GuardWeights

/-! The smooth approximation of one row `L_{ik}` in the launch offset of `i`. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff

theorem mkr_cut_of_radial {φ : ℝ → ℝ} (h : RepulsiveChaos.RadialCutoff φ) : MkrCut φ :=
  ⟨h.smooth, h.range, h.inner, h.outer⟩

/-- The scale facts used for the rows. -/
structure MkrScales (Cf K : ℝ) (N : ℕ) : Prop where
  R0 : 0 < scRf N
  τ0 : 0 ≤ scTau N
  τ1 : scTau N ≤ 1
  hexp : Real.exp (max 1 Cf * scTau N) ≤ 2
  τ6 : scTau N ^ 6 ≤ scRf N
  U0 : 0 < scUv N
  Y5 : scYv N * scTau N ^ 5 ≤ scRf N * scUv N
  Y1 : scYv N * scTau N ≤ scUv N
  RYf : scRf N ≤ scYf N
  RYv : scRf N ≤ scYv N
  β1 : 18 * Cf * (scRf N * scTau N) ≤ scUv N
  β2 : 18 * Cf * (scYv N * scTau N) ≤ scUv N
  Ksmall : 2 * K * scRf N ≤ 1

/-- The integrand of `L_{ik}` in the variables of the row. -/
theorem mkr_integrand_eq {F : Pred} {N : ℕ} (d v : Pos) (hR : 0 < scRf N) (hYf : 0 ≤ scYf N)
    (hYv : 0 ≤ scYv N) (hU : 0 ≤ scUv N) :
    ((scRf N ^ 2 + ‖d‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ + F.Psi N d v / (scRf N * (scRf N ^ 2 + ‖d‖ ^ 2)) =
      (scRf N ^ 3)⁻¹ * mkr_G F.P.φ (scYf N / scRf N) (scYv N / scRf N) ((scRf N)⁻¹ • d) ((scUv N)⁻¹ • v) := by
  set R := scRf N with hRd
  have hj : R ^ 2 + ‖d‖ ^ 2 = (R * mkr_jb (R⁻¹ • d)) ^ 2 := by
    rw [mul_pow, mkr_jb_sq, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    field_simp
  have hj0 := mkr_jb_pos (R⁻¹ • d)
  have h32 : (R ^ 2 + ‖d‖ ^ 2) ^ (3 / 2 : ℝ) = (R * mkr_jb (R⁻¹ • d)) ^ 3 := by
    rw [hj, ← Real.rpow_natCast (R * mkr_jb (R⁻¹ • d)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (R * mkr_jb (R⁻¹ • d)) 3]
    norm_num
  have hphi : ∀ Y : ℝ, 0 ≤ Y → mkr_phi F.P.φ (Y / R) (R⁻¹ • d) = F.P.φ (‖d‖ / Y) := by
    intro Y hY
    unfold mkr_phi
    congr 1
    rw [smul_smul, norm_smul, Real.norm_eq_abs]
    have : (Y / R)⁻¹ * R⁻¹ = Y⁻¹ := by
      rw [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hR.ne', one_div]
    rw [this, abs_inv, abs_of_nonneg hY, ← div_eq_inv_mul]
  have hv : mkr_phi F.P.φ 1 ((scUv N)⁻¹ • v) = F.P.φ (‖v‖ / scUv N) := by
    unfold mkr_phi
    congr 1
    rw [inv_one, one_smul, norm_smul, norm_inv, Real.norm_of_nonneg hU, ← div_eq_inv_mul]
  rw [h32, hj]
  unfold mkr_G mkr_S1 mkr_U Pred.Psi
  rw [hphi _ hYf, hphi _ hYv, hv]
  field_simp
  ring

attribute [local irreducible] mkr_G mkr_S1 mkr_U mkr_phi in
set_option maxHeartbeats 800000 in
theorem mkr_row (P : Prof) (hP : P.Ok) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (F : Pred) (N : ℕ) (s : ℝ) (Bs : ℕ → ℝ) (T pad cf : ℝ),
      F.Setup s P Bs T pad Cf cf N → MkrScales Cf K N →
      ∀ (Zh : Config N) (ξ₀ : Fin N → Pos), (∀ l, ‖ξ₀ l‖ ≤ 1) → ∀ i k : Fin N, i ≠ k →
      ∃ Lt : Pos → ℝ, ContDiff ℝ ∞ Lt ∧ (∀ x, 0 ≤ Lt x) ∧
        (∀ x : Pos, ‖x‖ < 3 → ∀ m, 1 ≤ m → m ≤ 8 →
          ‖iteratedFDeriv ℝ m Lt x‖ ≤ C * F.Bw s Zh (Icc F.α F.θ) i k) ∧
        ∀ x : Pos, ‖x‖ < 3 →
          |F.Lrow s (Function.update (shift Zh ξ₀) i ((Zh i).1 - scRf N • x, (Zh i).2)) i k - Lt x|
            ≤ C * scRf N * F.Bw s Zh (Icc F.α F.θ) i k := by
  have hcut : MkrCut P.φ := mkr_cut_of_radial hP.φ
  choose CG hCG hG using mkr_G_jets P.φ hcut
  obtain ⟨CD, hCD, hD⟩ := mkr_G_diff P.φ hcut
  set K : ℝ := 360 * Cf + 360 * Cf ^ 2 + 60 * Cf ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  let M := ∑ m ∈ Finset.range 9, CG m
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun m _ => hCG m
  have hM : ∀ m ≤ 8, CG m ≤ M := fun m hm =>
    Finset.single_le_sum (fun j _ => hCG j) (Finset.mem_range.mpr (by omega))
  let C := M * 42 ^ 3 + CD * (4 * K) * 42 ^ 3
  refine ⟨C, K, by positivity, hK0, ?_⟩
  intro F N s Bs T pad cf h hs Zh ξ₀ hξ₀ i k hik
  have hFP : F.P = P := h.prof
  set R := scRf N with hRd
  set τ := scTau N with hτd
  set U := scUv N with hUd
  have hR : 0 < R := hs.R0
  have hτ : 0 ≤ τ := hs.τ0
  have hU : 0 < U := hs.U0
  set a := scYf N / R with had
  set b := scYv N / R with hbd
  have ha : 1 ≤ a := (one_le_div hR).mpr hs.RYf
  have hb : 1 ≤ b := (one_le_div hR).mpr hs.RYv
  have hpad := h.env.data.pad_pos
  have hsI : s ∈ Icc F.α F.θ := h.mem
  have hαθ : F.α ≤ F.θ := h.ok.order
  have hTe : F.E.T = T := h.time
  have hsT : s ∈ Icc 0 F.E.T := ⟨h.ok.start.trans hsI.1, hsI.2.trans h.ok.stop⟩
  set X := mkr_X F N s (Zh i) with hX
  set V := mkr_V F N s (Zh i) with hV
  let Zk : Phase := shift Zh ξ₀ k
  let cl : ℝ → ℝ := fun u => max F.α (min F.θ u)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ u, cl u ∈ Icc F.α F.θ := fun u =>
    ⟨le_max_left _ _, max_le hαθ (min_le_left _ _)⟩
  have hcle : ∀ u ∈ Icc F.α F.θ, cl u = u := fun u hu => by
    simp only [cl, min_eq_right hu.2, max_eq_right hu.1]
  have hpath : ∀ z : Phase, Continuous (fun u => (F.E.φ (cl u) s z).1) := by
    intro z
    have hc := pi_path_cont (F := F) (N := 1) s (fun _ => z) pad Cf cf h.env hsT h.ok.start h.ok.stop 0
    exact (hc.comp_continuous hcl hclm).fst
  let Y : ℝ → Pos := fun u => (F.E.φ (cl u) s Zk).1
  let y0 : ℝ → Pos := fun u => R⁻¹ • (X (cl u) 0 - Y u)
  let A : ℝ → Pos →L[ℝ] Pos := fun u => R⁻¹ • mkr_lin (X (cl u))
  set w0 : Pos := U⁻¹ • (V F.α 0 - (F.E.φ F.α s Zk).2) with hw0
  set B : Pos →L[ℝ] Pos := U⁻¹ • mkr_lin (V F.α) with hB
  have hXc : ∀ x, Continuous (fun u => X (cl u) x) := fun x => hpath _
  have hyc : Continuous y0 := ((hXc 0).sub (hpath Zk)).const_smul R⁻¹
  have hAc : Continuous A := by
    refine Continuous.const_smul ?_ R⁻¹
    unfold mkr_lin
    refine continuous_finsetSum _ fun j _ => ?_
    refine continuous_clm_apply.mpr fun y => ?_
    simp only [ContinuousLinearMap.smulRight_apply]
    exact ((hXc (mkr_unit j)).sub (hXc 0)).const_smul (EuclideanSpace.proj (𝕜 := ℝ) j y)
  have hαm : F.α ∈ Icc F.α F.θ := ⟨le_rfl, hαθ⟩
  have hpa : ∀ t ∈ Icc F.α F.θ, _ := fun t ht =>
    mkr_path_affine (F := F) (N := N) s P Bs T pad Cf cf h (Zh i) hR hτ hs.τ1 hs.hexp t ht
  have hAn : ∀ u, ‖A u‖ ≤ 10 := by
    intro u
    have h1 : ‖mkr_lin (X (cl u))‖ ≤ 3 * (2 * R) := by
      refine mkr_lin_norm _ _ (by positivity) fun j => ?_
      have := (hpa (cl u) (hclm u)).2.2.1 (mkr_unit j)
      rwa [mkr_unit_norm, mul_one] at this
    show ‖R⁻¹ • mkr_lin (X (cl u))‖ ≤ 10
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
    linarith
  set β := 18 * Cf * (R * τ) / U with hβ
  have hBn : ‖B‖ ≤ β := by
    have h1 : ‖mkr_lin (V F.α)‖ ≤ 3 * (6 * Cf * R * τ) := by
      refine mkr_lin_norm _ _ (by positivity) fun j => ?_
      exact (hpa F.α hαm).2.2.2 (mkr_unit j) (by rw [mkr_unit_norm]; norm_num)
    rw [hB, norm_smul, norm_inv, Real.norm_of_nonneg hU.le, hβ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_of_eq (by ring))) (inv_nonneg.mpr hU.le)
  have hβ1 : β ≤ 1 := (div_le_one hU).mpr hs.β1
  have hbβ : b * β ≤ 1 := by
    have he : b * β = 18 * Cf * (scYv N * τ) / U := by
      rw [hbd, hβ]
      field_simp
    rw [he]
    exact (div_le_one hU).mpr hs.β2
  let H : Pos → ℝ → ℝ := fun x u => (R ^ 3)⁻¹ * mkr_G P.φ a b (y0 u + A u x) (w0 + B x)
  let H2 : Pos × (Pos × (Pos →L[ℝ] Pos)) → ℝ := fun q =>
    (R ^ 3)⁻¹ * mkr_G P.φ a b (q.2.1 + q.2.2 q.1) (w0 + B q.1)
  have hH2 : ContDiff ℝ ∞ H2 := by
    refine contDiff_const.mul (mkr_G_contDiff_comp P.φ hcut a b ha hb _ _ ?_
      (contDiff_const.add (B.contDiff.comp contDiff_fst)))
    exact (contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).clm_apply contDiff_fst)
  have hHs : ∀ u, ContDiff ℝ ∞ (fun x => H x u) := fun u =>
    hH2.comp (contDiff_id.prodMk (contDiff_const (c := (y0 u, A u))))
  have hHjc : ∀ (x : Pos) (j : ℕ), Continuous (fun u => iteratedFDeriv ℝ j (fun x => H x u) x) := by
    intro x j
    have h1 : Continuous (fun p => iteratedFDeriv ℝ j (fun y => H2 (y, p)) x) :=
      signed_incr_spatial_slice_continuous H2 j (hH2.of_le (by exact_mod_cast le_top)) x
    exact h1.comp (hyc.prodMk hAc)
  have hG0 : ∀ y w : Pos, 0 ≤ mkr_G P.φ a b y w ∧ mkr_G P.φ a b y w ≤ 3 := by
    intro y w
    refine ⟨(pow_nonneg (mkr_jbi_pos y).le 3).trans (mkr_G_ge P.φ hcut a b y w), ?_⟩
    have h1 := mkr_U_range P.φ hcut a b y
    have h2 : 0 ≤ mkr_phi P.φ 1 w ∧ mkr_phi P.φ 1 w ≤ 1 := by
      unfold mkr_phi; exact hcut.range _
    have h3 : 0 ≤ mkr_phi P.φ a y ∧ mkr_phi P.φ a y ≤ 1 := by
      unfold mkr_phi; exact hcut.range _
    have hj2 : (mkr_jb y)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (mkr_jbi_pos y).le (mkr_jbi_le y)
    have hj3 : (mkr_jb y)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (mkr_jbi_pos y).le (mkr_jbi_le y)
    have h4 : mkr_U P.φ a b y * mkr_phi P.φ 1 w ≤ 1 :=
      (mul_le_of_le_one_right h1.1 h2.2).trans (h1.2.trans hj2)
    have h5 : mkr_phi P.φ a y * (mkr_jb y)⁻¹ ^ 2 ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg (mkr_jbi_pos y).le 2) h3.2).trans hj2
    unfold mkr_G mkr_S1
    linarith
  have hjet : ∀ (u : ℝ) (x : Pos) (m : ℕ), 1 ≤ m → m ≤ 8 →
      ‖iteratedFDeriv ℝ m (fun x => H x u) x‖ ≤ M * ((R ^ 3)⁻¹ * (mkr_jb (y0 u + A u x))⁻¹ ^ 3) := by
    intro u x m hm hm8
    have h1 := hG 8 a b β ha hb hβ1 hbβ (y0 u) w0 (A u) B (hAn u) hBn m hm hm8 x
    have hcd : ContDiff ℝ ∞ (fun x => mkr_G P.φ a b (y0 u + A u x) (w0 + B x)) :=
      mkr_G_contDiff_comp P.φ hcut a b ha hb _ _
        (contDiff_const.add (A u).contDiff) (contDiff_const.add B.contDiff)
    have h2 : iteratedFDeriv ℝ m (fun x => H x u) x =
        (R ^ 3)⁻¹ • iteratedFDeriv ℝ m (fun x => mkr_G P.φ a b (y0 u + A u x) (w0 + B x)) x :=
      iteratedFDeriv_const_smul_apply' (a := (R ^ 3)⁻¹) (hcd.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (hM 8 le_rfl)
      (pow_nonneg (mkr_jbi_pos _).le _))) (by positivity)).trans_eq (by ring)
  have hHc : ∀ x, Continuous (H x) := fun x =>
    hH2.continuous.comp (continuous_const.prodMk (hyc.prodMk hAc))
  -- smoothness of the integral
  set μ := volume.restrict (Ioc F.α F.θ) with hμ
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let I : Pos → ℝ := fun x => ∫ u, H x u ∂μ
  have hbound : ∀ j : ℕ, ∃ Cj : ℝ, ∀ x u, ‖iteratedFDeriv ℝ j (fun x => H x u) x‖ ≤ Cj := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨(R ^ 3)⁻¹ * 3, fun x u => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      show ‖(R ^ 3)⁻¹ * mkr_G P.φ a b (y0 u + A u x) (w0 + B x)‖ ≤ _
      have := hG0 (y0 u + A u x) (w0 + B x)
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (R ^ 3)⁻¹), Real.norm_of_nonneg this.1]
      exact mul_le_mul_of_nonneg_left this.2 (by positivity)
    · refine ⟨(R ^ 3)⁻¹ * CG j, fun x u => ?_⟩
      have h1 := hG j a b β ha hb hβ1 hbβ (y0 u) w0 (A u) B (hAn u) hBn j hj le_rfl x
      have hcd : ContDiff ℝ ∞ (fun x => mkr_G P.φ a b (y0 u + A u x) (w0 + B x)) :=
        mkr_G_contDiff_comp P.φ hcut a b ha hb _ _
          (contDiff_const.add (A u).contDiff) (contDiff_const.add B.contDiff)
      have h2 : iteratedFDeriv ℝ j (fun x => H x u) x =
          (R ^ 3)⁻¹ • iteratedFDeriv ℝ j (fun x => mkr_G P.φ a b (y0 u + A u x) (w0 + B x)) x :=
        iteratedFDeriv_const_smul_apply' (a := (R ^ 3)⁻¹) (hcd.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_of_le_one_right (hCG j)
        (pow_le_one₀ (mkr_jbi_pos _).le (mkr_jbi_le _)))) (by positivity)
  choose Cb hCb using hbound
  have hjets := fun n : ℕ => signed_incr_weighted_spatial_jets μ (univ : Set Pos) isOpen_univ n H
    (fun x u => ftaylorSeries ℝ (fun x => H x u) x) Cb (fun _ => 1) (integrable_const 1)
    (fun x _ j _ => (hHjc x j).aestronglyMeasurable)
    (ae_of_all _ fun u x _ j _ => (hCb j x u).trans_eq (mul_one _).symm)
    (ae_of_all _ fun u => (contDiffOn_univ.mpr ((hHs u).of_le (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top))).ftaylorSeriesWithin
      uniqueDiffOn_univ |> fun hh => by
        simpa only [ftaylorSeriesWithin_univ] using hh)
  have hIs : ContDiff ℝ ∞ I :=
    contDiff_infty.mpr fun n => contDiffOn_univ.mp (hjets n).1
  set q := charge N * τ with hq
  have hq0 : 0 ≤ q := mul_nonneg (by unfold charge; positivity) hτ
  -- comparison with the coarse rows
  let W : ℝ → ℝ := fun u => ((R + ‖(F.rel s Zh i k (cl u)).1‖) ^ 3)⁻¹
  have hWc : Continuous W := by
    have h1 : Continuous (fun u => (F.rel s Zh i k (cl u)).1) := (hpath (Zh i)).sub (hpath (Zh k))
    exact ((continuous_const.add h1.norm).pow 3).inv₀ fun u =>
      (pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) 3).ne'
  have hBw : F.Bw s Zh (Icc F.α F.θ) i k = q * ∫ u, W u ∂μ := by
    unfold Pred.Bw
    rw [hμ, ← integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    simp only [W, hcle u hu, ← hRd]
  have hW0 : ∀ u, 0 ≤ W u := fun u => by positivity
  have hWi : Integrable W μ := (hWc.integrableOn_Icc (a := F.α) (b := F.θ)).mono_set Ioc_subset_Icc_self
  have hY : ∀ u, ‖Y u - (F.path s Zh k (cl u)).1‖ ≤ 2 * R := by
    intro u
    have hr : cl u ∈ Icc 0 T :=
      ⟨h.ok.start.trans (hclm u).1, by rw [← hTe]; exact (hclm u).2.trans h.ok.stop⟩
    have hh := nc_phase_propagation T pad Cf cf F.E h.env hTe s (cl u) (hTe ▸ hsT) hr Zk (Zh k)
    have he : Real.exp (max 1 Cf * |cl u - s|) ≤ 2 := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩)
        (le_trans zero_le_one (le_max_left _ _)))).trans hs.hexp
      · linarith [(hclm u).1, hsI.2, h.ok.length]
      · linarith [(hclm u).2, hsI.1, h.ok.length]
    have hn : ‖Zk - Zh k‖ ≤ R := by
      rw [Prod.norm_def]
      simp only [Zk, shift, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_sub_cancel_left,
        norm_neg, norm_smul, ← hRd, Real.norm_of_nonneg hR.le]
      exact max_le (mul_le_of_le_one_right hR.le (hξ₀ k)) hR.le
    refine (norm_fst_le _).trans (hh.trans ?_)
    exact (mul_le_mul hn he (Real.exp_pos _).le hR.le).trans_eq (mul_comm _ _)
  have hX0 : ∀ u, X u 0 = (F.path s Zh i u).1 := by
    intro u
    show (F.E.φ u s _).1 = (F.E.φ u s _).1
    rw [smul_zero, sub_zero]
  have hyW : ∀ (x : Pos), ‖x‖ < 3 → ∀ u, (R ^ 3)⁻¹ * (mkr_jb (y0 u + A u x))⁻¹ ^ 3 ≤ 42 ^ 3 * W u := by
    intro x hx u
    set d := R • (y0 u + A u x) with hd
    have hde : d = X (cl u) 0 - Y u + mkr_lin (X (cl u)) x := by
      rw [hd]
      show R • (R⁻¹ • (X (cl u) 0 - Y u) + R⁻¹ • (mkr_lin (X (cl u)) x)) = _
      rw [smul_add, smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne']
    have hdc : ‖(F.rel s Zh i k (cl u)).1‖ ≤ ‖d‖ + 20 * R := by
      have he : (F.rel s Zh i k (cl u)).1 =
          d - mkr_lin (X (cl u)) x + (Y u - (F.path s Zh k (cl u)).1) := by
        rw [hde, hX0]
        show (F.path s Zh i (cl u)).1 - (F.path s Zh k (cl u)).1 = _
        abel
      rw [he]
      have h1 : ‖mkr_lin (X (cl u)) x‖ ≤ 18 * R := by
        have h2 : ‖mkr_lin (X (cl u))‖ ≤ 3 * (2 * R) := by
          refine mkr_lin_norm _ _ (by positivity) fun j => ?_
          have := (hpa (cl u) (hclm u)).2.2.1 (mkr_unit j)
          rwa [mkr_unit_norm, mul_one] at this
        refine ((mkr_lin (X (cl u))).le_opNorm x).trans ?_
        exact (mul_le_mul h2 hx.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_sub_le d (mkr_lin (X (cl u)) x)
      linarith [hY u]
    have hdn : ‖d‖ = R * ‖y0 u + A u x‖ := by rw [hd, norm_smul, Real.norm_of_nonneg hR.le]
    have hj := mkr_jb_pos (y0 u + A u x)
    have h4 : R + ‖(F.rel s Zh i k (cl u)).1‖ ≤ 42 * (R * mkr_jb (y0 u + A u x)) := by
      have h5 := mul_le_mul_of_nonneg_left (mkr_norm_le_jb (y0 u + A u x)) hR.le
      have h6 := mul_le_mul_of_nonneg_left (mkr_jb_ge (y0 u + A u x)) hR.le
      rw [mul_one] at h6
      linarith
    have h7 := pow_le_pow_left₀ (by positivity) h4 3
    have h8 : 0 < (R + ‖(F.rel s Zh i k (cl u)).1‖) ^ 3 :=
      pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) 3
    have h9 := inv_anti₀ h8 h7
    have h10 : (R ^ 3)⁻¹ * (mkr_jb (y0 u + A u x))⁻¹ ^ 3 =
        42 ^ 3 * ((42 * (R * mkr_jb (y0 u + A u x))) ^ 3)⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_inv, mul_inv, ← mul_assoc (42 ^ 3 : ℝ),
        mul_inv_cancel₀ (by norm_num : (42 ^ 3 : ℝ) ≠ 0), one_mul]
    rw [h10]
    exact mul_le_mul_of_nonneg_left h9 (by norm_num)
  refine ⟨fun x => q * I x, contDiff_const.mul hIs, fun x => mul_nonneg hq0
    (integral_nonneg fun u => mul_nonneg (by positivity) (hG0 _ _).1), ?_, ?_⟩
  · intro x hx m hm hm8
    have h1 := ((hjets 8).2 x (mem_univ _) m hm8).1
    have h2 : iteratedFDeriv ℝ m (fun x => q * I x) x = q • iteratedFDeriv ℝ m I x :=
      iteratedFDeriv_const_smul_apply' (a := q) (hIs.of_le (by exact_mod_cast le_top)).contDiffAt
    have h3 : ‖iteratedFDeriv ℝ m I x‖ ≤ (M * 42 ^ 3) * ∫ u, W u ∂μ := by
      have h4 : iteratedFDeriv ℝ m I x = ∫ u, iteratedFDeriv ℝ m (fun x => H x u) x ∂μ := h1
      rw [h4, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hWi.const_mul _) (ae_of_all _ fun u => ?_)
      refine (hjet u x m hm hm8).trans ?_
      exact (mul_le_mul_of_nonneg_left (hyW x hx u) hM0).trans_eq (by ring)
    rw [h2, norm_smul, Real.norm_of_nonneg hq0, hBw]
    refine (mul_le_mul_of_nonneg_left h3 hq0).trans ?_
    have h5 : 0 ≤ q * ∫ u, W u ∂μ := mul_nonneg hq0 (integral_nonneg hW0)
    have h6 : M * 42 ^ 3 ≤ C := le_add_of_nonneg_right (by positivity)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h6 h5)
  · intro x hx
    set Z := Function.update (shift Zh ξ₀) i ((Zh i).1 - R • x, (Zh i).2) with hZ
    have hZi : ∀ u, F.path s Z i u = F.E.φ u s ((Zh i).1 - R • x, (Zh i).2) := fun u => by
      unfold Pred.path; rw [hZ, Function.update_self]
    have hZk : ∀ u, F.path s Z k u = F.E.φ u s Zk := fun u => by
      unfold Pred.path; rw [hZ, Function.update_of_ne hik.symm]
    let Hc : ℝ → ℝ := fun u => (R ^ 3)⁻¹ * mkr_G P.φ a b (R⁻¹ • (X (cl u) x - Y u))
      (U⁻¹ • (V F.α x - (F.E.φ F.α s Zk).2))
    have hHcc : Continuous Hc := by
      refine continuous_const.mul ((mkr_G_contDiff P.φ hcut a b ha hb).continuous.comp
        ((((hXc x).sub (hpath Zk)).const_smul R⁻¹).prodMk continuous_const))
    have hL : F.Lrow s Z i k = q * ∫ u, Hc u ∂μ := by
      unfold Pred.Lrow
      rw [intervalIntegral.integral_of_le hαθ, hμ]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu' : u ∈ Icc F.α F.θ := Ioc_subset_Icc_self hu
      have e1 : (F.rel s Z i k u).1 = X (cl u) x - Y u := by
        unfold Pred.rel
        rw [hZi, hZk, hcle u hu']
        show _ = (F.E.φ u s _).1 - (F.E.φ (cl u) s Zk).1
        rw [hcle u hu']
        rfl
      have e2 : (F.rel s Z i k F.α).2 = V F.α x - (F.E.φ F.α s Zk).2 := by
        unfold Pred.rel
        rw [hZi, hZk]
        rfl
      simp only [e1, e2, Hc, ← hRd]
      have := mkr_integrand_eq (F := F) (X (cl u) x - Y u) (V F.α x - (F.E.φ F.α s Zk).2) hR
        (hR.le.trans hs.RYf) (hR.le.trans hs.RYv) hU.le
      rw [hFP] at this
      exact this
    have hdiff : ∀ u, ‖Hc u - H x u‖ ≤ CD * (4 * K) * 42 ^ 3 * R * W u := by
      intro u
      have hp := hpa (cl u) (hclm u)
      have hp' := hpa F.α hαm
      set Mb := K * (R ^ 2 + τ ^ 4 * R) with hMb
      have hMb0 : 0 ≤ Mb := by positivity
      set y := y0 u + A u x with hy
      set y' := R⁻¹ • (X (cl u) x - Y u) with hy'
      set w := w0 + B x with hw
      set w' := U⁻¹ • (V F.α x - (F.E.φ F.α s Zk).2) with hw'
      have hey : y' - y = R⁻¹ • mkr_res (X (cl u)) x := by
        show R⁻¹ • (X (cl u) x - Y u) - (R⁻¹ • (X (cl u) 0 - Y u) + R⁻¹ • (mkr_lin (X (cl u)) x)) =
          R⁻¹ • (X (cl u) x - X (cl u) 0 - mkr_lin (X (cl u)) x)
        simp only [smul_sub]
        abel
      have hew : w' - w = U⁻¹ • mkr_res (V F.α) x := by
        show U⁻¹ • (V F.α x - (F.E.φ F.α s Zk).2) - (U⁻¹ • (V F.α 0 - (F.E.φ F.α s Zk).2) +
          U⁻¹ • (mkr_lin (V F.α) x)) = U⁻¹ • (V F.α x - V F.α 0 - mkr_lin (V F.α) x)
        simp only [smul_sub]
        abel
      have hny : ‖y' - y‖ ≤ 2 * K * R := by
        rw [hey, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
        refine (hp.1 x hx).trans ?_
        have e1 : τ ^ 2 * Mb = K * (τ ^ 2 * R ^ 2 + τ ^ 6 * R) := by rw [hMb]; ring
        have e2 : τ ^ 2 * R ^ 2 ≤ R ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hτ hs.τ1)
        have e3 : τ ^ 6 * R ≤ R * R := mul_le_mul_of_nonneg_right hs.τ6 hR.le
        rw [← hτd, e1]
        have e4 := mul_le_mul_of_nonneg_left (add_le_add e2 e3) hK0
        exact e4.trans_eq (by ring)
      have hnw : b * ‖w' - w‖ ≤ 2 * K * R := by
        have h1 : ‖w' - w‖ ≤ U⁻¹ * (τ * Mb) := by
          rw [hew, norm_smul, norm_inv, Real.norm_of_nonneg hU.le]
          exact mul_le_mul_of_nonneg_left (hp'.2.1 x hx) (inv_nonneg.mpr hU.le)
        refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
        have e1 : b * (U⁻¹ * (τ * Mb)) =
            K * ((scYv N * τ) * R + scYv N * τ ^ 5) / U := by
          rw [hbd, hMb]
          field_simp
        rw [e1, div_le_iff₀ hU]
        have e2 := mul_le_mul_of_nonneg_right hs.Y1 hR.le
        have e3 := hs.Y5
        rw [← hτd, ← hUd] at e2
        rw [← hτd, ← hRd, ← hUd] at e3
        have e4 := mul_le_mul_of_nonneg_left (add_le_add e2 e3) hK0
        have e5 : K * (U * R + R * U) = 2 * (K * R * U) := by ring
        rw [e5] at e4
        exact e4.trans_eq (by ring)
      have hny1 : ‖y' - y‖ ≤ 1 := hny.trans hs.Ksmall
      have hd := hD a b ha hb y y' w w' hny1
      show ‖(R ^ 3)⁻¹ * mkr_G P.φ a b y' w' - (R ^ 3)⁻¹ * mkr_G P.φ a b y w‖ ≤ _
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (R ^ 3)⁻¹), Real.norm_eq_abs]
      have h2 : ‖y' - y‖ + b * ‖w' - w‖ ≤ 4 * K * R := by linarith
      refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left h2
        (mul_nonneg hCD (pow_nonneg (mkr_jbi_pos _).le _)))) (by positivity)).trans ?_
      have h3 := mul_le_mul_of_nonneg_left (hyW x hx u)
        (show 0 ≤ CD * (4 * K) * R by positivity)
      exact le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
    have hHi : Integrable (H x) μ := ((hHc x).integrableOn_Icc (a := F.α) (b := F.θ)).mono_set Ioc_subset_Icc_self
    have hHci : Integrable Hc μ := (hHcc.integrableOn_Icc (a := F.α) (b := F.θ)).mono_set Ioc_subset_Icc_self
    beta_reduce
    rw [hL, show q * I x = q * ∫ u, H x u ∂μ from rfl, ← mul_sub, ← integral_sub hHci hHi, abs_mul,
      abs_of_nonneg hq0, hBw, ← Real.norm_eq_abs]
    have h1 : ‖∫ u, (Hc u - H x u) ∂μ‖ ≤ (CD * (4 * K) * 42 ^ 3 * R) * ∫ u, W u ∂μ := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hWi.const_mul _) (ae_of_all _ fun u => hdiff u)
    refine (mul_le_mul_of_nonneg_left h1 hq0).trans ?_
    have h2 : 0 ≤ R * (q * ∫ u, W u ∂μ) := mul_nonneg hR.le (mul_nonneg hq0 (integral_nonneg hW0))
    have h3 : CD * (4 * K) * 42 ^ 3 ≤ C := le_add_of_nonneg_left (by positivity)
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h3 h2).trans_eq (by ring))

end ChaosF.S7
