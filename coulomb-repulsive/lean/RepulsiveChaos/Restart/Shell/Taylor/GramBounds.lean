module

public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Restart.Shell.Taylor.GradBound
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive
public import RepulsiveChaos.Restart.Shell.Taylor.Visit
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Shell.Symm

/-! GG4: sup, row and Gram bounds for the shell gradient, from ST9 (pointwise gradient bound),
ST2 (visit bound), ST3 (visit mean), GG0 (symmetry of the visit weight) and GG1 (measurability). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Scalar identity for the normalised shell ratio `U/ell`. -/
lemma gg4_q_eq (N L r core : ℝ) (hN : 0 < N) (hL : 0 < L) (hr : 0 < r) (hM : 0 < max r core) :
    N⁻¹ * r / (max r core)^2 / (r / L) = L / (N * (max r core)^2) := by
  have h1 := hN.ne'
  have h2 := hL.ne'
  have h3 := hr.ne'
  have h4 := hM.ne'
  field_simp

/-- Scalar bound `N (U/ell) r² ≤ L`. -/
lemma gg4_row_scalar (N L r M : ℝ) (hN : 0 < N) (hL : 0 < L) (hr : 0 < r) (hrM : r ≤ M) :
    N * (L / (N * M^2)) * r^2 ≤ L := by
  have hM : 0 < M := lt_of_lt_of_le hr hrM
  have h1 : N * (L / (N * M^2)) * r^2 = L * (r^2 / M^2) := by
    have := hN.ne'
    have := hM.ne'
    field_simp
  have h2 : r^2 / M^2 ≤ 1 := by
    rw [div_le_one (pow_pos hM 2)]
    nlinarith
  calc N * (L / (N * M^2)) * r^2 = L * (r^2 / M^2) := h1
    _ ≤ L * 1 := mul_le_mul_of_nonneg_left h2 hL.le
    _ = L := mul_one L

/-- Scalar bound `U/ell ≤ coreM · L`. -/
lemma gg4_q_le (N L core M : ℝ) (hN : 0 < N) (hL : 0 < L) (hc : 0 < core) (hM : core ≤ M) :
    L / (N * M^2) ≤ N⁻¹ / core^2 * L := by
  have hM2 : core^2 ≤ M^2 := pow_le_pow_left₀ hc.le hM 2
  have hpos : 0 < N * core^2 := mul_pos hN (pow_pos hc 2)
  calc L / (N * M^2) ≤ L / (N * core^2) :=
        div_le_div_of_nonneg_left hL.le hpos (mul_le_mul_of_nonneg_left hM2 hN.le)
    _ = N⁻¹ / core^2 * L := by
        have := hN.ne'
        have := hc.ne'
        field_simp

/-- (GG4) Conjuncts 3 to 6 of `shell_gradient_gram`: sup bound `C U/ell`, row integrals,
Gram sup bound and Gram row integral. -/
theorem shell_gradient_gram_bounds (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ z z', ‖shellGradient δ N late sh f φ t z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖shellGradient δ N late sh f φ t z z'‖) (markLaw f t) ∧
        Integrable (fun z' => ‖shellGradient δ N late sh f φ t z' z‖) (markLaw f t) ∧
        (N:ℝ)*((∫ z', ‖shellGradient δ N late sh f φ t z z'‖ ∂markLaw f t)+
          (∫ z', ‖shellGradient δ N late sh f φ t z' z‖ ∂markLaw f t)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ≤
        C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z) (markLaw f t) ∧
        (N:ℝ)*(∫ z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ∂markLaw f t) ≤
          C*(lagEnd δ N late)^4 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Bg, hBg, N₁, hN₁⟩ :=
    shell_gradient_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (le_refl 8)
  obtain ⟨BI, hBI, N₂, hN₂⟩ :=
    shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨B3, hB3, N₃, hN₃⟩ :=
    shell_visit_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨N₄, hN₄⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Bg*BI + 2*Bg*B3 + Bg^2*BI*B3 + Bg^2*B3^2 := ⟨_, rfl⟩
  have p0 : 0 < Bg*BI := mul_pos hBg hBI
  have p1 : 0 ≤ 2*Bg*B3 := mul_nonneg (mul_nonneg (by norm_num) hBg.le) hB3.le
  have p2 : 0 ≤ Bg^2*BI*B3 := mul_nonneg (mul_nonneg (sq_nonneg _) hBI.le) hB3.le
  have p3 : 0 ≤ Bg^2*B3^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N f φ t late sh hN hS
  have hab : max N₁ N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hcd : max N₃ N₄ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hab
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hab
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) hcd
  have hN4 : N₄ ≤ N := le_trans (le_max_right _ _) hcd
  have hr : 0 < sh.r := hS.valid.1
  have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hS.two_le)
  have hL : 0 < lagEnd δ N late := by
    unfold lagEnd avgTau radiusR
    split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have hcore : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hM : 0 < max sh.r (coreRadius δ N) := lt_of_lt_of_le hr (le_max_left _ _)
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hS.data t ht).1
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = shellU δ N sh.r / shellEll δ N late sh.r := ⟨_, rfl⟩
  have hqeq : q = lagEnd δ N late / ((N:ℝ) * (max sh.r (coreRadius δ N))^2) := by
    rw [hqdef]
    unfold shellU shellEll charge
    exact gg4_q_eq _ _ _ _ hNpos hL hr hM
  have hq0 : 0 ≤ q := by
    rw [hqeq]; exact div_nonneg hL.le (by positivity)
  have hX : (N:ℝ) * q * sh.r^2 ≤ lagEnd δ N late := by
    rw [hqeq]; exact gg4_row_scalar _ _ _ _ hNpos hL hr (le_max_left _ _)
  have hqM : q ≤ coreM δ N * lagEnd δ N late := by
    rw [hqeq]; unfold coreM charge
    exact gg4_q_le _ _ _ _ hNpos hL hcore (le_max_right _ _)
  have hcoreM0 : 0 ≤ coreM δ N := by
    unfold coreM charge; positivity
  have hIs : ∀ z z', shellVisit δ N late sh.r 8 φ t z z' = shellVisit δ N late sh.r 8 φ t z' z :=
    fun z z' => shellVisit_symm δ N late sh.r 8 φ t z z'
  have hIb : ∀ z z', 0 ≤ shellVisit δ N late sh.r 8 φ t z z' ∧
      shellVisit δ N late sh.r 8 φ t z z' ≤ BI :=
    fun z z' => ⟨(hN₂ N f φ t late sh hN2 hS z z').1, (hN₂ N f φ t late sh hN2 hS z z').2.1⟩
  -- pointwise sup bound with the visit weight
  have hgn : ∀ z z', ‖shellGradient δ N late sh f φ t z z'‖ ≤
      Bg*q*shellVisit δ N late sh.r 8 φ t z z' := by
    intro z z'
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hBg.le hq0) (hIb z z').1) ?_
    intro e
    rw [Real.norm_eq_abs]
    have h9 := hN₁ N f φ t late sh hN1 hS z z' e
    have hq' : Bg * shellU δ N sh.r * (‖e‖ / shellEll δ N late sh.r) *
        shellVisit δ N late sh.r 8 φ t z z' =
        (Bg*q*shellVisit δ N late sh.r 8 φ t z z') * ‖e‖ := by
      rw [hqdef]; ring
    linarith [h9, hq']
  -- row integrals of the visit weight
  have hmassEq : B3 * shellMass δ N late sh.r / N = B3 * lagEnd δ N late * sh.r^2 := by
    have := hNpos.ne'
    unfold shellMass; field_simp
  have hrowI : ∀ z, Integrable (fun z' => shellVisit δ N late sh.r 8 φ t z z') (markLaw f t) ∧
      ∫ z', shellVisit δ N late sh.r 8 φ t z z' ∂markLaw f t ≤ B3 * lagEnd δ N late * sh.r^2 :=
    fun z => ⟨(hN₃ N f φ t late sh hN3 hS z).1, (hN₃ N f φ t late sh hN3 hS z).2.trans_eq hmassEq⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Bg*q*(B3 * lagEnd δ N late * sh.r^2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (mul_nonneg hBg.le hq0) (mul_nonneg (mul_nonneg hB3.le hL.le) (sq_nonneg _))
  have hgm : Measurable (Function.uncurry (shellGradient δ N late sh f φ t)) :=
    hN₄ N f φ t late sh hN4 hS
  have hm1 : ∀ z, Measurable (fun z' => ‖shellGradient δ N late sh f φ t z z'‖) :=
    fun z => (hgm.comp (measurable_const.prodMk measurable_id)).norm
  have hm2 : ∀ z, Measurable (fun z' => ‖shellGradient δ N late sh f φ t z' z‖) :=
    fun z => (hgm.comp (measurable_id.prodMk measurable_const)).norm
  have hint1 : ∀ z, Integrable (fun z' => ‖shellGradient δ N late sh f φ t z z'‖) (markLaw f t) :=
    fun z => Integrable.mono' ((hrowI z).1.const_mul (Bg*q)) (hm1 z).aestronglyMeasurable
      (ae_of_all _ fun z' => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgn z z')
  have hpt2 : ∀ z z', ‖shellGradient δ N late sh f φ t z' z‖ ≤
      Bg*q*shellVisit δ N late sh.r 8 φ t z z' := by
    intro z z'
    have h := hgn z' z
    rw [hIs z' z] at h
    exact h
  have hint2 : ∀ z, Integrable (fun z' => ‖shellGradient δ N late sh f φ t z' z‖) (markLaw f t) :=
    fun z => Integrable.mono' ((hrowI z).1.const_mul (Bg*q)) (hm2 z).aestronglyMeasurable
      (ae_of_all _ fun z' => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt2 z z')
  have hA : ∀ z, ∫ z', ‖shellGradient δ N late sh f φ t z z'‖ ∂markLaw f t ≤ K := by
    intro z
    rw [hKdef]
    refine (integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _)
      ((hrowI z).1.const_mul (Bg*q)) (ae_of_all _ fun z' => hgn z z')).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrowI z).2 (mul_nonneg hBg.le hq0)
  have hB : ∀ z, ∫ z', ‖shellGradient δ N late sh f φ t z' z‖ ∂markLaw f t ≤ K := by
    intro z
    rw [hKdef]
    refine (integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _)
      ((hrowI z).1.const_mul (Bg*q)) (ae_of_all _ fun z' => hpt2 z z')).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrowI z).2 (mul_nonneg hBg.le hq0)
  have hbd : ∀ z w, ‖shellGradient δ N late sh f φ t z w‖ ≤ Bg*q*BI := fun z w =>
    (hgn z w).trans (mul_le_mul_of_nonneg_left (hIb z w).2 (mul_nonneg hBg.le hq0))
  -- conjunct 1
  have hconj1 : ∀ z z', ‖shellGradient δ N late sh f φ t z z'‖ ≤
      C*shellU δ N sh.r/shellEll δ N late sh.r := by
    intro z z'
    have e : C*shellU δ N sh.r/shellEll δ N late sh.r = C*q := by
      rw [hqdef]; ring
    rw [e]
    calc ‖shellGradient δ N late sh f φ t z z'‖ ≤ Bg*q*BI := hbd z z'
      _ = (Bg*BI)*q := by ring
      _ ≤ C*q := mul_le_mul_of_nonneg_right (by linarith) hq0
  -- conjunct 2
  have hconj2 : ∀ z, Integrable (fun z' => ‖shellGradient δ N late sh f φ t z z'‖) (markLaw f t) ∧
      Integrable (fun z' => ‖shellGradient δ N late sh f φ t z' z‖) (markLaw f t) ∧
      (N:ℝ)*((∫ z', ‖shellGradient δ N late sh f φ t z z'‖ ∂markLaw f t)+
          (∫ z', ‖shellGradient δ N late sh f φ t z' z‖ ∂markLaw f t)) ≤
          C*(lagEnd δ N late)^2 := by
    intro z
    refine ⟨hint1 z, hint2 z, ?_⟩
    calc (N:ℝ)*((∫ z', ‖shellGradient δ N late sh f φ t z z'‖ ∂markLaw f t)+
          (∫ z', ‖shellGradient δ N late sh f φ t z' z‖ ∂markLaw f t))
        ≤ N*(K+K) := mul_le_mul_of_nonneg_left (add_le_add (hA z) (hB z)) hNpos.le
      _ = (2*Bg*B3*lagEnd δ N late)*((N:ℝ)*q*sh.r^2) := by rw [hKdef]; ring
      _ ≤ (2*Bg*B3*lagEnd δ N late)*lagEnd δ N late :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBg.le)
            hB3.le) hL.le)
      _ = (2*Bg*B3)*(lagEnd δ N late)^2 := by ring
      _ ≤ C*(lagEnd δ N late)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- conjunct 3: Gram sup bound
  have hW : ∀ z z', ∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
      ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t ≤
      (Bg*q)*(Bg*q*BI)*(B3 * lagEnd δ N late * sh.r^2) := by
    intro z z'
    have hpt : ∀ w, ‖shellGradient δ N late sh f φ t z w‖ *
        ‖shellGradient δ N late sh f φ t z' w‖ ≤
        (Bg*q)*(Bg*q*BI)*shellVisit δ N late sh.r 8 φ t z w := by
      intro w
      calc ‖shellGradient δ N late sh f φ t z w‖ * ‖shellGradient δ N late sh f φ t z' w‖
          ≤ (Bg*q*shellVisit δ N late sh.r 8 φ t z w)*(Bg*q*BI) :=
            mul_le_mul (hgn z w) (hbd z' w) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hBg.le hq0) (hIb z w).1)
        _ = (Bg*q)*(Bg*q*BI)*shellVisit δ N late sh.r 8 φ t z w := by ring
    calc ∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
          ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t
        ≤ ∫ w, (Bg*q)*(Bg*q*BI)*shellVisit δ N late sh.r 8 φ t z w ∂markLaw f t :=
          integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            ((hrowI z).1.const_mul ((Bg*q)*(Bg*q*BI))) (ae_of_all _ hpt)
      _ = (Bg*q)*(Bg*q*BI)*∫ w, shellVisit δ N late sh.r 8 φ t z w ∂markLaw f t :=
          integral_const_mul _ _
      _ ≤ (Bg*q)*(Bg*q*BI)*(B3 * lagEnd δ N late * sh.r^2) :=
          mul_le_mul_of_nonneg_left (hrowI z).2
            (mul_nonneg (mul_nonneg hBg.le hq0) (mul_nonneg (mul_nonneg hBg.le hq0) hBI.le))
  have hT : (N:ℝ)*q^2*sh.r^2*lagEnd δ N late ≤ coreM δ N * lagEnd δ N late^3 := by
    calc (N:ℝ)*q^2*sh.r^2*lagEnd δ N late = (q*lagEnd δ N late)*((N:ℝ)*q*sh.r^2) := by ring
      _ ≤ (q*lagEnd δ N late)*lagEnd δ N late := mul_le_mul_of_nonneg_left hX
          (mul_nonneg hq0 hL.le)
      _ = q*lagEnd δ N late^2 := by ring
      _ ≤ (coreM δ N * lagEnd δ N late)*lagEnd δ N late^2 :=
          mul_le_mul_of_nonneg_right hqM (sq_nonneg _)
      _ = coreM δ N * lagEnd δ N late^3 := by ring
  have hCgram : Bg^2*BI*B3 ≤ C := by linarith
  have hconj3 : ∀ z z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ≤
      C*coreM δ N*(lagEnd δ N late)^3 := by
    intro z z'
    unfold gradGram
    calc (N:ℝ) * ∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
          ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t
        ≤ (N:ℝ) * ((Bg*q)*(Bg*q*BI)*(B3 * lagEnd δ N late * sh.r^2)) :=
          mul_le_mul_of_nonneg_left (hW z z') hNpos.le
      _ = (Bg^2*BI*B3) * ((N:ℝ)*q^2*sh.r^2*lagEnd δ N late) := by ring
      _ ≤ (Bg^2*BI*B3) * (coreM δ N * lagEnd δ N late^3) :=
          mul_le_mul_of_nonneg_left hT p2
      _ = (Bg^2*BI*B3) * coreM δ N * lagEnd δ N late^3 := by ring
      _ ≤ C * coreM δ N * lagEnd δ N late^3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgram hcoreM0)
            (pow_nonneg hL.le 3)
  -- conjunct 4: Gram row integral
  have hG0 : ∀ z z', 0 ≤ gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' := by
    intro z z'
    unfold gradGram
    exact mul_nonneg hNpos.le (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hGm : ∀ z, Measurable (gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z) := by
    intro z
    have hF : StronglyMeasurable (fun p : Phase × Phase =>
        ‖shellGradient δ N late sh f φ t z p.2‖ * ‖shellGradient δ N late sh f φ t p.1 p.2‖) :=
      (((hgm.comp (measurable_const.prodMk measurable_snd)).norm).mul hgm.norm).stronglyMeasurable
    have hI' := hF.integral_prod_right' (ν := markLaw f t)
    unfold gradGram
    exact hI'.measurable.const_mul (N:ℝ)
  have hGint : ∀ z, Integrable (gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z)
      (markLaw f t) := fun z =>
    Integrable.mono' (integrable_const (C*coreM δ N*(lagEnd δ N late)^3)) (hGm z).aestronglyMeasurable
      (ae_of_all _ fun z' => by
        rw [Real.norm_of_nonneg (hG0 z z')]; exact hconj3 z z')
  have hInner : ∀ z w, ∫ z', ‖shellGradient δ N late sh f φ t z w‖ *
      ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t ≤
      ‖shellGradient δ N late sh f φ t z w‖ * K := by
    intro z w
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _)
  have hsw : ∀ z, ∫ z', (∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
      ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t =
      ∫ w, (∫ z', ‖shellGradient δ N late sh f φ t z w‖ *
      ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t := by
    intro z
    apply integral_integral_swap
    have hFm : Measurable (fun p : Phase × Phase =>
        ‖shellGradient δ N late sh f φ t z p.2‖ * ‖shellGradient δ N late sh f φ t p.1 p.2‖) :=
      ((hgm.comp (measurable_const.prodMk measurable_snd)).norm).mul hgm.norm
    refine Integrable.of_bound hFm.aestronglyMeasurable ((Bg*q*BI)*(Bg*q*BI)) (ae_of_all _ fun p => ?_)
    show ‖‖shellGradient δ N late sh f φ t z p.2‖ * ‖shellGradient δ N late sh f φ t p.1 p.2‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (hbd z p.2) (hbd p.1 p.2) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hBg.le hq0) hBI.le)
  have hdbl : ∀ z, ∫ z', (∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
      ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t ≤ K*K := by
    intro z
    rw [hsw z]
    calc ∫ w, (∫ z', ‖shellGradient δ N late sh f φ t z w‖ *
          ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t
        ≤ ∫ w, ‖shellGradient δ N late sh f φ t z w‖ * K ∂markLaw f t :=
          integral_mono_of_nonneg
            (ae_of_all _ fun w => integral_nonneg fun z' => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            ((hint1 z).mul_const K) (ae_of_all _ (hInner z))
      _ = (∫ w, ‖shellGradient δ N late sh f φ t z w‖ ∂markLaw f t) * K := integral_mul_const _ _
      _ ≤ K*K := mul_le_mul_of_nonneg_right (hA z) hK0
  have hNK : (N:ℝ)*K ≤ Bg*B3*lagEnd δ N late^2 := by
    rw [hKdef]
    calc (N:ℝ)*(Bg*q*(B3 * lagEnd δ N late * sh.r^2)) = (Bg*B3*lagEnd δ N late)*((N:ℝ)*q*sh.r^2) := by
          ring
      _ ≤ (Bg*B3*lagEnd δ N late)*lagEnd δ N late :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg hBg.le hB3.le) hL.le)
      _ = Bg*B3*lagEnd δ N late^2 := by ring
  have hNK0 : 0 ≤ (N:ℝ)*K := mul_nonneg hNpos.le hK0
  have hconj4 : ∀ z, (N:ℝ)*(∫ z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z'
      ∂markLaw f t) ≤ C*(lagEnd δ N late)^4 := by
    intro z
    have hGI : ∫ z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ∂markLaw f t =
        (N:ℝ) * ∫ z', (∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
          ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t := by
      unfold gradGram
      rw [integral_const_mul]
    rw [hGI]
    calc (N:ℝ)*((N:ℝ) * ∫ z', (∫ w, ‖shellGradient δ N late sh f φ t z w‖ *
          ‖shellGradient δ N late sh f φ t z' w‖ ∂markLaw f t) ∂markLaw f t)
        ≤ (N:ℝ)*((N:ℝ)*(K*K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdbl z) hNpos.le) hNpos.le
      _ = ((N:ℝ)*K)*((N:ℝ)*K) := by ring
      _ ≤ (Bg*B3*lagEnd δ N late^2)*(Bg*B3*lagEnd δ N late^2) :=
          mul_le_mul hNK hNK hNK0 (mul_nonneg (mul_nonneg hBg.le hB3.le) (sq_nonneg _))
      _ = Bg^2*B3^2*(lagEnd δ N late)^4 := by ring
      _ ≤ C*(lagEnd δ N late)^4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL.le 4)
  exact ⟨hconj1, fun z => ⟨hint1 z, hint2 z, hconj2 z |>.2.2⟩, hconj3,
    fun z => ⟨hGint z, hconj4 z⟩⟩

end RepulsiveChaos
