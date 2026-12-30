module

public import RieszChaos.ProofsB.Lead.LkiA

@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
  RieszChaos.ProofsB.M6 RieszChaos.ProofsB.SoftGrad
open scoped Interval InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB

theorem lki_canon_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s t t' : ℝ, 0 ≤ s → s ≤ t → t ≤ t' → t' ≤ T0 →
      ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z'|
          ≤ C * (t' - t) / softCutoffScale σ N ^ 2 := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨C1, hC10, hC1⟩ := m4_Kx_bound hf hΦf hT0 hχ
  obtain ⟨CR, hCR0, hCR⟩ := K_rowcol_real_uniform hb hΦ
  obtain ⟨CP, hCP0, hCP⟩ := canonP_uniform_bound hb hΦ
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hC0 : 0 ≤ 2 * Real.exp (4 * (CR + 1) * T0) * (2 * C1 + 2 * CR * CP) := by
    have := mul_nonneg hCR0 hCP0
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)
  refine ⟨2 * Real.exp (4 * (CR + 1) * T0) * (2 * C1 + 2 * CR * CP), hC0, ?_⟩
  intro N hN s t t' hs0 hst htt' ht' z z'
  have hNpos : 0 < N := by omega
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) hNpos
  have hd1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  have hdCP0 : 0 ≤ CP := hCP0
  have hsoft : ∀ r : ℝ, 0 ≤ r → r ≤ t' → r ∈ softTimeInterval T0 :=
    fun r h0 h1 => ⟨h0, by linarith⟩
  have hT' : t' ∈ softTimeInterval T0 := ⟨by linarith, ht'⟩
  have htS : t ∈ softTimeInterval T0 := ⟨by linarith, by linarith⟩
  have hsS : s ∈ softTimeInterval T0 := ⟨hs0, by linarith⟩
  have hd1' : ∀ d : ℝ, d = softCutoffScale σ N → 0 < d ∧ d ≤ 1 :=
    fun d hd => ⟨hd ▸ hd0, hd ▸ hd1⟩
  obtain ⟨d, hdef⟩ : ∃ d : ℝ, d = softCutoffScale σ N := ⟨_, rfl⟩
  have hd0' : 0 < d := hdef ▸ hd0
  have hd1'' : d ≤ 1 := hdef ▸ hd1
  rw [← hdef]
  -- uniform bounds
  have hKb : ∀ r ∈ softTimeInterval T0, ∀ w w' : Phase,
      |canonK χ d f Φ r w w'| ≤ C1 / d ^ 2 := fun r hr w w' => hC1 d hd0' hd1'' r hr w w'
  have hKc : ∀ r ∈ softTimeInterval T0, ∀ z'' : Phase,
      Continuous (fun w : Phase => canonK χ d f Φ r w z'') :=
    fun r hr z'' => lki_K_cont hf hΦf hT0 hχ hd0' hr z''
  have hPb : ∀ r ∈ softTimeInterval T0, ∀ τ ∈ softTimeInterval T0, ∀ w w' : Phase,
      |m6CanonP hb hΦ N r τ w w'| ≤ CP / d := by
    intro r hr τ hτ w w'
    have := hCP N hN r hr τ hτ w w'
    rw [hdef]; exact this
  have hcol : ∀ r ∈ softTimeInterval T0, ∀ z'' : Phase,
      ∫ w : Phase, |canonK χ d f Φ r w z''| ∂(vlasovMeasure f 0) ≤ CR :=
    fun r hr z'' => (hCR d hd0' r hr).2 z''
  have hdCP : 0 ≤ CP / d := div_nonneg hCP0 hd0'.le
  -- the Volterra increment as a function of the start time
  let Qf : ℝ → Phase → Phase → ℝ := fun r w w' =>
    m6CanonP hb hΦ N r t' w w' - m6CanonP hb hΦ N r t w w'
  let A₀ : ℝ := (t' - t) * (2 * C1 / d ^ 2 + 2 * CR * (CP / d))
  have hA0 : 0 ≤ A₀ := by
    apply mul_nonneg (by linarith)
    have h1 : 0 ≤ 2 * C1 / d ^ 2 := div_nonneg (by linarith) (sq_nonneg d)
    have h2 : 0 ≤ 2 * CR * (CP / d) := mul_nonneg (by linarith) hdCP
    linarith
  -- boundedness of Qf
  have hbd : ∀ u ∈ Set.Icc (0:ℝ) t, ∀ z1 z2 : Phase, |Qf u z1 z2| ≤ 2 * (CP / d) := by
    intro u hu z1 z2
    have huS : u ∈ softTimeInterval T0 := hsoft u hu.1 (by linarith [hu.2])
    have h1 := hPb u huS t' hT' z1 z2
    have h2 := hPb u huS t htS z1 z2
    have := abs_sub (m6CanonP hb hΦ N u t' z1 z2) (m6CanonP hb hΦ N u t z1 z2)
    show |m6CanonP hb hΦ N u t' z1 z2 - m6CanonP hb hΦ N u t z1 z2| ≤ _
    linarith
  -- the one-step estimate
  have hstep : ∀ M : ℝ, 0 ≤ M →
      (∀ r ∈ Set.Icc (0:ℝ) t, ∀ w w' : Phase,
        |Qf r w w'| ≤ M * Real.exp (4 * (CR + 1) * (t - r))) →
      ∀ u ∈ Set.Icc (0:ℝ) t, ∀ z1 z2 : Phase,
        |Qf u z1 z2| ≤ A₀ + (2 * CR * M / (4 * (CR + 1))) * Real.exp (4 * (CR + 1) * (t - u)) := by
    intro M hM hdomM u hu z1 z2
    have hut : u ≤ t := hu.2
    have huS : u ∈ softTimeInterval T0 := hsoft u hu.1 (by linarith [hu.2])
    have hdec := m6CanonP_diff_decomp hb hΦ hN huS htS hT' hut htt' z1 z2
    rw [← hdef] at hdec
    change |m6CanonP hb hΦ N u t' z1 z2 - m6CanonP hb hΦ N u t z1 z2| ≤ _
    rw [hdec]
    have hl0 : (0:ℝ) < 4 * (CR + 1) := by linarith
    have htt0 : 0 ≤ t' - t := by linarith
    -- boundary term from the source on [t, t']
    have hBt : |∫ x in t..t', bSourceKernel χ d f Φ x z1 z2| ≤ (2 * C1 / d ^ 2) * (t' - t) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
        (f := fun x => bSourceKernel χ d f Φ x z1 z2) (C := 2 * C1 / d ^ 2) (by
          intro x hx
          rw [Set.uIoc_of_le htt'] at hx
          have hxS : x ∈ softTimeInterval T0 := hsoft x (by linarith [hx.1]) hx.2
          rw [Real.norm_eq_abs]
          have e1 := hKb x hxS z1 z2
          have e2 := hKb x hxS z2 z1
          have hh : bSourceKernel χ d f Φ x z1 z2 =
              canonK χ d f Φ x z1 z2 + canonK χ d f Φ x z2 z1 := rfl
          rw [hh]
          have h2 : 2 * C1 / d ^ 2 = C1 / d ^ 2 + C1 / d ^ 2 := by ring
          rw [h2]
          exact (abs_add_le _ _).trans (add_le_add e1 e2))
      rw [Real.norm_eq_abs, abs_of_nonneg htt0] at h
      exact h
    -- boundary adjoint composition with P(., t') on [t, t']
    have hJ1 : |∫ x in t..t', adjCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2| ≤ (CR * (CP / d)) * (t' - t) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
        (f := fun x => adjCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
          (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2) (C := CR * (CP / d)) (by
          intro x hx
          rw [Set.uIoc_of_le htt'] at hx
          have hxS : x ∈ softTimeInterval T0 := hsoft x (by linarith [hx.1]) hx.2
          rw [Real.norm_eq_abs]
          exact lki_adj_abs (μ := vlasovMeasure f 0) (canonK χ d f Φ)
            (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2 hCR0 hdCP
            (hKc x hxS z1) (lki_P_cont_w hb hΦ hN x t' z2)
            (fun w => hKb x hxS w z1) (hcol x hxS z1)
            (fun w => hPb x hxS t' hT' w z2))
      rw [Real.norm_eq_abs, abs_of_nonneg htt0] at h
      exact h
    -- boundary right composition with P(., t') on [t, t']
    have hJ2 : |∫ x in t..t', rightCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2| ≤ (CR * (CP / d)) * (t' - t) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
        (f := fun x => rightCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
          (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2) (C := CR * (CP / d)) (by
          intro x hx
          rw [Set.uIoc_of_le htt'] at hx
          have hxS : x ∈ softTimeInterval T0 := hsoft x (by linarith [hx.1]) hx.2
          rw [Real.norm_eq_abs]
          exact lki_right_abs (μ := vlasovMeasure f 0) (canonK χ d f Φ)
            (fun r w w' => m6CanonP hb hΦ N r t' w w') x z1 z2 hCR0 hdCP
            (hKc x hxS z2) (lki_P_cont_z hb hΦ hN x t' z1)
            (fun w => hKb x hxS w z2) (hcol x hxS z2)
            (fun w => hPb x hxS t' hT' z1 w))
      rw [Real.norm_eq_abs, abs_of_nonneg htt0] at h
      exact h
    -- Gronwall pieces on [u, t]
    set M' : ℝ := CR * M / (4 * (CR + 1)) with hM'
    have hgint : ∫ x in u..t, CR * (M * Real.exp (4 * (CR + 1) * (t - x)))
        = CR * M * ((Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hE := m4_exp_integral_right (b := 4 * (CR + 1)) hut
      have hI : ∫ x in u..t, Real.exp (4 * (CR + 1) * (t - x))
          = (Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1)) := by
        rw [eq_div_iff hl0.ne']
        rw [mul_comm]; exact hE
      rw [hI]; ring
    have hI1 : |∫ x in u..t, adjCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w' - m6CanonP hb hΦ N r t w w') x z1 z2|
        ≤ CR * M * ((Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1))) := by
      rw [← hgint, ← Real.norm_eq_abs]
      have hcont : Continuous (fun x : ℝ => CR * (M * Real.exp (4 * (CR + 1) * (t - x)))) := by
        fun_prop
      refine intervalIntegral.norm_integral_le_of_norm_le hut
        (ae_of_all _ fun x hx => ?_)
        (hcont.intervalIntegrable _ _)
      have hxI : x ∈ Set.Icc (0:ℝ) t := ⟨by linarith [hu.1, hx.1], hx.2⟩
      have hxS : x ∈ softTimeInterval T0 := hsoft x hxI.1 (by linarith [hxI.2])
      rw [Real.norm_eq_abs]
      exact lki_adj_abs (μ := vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w' - m6CanonP hb hΦ N r t w w') x z1 z2 hCR0
        (mul_nonneg hM (Real.exp_pos _).le)
        (hKc x hxS z1)
        ((lki_P_cont_w hb hΦ hN x t' z2).sub (lki_P_cont_w hb hΦ hN x t z2))
        (fun w => hKb x hxS w z1) (hcol x hxS z1)
        (fun w => hdomM x hxI w z2)
    have hI2 : |∫ x in u..t, rightCompKernel (vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w' - m6CanonP hb hΦ N r t w w') x z1 z2|
        ≤ CR * M * ((Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1))) := by
      rw [← hgint, ← Real.norm_eq_abs]
      have hcont : Continuous (fun x : ℝ => CR * (M * Real.exp (4 * (CR + 1) * (t - x)))) := by
        fun_prop
      refine intervalIntegral.norm_integral_le_of_norm_le hut
        (ae_of_all _ fun x hx => ?_) (hcont.intervalIntegrable _ _)
      have hxI : x ∈ Set.Icc (0:ℝ) t := ⟨by linarith [hu.1, hx.1], hx.2⟩
      have hxS : x ∈ softTimeInterval T0 := hsoft x hxI.1 (by linarith [hxI.2])
      rw [Real.norm_eq_abs]
      exact lki_right_abs (μ := vlasovMeasure f 0) (canonK χ d f Φ)
        (fun r w w' => m6CanonP hb hΦ N r t' w w' - m6CanonP hb hΦ N r t w w') x z1 z2 hCR0
        (mul_nonneg hM (Real.exp_pos _).le)
        (hKc x hxS z2)
        ((lki_P_cont_z hb hΦ hN x t' z1).sub (lki_P_cont_z hb hΦ hN x t z1))
        (fun w => hKb x hxS w z2) (hcol x hxS z2)
        (fun w => hdomM x hxI z1 w)
    have hnn : 0 ≤ 2 * CR * M / (4 * (CR + 1)) :=
      div_nonneg (by have := mul_nonneg hCR0 hM; linarith) hl0.le
    have hEx : (2 * CR * M / (4 * (CR + 1))) * (Real.exp (4 * (CR + 1) * (t - u)) - 1)
        ≤ (2 * CR * M / (4 * (CR + 1))) * Real.exp (4 * (CR + 1) * (t - u)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    have hsplit : (2 * CR * M / (4 * (CR + 1))) * (Real.exp (4 * (CR + 1) * (t - u)) - 1)
        = CR * M * ((Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1)))
          + CR * M * ((Real.exp (4 * (CR + 1) * (t - u)) - 1) / (4 * (CR + 1))) := by
      ring
    have hA₀' : A₀ = (2 * C1 / d ^ 2) * (t' - t) + 2 * ((CR * (CP / d)) * (t' - t)) := by
      simp only [A₀]; ring
    rw [hA₀']
    refine (lki_abs5 _ _ _ _ _).trans ?_
    linarith [hBt, hJ1, hJ2, hI1, hI2, hEx, hsplit]
  have hG := lki_gronwall (Qf := Qf) (t := t) (A₀ := A₀) (CR := CR) (CQ := 2 * (CP / d))
    (by linarith) hA0 hCR0 hbd hstep
  have hE0 : 0 ≤ 2 * Real.exp (4 * (CR + 1) * T0) := by
    have := Real.exp_pos (4 * (CR + 1) * T0); linarith
  have hfin := hG s ⟨hs0, hst⟩ z z'
  have hTs : 4 * (CR + 1) * (t - s) ≤ 4 * (CR + 1) * T0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hin : 2 * C1 / d ^ 2 + 2 * CR * (CP / d) ≤ (2 * C1 + 2 * CR * CP) / d ^ 2 := by
    have hh : CP / d ≤ CP / d ^ 2 :=
      div_le_div_of_nonneg_left hCP0 (pow_pos hd0' 2) (by nlinarith)
    have h3 : 2 * CR * (CP / d) ≤ 2 * CR * (CP / d ^ 2) :=
      mul_le_mul_of_nonneg_left hh (by linarith)
    have h4 : (2 * C1 + 2 * CR * CP) / d ^ 2 = 2 * C1 / d ^ 2 + 2 * CR * (CP / d ^ 2) := by
      ring
    rw [h4]; linarith
  have key : 2 * A₀ * Real.exp (4 * (CR + 1) * T0) ≤
      2 * Real.exp (4 * (CR + 1) * T0) * (2 * C1 + 2 * CR * CP) * (t' - t) / d ^ 2 := by
    have h1 : 2 * A₀ * Real.exp (4 * (CR + 1) * T0) =
        (2 * Real.exp (4 * (CR + 1) * T0)) *
          ((t' - t) * (2 * C1 / d ^ 2 + 2 * CR * (CP / d))) := by
      simp only [A₀]; ring
    have h2 : (2 * Real.exp (4 * (CR + 1) * T0)) *
          ((t' - t) * (2 * C1 / d ^ 2 + 2 * CR * (CP / d))) ≤
        (2 * Real.exp (4 * (CR + 1) * T0)) * ((t' - t) * ((2 * C1 + 2 * CR * CP) / d ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (by linarith)) hE0
    have h3 : (2 * Real.exp (4 * (CR + 1) * T0)) * ((t' - t) * ((2 * C1 + 2 * CR * CP) / d ^ 2))
        = 2 * Real.exp (4 * (CR + 1) * T0) * (2 * C1 + 2 * CR * CP) * (t' - t) / d ^ 2 := by
      ring
    linarith
  calc |m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z'|
      = |Qf s z z'| := rfl
    _ ≤ 2 * A₀ * Real.exp (4 * (CR + 1) * (t - s)) := hfin
    _ ≤ 2 * A₀ * Real.exp (4 * (CR + 1) * T0) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTs) (by linarith)
    _ ≤ _ := key

end RieszChaos.ProofsB
