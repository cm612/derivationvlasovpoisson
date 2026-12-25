module

public import RepulsiveChaos.Stress.Chord.CorrectionSplit
public import RepulsiveChaos.Stress.Chord.CorrectionPointwise
public import RepulsiveChaos.Stress.Chord.CorrectionBudgets
public import RepulsiveChaos.Stress.Chord.Budget

/-! # Part F-IV. Assembly of the family bound (F20) and the pair correction bound (F21). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set Filter Topology
open scoped ENNReal

section F20helpers
variable {n d : ℕ}

theorem remA_eq_integral (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) :
    remA p a P H τ φ b i j = ell p H *
      ∫ u in Icc (0 : ℝ) 1, pairWt a H b i j u τ * chordK a P H τ b φ i j u := by
  unfold remA pairWt
  congr 1
  have e : (fun u => stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      chiU a H b i j u τ * chordK a P H τ b φ i j u) =
      fun u => (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j)) *
        (chiU a H b i j u τ * chordK a P H τ b φ i j u) :=
    funext fun u => by ring
  rw [e, integral_const_mul]

theorem remA_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    (i j : Fin n) {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) :
    ContinuousOn (fun τ => remA p a P H τ φ b i j) (Icc 0 (H * s)) := by
  have hf := pairWt_chordK_continuousOn p a ha P hH hs b i j hφ
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hcont : ContinuousOn (fun τ => ∫ u in Icc (0 : ℝ) 1,
      pairWt a H b i j u τ * chordK a P H τ b φ i j u) (Icc 0 (H * s)) := by
    apply continuousOn_of_dominated (bound := fun _ => M)
    · intro τ hτ
      have hc : ContinuousOn (fun u => pairWt a H b i j u τ * chordK a P H τ b φ i j u)
          (Icc (0 : ℝ) 1) := by
        have h2 := hf.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hτ, hu⟩)
        exact h2
      exact hc.aestronglyMeasurable measurableSet_Icc
    · intro τ hτ
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hM (τ, u) ⟨hτ, hu⟩
    · exact integrable_const M
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have h2 := hf.comp (continuousOn_id.prodMk continuousOn_const)
        (fun τ hτ => ⟨hτ, hu⟩)
      exact h2
  have e : (fun τ => remA p a P H τ φ b i j) = fun τ => ell p H *
      ∫ u in Icc (0 : ℝ) 1, pairWt a H b i j u τ * chordK a P H τ b φ i j u :=
    funext fun τ => remA_eq_integral p a P H τ φ b i j
  rw [e]
  exact continuousOn_const.mul hcont

theorem remE_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) :
    0 ≤ remE a H b i τ := by
  unfold remE wtI frameChi
  exact div_nonneg (mul_nonneg (mul_nonneg (velocityWeight_facts.2.1 _).1.le (by positivity))
    (norm_nonneg _)) (sq_nonneg H)

theorem extDeriv_abs_le (K : ℝ) (hK0 : 0 ≤ K) {n : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d) (b : Frame) (hφ : AdmissibleTest (c.test b)) :
    |extDeriv p a P H τ c b| ≤ (4 * K + 4) * ∑ i, remE a H b i τ := by
  unfold extDeriv
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hG : ‖gradient (c.test b) (frameZ a P H τ b i)‖ ≤ 1 := norm_gradient_le hφ _
  have hF := locA_fderiv_bound K hK0 P b (scaledV a H τ i) ((H ^ 2)⁻¹ • a.f (τ / H) i)
  have hn : ‖(H ^ 2)⁻¹ • a.f (τ / H) i‖ = ‖a.f (τ / H) i‖ / H ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  calc ‖fderiv ℝ (locA P b) (scaledV a H τ i) ((H ^ 2)⁻¹ • a.f (τ / H) i)‖ *
        ‖gradient (c.test b) (frameZ a P H τ b i)‖
      ≤ ((4 * K + 4) * velocityWeight (scaledV a H τ i - frameVec b) *
          (1 + ‖scaledV a H τ i - frameVec b‖) * ‖(H ^ 2)⁻¹ • a.f (τ / H) i‖) * 1 :=
        mul_le_mul hF hG (norm_nonneg _) (by
          have := hF
          exact (norm_nonneg _).trans this)
    _ = (4 * K + 4) * remE a H b i τ := by
        rw [hn]
        unfold remE wtI frameChi
        ring

end F20helpers


section F20
variable {n d : ℕ}

theorem remA_eq_mu (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) :
    remA p a P H τ φ b i j = ell p H * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      ∫ u in Icc (0 : ℝ) 1, velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
        chordK a P H τ b φ i j u) := by
  rw [remA_eq_integral]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext u
  simp only [pairWt, chiU, Vu]
  ring

/-- The FTC for `Φ_b` on `[0, H s]` (from F12 and `ac_ftc`). -/
theorem corrDeriv_ftc
    (hci : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
      {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j),
      AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
        (ciDeriv p a P H τ (c.test b) b i j) τ)
    {p : StressParams} {a : StressPaths n} (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) :
    IntegrableOn (fun τ => corrDeriv p a P H τ c b) (Icc 0 (H * s)) ∧
    ∫ τ in Icc 0 (H * s), corrDeriv p a P H τ c b =
      corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b := by
  have hH0 := speedScale_pos hH
  have hHs : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  obtain ⟨hAC, hD⟩ := corrPhi_ac_deriv hci p a ha P hH hs c hc hb
  obtain ⟨hI, hEq⟩ := ac_ftc hHs hAC hD
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hHs).1 hI, ?_⟩
  rw [integral_Icc_zero_eq _ hHs]
  exact hEq

theorem family_integral_le
    (hci : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
      {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j),
      AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
        (ciDeriv p a P H τ (c.test b) b i j) τ)
    (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
        ∑ b ∈ c.frames, (corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b) +
          |transitionIntegral p a P H s c| + alpha * (actionFamily p a P H s c).toReal +
          Ca * chordBudgetU p a P H s c +
          C * ((∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j) +
            (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
              (remC p a H τ b i j + remD p a H τ b i j)) +
            (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, remE a H b i τ)) := by
  obtain ⟨Ca, C7, hCa, hC7, hF7⟩ := pair_pressure_le alpha halpha
  obtain ⟨K, hK0, -⟩ := vw_const
  refine ⟨Ca, C7 + (4 * K + 4), hCa, by linarith, ?_⟩
  intro n d p a ha P H s hH hs c hc
  have hH1 : 1 ≤ H := by obtain ⟨_, _, h, _⟩ := hH; exact h
  have hH0 : 0 < H := speedScale_pos hH
  have hHs : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hpos : ∀ τ ∈ Icc 0 (H * s), ∀ i j : Fin n, i ≠ j → 0 < scaledR a H τ i j :=
    fun τ hτ i j hij => scaledR_pos_of_mem ha hH hs hij hτ
  set Ad : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, actionDensity p a P H τ b (c.test b) with hAd
  set CD : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, corrDeriv p a P H τ c b with hCD
  set TT : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    transitionIntegrand p a P H τ c b i j with hTT
  set RA : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    remA p a P H τ (c.test b) b i j with hRA
  set RB : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j with hRB
  set RCD : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    (remC p a H τ b i j + remD p a H τ b i j) with hRCD
  set RE : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, remE a H b i τ with hRE
  set KK : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, kineticTerm a P H τ b (c.test b) i with hKK
  set Pr : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    pressureTerm p a P H τ b (c.test b) i j with hPr
  set PD : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    pairDeriv p a P H τ c b i j with hPD
  set EX : ℝ → ℝ := fun τ => ∑ b ∈ c.frames, extDeriv p a P H τ c b with hEX
  -- pointwise bound
  have hpt : ∀ τ ∈ Icc 0 (H * s), Ad τ ≤ CD τ - TT τ + alpha * Ad τ + Ca * RA τ +
      (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ) := by
    intro τ hτ
    have hF : Pr τ ≤ PD τ - TT τ + alpha * Pr τ + Ca * RA τ + C7 * (RB τ + RCD τ) := by
      have hsum : ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b (c.test b) i j ≤
          ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
            (pairDeriv p a P H τ c b i j - transitionIntegrand p a P H τ c b i j +
              alpha * pressureTerm p a P H τ b (c.test b) i j +
              Ca * remA p a P H τ (c.test b) b i j +
              C7 * (remB p a H τ b i j + remC p a H τ b i j + remD p a H τ b i j)) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j hj => hF7 p ha.valid a P hH1 τ c hc hb (Finset.mem_Ioi.1 hj).ne
            (hpos τ hτ i j (Finset.mem_Ioi.1 hj).ne)
      simp only [hPr, hPD, hTT, hRA, hRB, hRCD]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add] at hsum ⊢
      linarith
    have hKs : Ad τ = KK τ + Pr τ := by
      simp only [hAd, hKK, hPr, actionDensity, Finset.sum_add_distrib]
    have hCs : CD τ = KK τ + EX τ + PD τ := by
      simp only [hCD, hKK, hEX, hPD, corrDeriv, Finset.sum_add_distrib]
    have hKnn : 0 ≤ KK τ := Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun i _ =>
      kinetic_nonneg p a P H τ b (hc b hb).1.1 (hc b hb).2.1 i
    have hext : -EX τ ≤ (4 * K + 4) * RE τ := by
      have h := Finset.sum_le_sum fun b hb => (neg_le_abs _).trans
        (extDeriv_abs_le K hK0 p a P H τ c b (hc b hb))
      simp only [hEX, hRE]
      rw [Finset.sum_neg_distrib, Finset.mul_sum] at *
      linarith
    have hPrA : Pr τ ≤ Ad τ := by linarith
    have hαPr : alpha * Pr τ ≤ alpha * Ad τ := mul_le_mul_of_nonneg_left hPrA halpha.le
    have hRB0 : 0 ≤ RB τ := Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j hj => remB_nonneg_F7 p ha.valid a H τ b i j
        (hpos τ hτ i j (Finset.mem_Ioi.1 hj).ne)
    have hRCD0 : 0 ≤ RCD τ := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => add_nonneg (remC_nonneg_F7 p ha.valid a H τ b i j)
        (remD_nonneg_F7 p ha.valid a H τ b i j)
    have hRE0 : 0 ≤ RE τ := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      remE_nonneg a H b i τ
    have hK4 : 0 ≤ 4 * K + 4 := by linarith
    have hC7' : 0 ≤ C7 := hC7
    have h1 : 0 ≤ (4 * K + 4) * (RB τ + RCD τ) := mul_nonneg hK4 (add_nonneg hRB0 hRCD0)
    have h2 : 0 ≤ C7 * RE τ := mul_nonneg hC7' hRE0
    have e : (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ) =
        C7 * (RB τ + RCD τ) + (4 * K + 4) * (RB τ + RCD τ) + C7 * RE τ + (4 * K + 4) * RE τ := by
      ring
    linarith [hF, hKs, hCs, hext, hαPr, h1, h2, e]
  -- integrability
  have hAct := action_facts p a ha P H s hH hs c hc
  have hB0 : 0 ≤ p.extBound := by
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := ha.valid
    exact h9
  have hAdI : IntegrableOn Ad (Icc 0 (H * s)) :=
    integrable_finsetSum c.frames (f := fun b τ => actionDensity p a P H τ b (c.test b))
      (fun b hb => (hAct.1 b hb).1)
  have hCDI : IntegrableOn CD (Icc 0 (H * s)) :=
    integrable_finsetSum c.frames (f := fun b τ => corrDeriv p a P H τ c b)
      (fun b hb => (corrDeriv_ftc hci ha P hH hs c hc hb).1)
  have hTTI : IntegrableOn TT (Icc 0 (H * s)) := (transition_eq p a ha P hH hs c hc).1
  have hRAc : ContinuousOn RA (Icc 0 (H * s)) := by
    rw [hRA]
    apply continuousOn_finsetSum
    intro b hb
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact remA_continuousOn p a ha P hH hs b i j (hc b hb)
  have hRAI : IntegrableOn RA (Icc 0 (H * s)) := hRAc.integrableOn_Icc
  obtain ⟨CB, -, hBudG⟩ := remB_budget
  obtain ⟨CC, -, hCDBudG⟩ := remCD_budget
  obtain ⟨CE, -, hEBudG⟩ := remE_budget p.extBound hB0
  have hRBI : IntegrableOn RB (Icc 0 (H * s)) := (hBudG p a ha hH hs c).1
  have hRCDI : IntegrableOn RCD (Icc 0 (H * s)) := (hCDBudG p a ha hH hs c).1
  have hREI : IntegrableOn RE (Icc 0 (H * s)) := (hEBudG p a rfl ha hH hs c).1
  -- integral identities
  have hAdInt : ∫ τ in Icc 0 (H * s), Ad τ = (actionFamily p a P H s c).toReal := by
    rw [(action_eq_and_pressure_le p a ha P hH hs c hc).1]
    exact integral_finsetSum c.frames (f := fun b τ => actionDensity p a P H τ b (c.test b))
      (fun b hb => (hAct.1 b hb).1)
  have hCDInt : ∫ τ in Icc 0 (H * s), CD τ = ∑ b ∈ c.frames,
      (corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b) :=
    (integral_finsetSum c.frames (f := fun b τ => corrDeriv p a P H τ c b)
      (fun b hb => (corrDeriv_ftc hci ha P hH hs c hc hb).1)).trans
      (Finset.sum_congr rfl fun b hb => (corrDeriv_ftc hci ha P hH hs c hc hb).2)
  have hTTInt : ∫ τ in Icc 0 (H * s), TT τ = transitionIntegral p a P H s c :=
    (transition_eq p a ha P hH hs c hc).2.symm
  have hRAfun : RA = fun τ => ell p H * ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
        ∫ u in Icc (0 : ℝ) 1, velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) -
          frameVec b) * chordK a P H τ b (c.test b) i j u) := by
    funext τ
    simp only [hRA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => remA_eq_mu p a P H τ (c.test b) b i j
  have hRAInt : ∫ τ in Icc 0 (H * s), RA τ = chordBudgetU p a P H s c := by
    simp only [hRAfun]
    rw [integral_const_mul]
    rfl
  -- pointwise integral bound
  have hGI : IntegrableOn (fun τ => CD τ - TT τ + alpha * Ad τ + Ca * RA τ +
      (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ)) (Icc 0 (H * s)) := by
    have f1 : IntegrableOn (fun τ => CD τ - TT τ) (Icc 0 (H * s)) := hCDI.sub hTTI
    have f2 : IntegrableOn (fun τ => alpha * Ad τ) (Icc 0 (H * s)) := hAdI.const_mul alpha
    have f3 : IntegrableOn (fun τ => Ca * RA τ) (Icc 0 (H * s)) := hRAI.const_mul Ca
    have f12 : IntegrableOn (fun τ => CD τ - TT τ + alpha * Ad τ) (Icc 0 (H * s)) := f1.add f2
    have f123 : IntegrableOn (fun τ => CD τ - TT τ + alpha * Ad τ + Ca * RA τ)
        (Icc 0 (H * s)) := f12.add f3
    have fR : IntegrableOn (fun τ => RB τ + RCD τ + RE τ) (Icc 0 (H * s)) :=
      (hRBI.add hRCDI).add hREI
    have f4 : IntegrableOn (fun τ => (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ))
        (Icc 0 (H * s)) := fR.const_mul _
    exact f123.add f4
  have hmono := setIntegral_mono_on hAdI hGI measurableSet_Icc (fun τ hτ => hpt τ hτ)
  -- linearity of the integral
  have f1 : IntegrableOn (fun τ => CD τ - TT τ) (Icc 0 (H * s)) := hCDI.sub hTTI
  have f2 : IntegrableOn (fun τ => alpha * Ad τ) (Icc 0 (H * s)) := hAdI.const_mul alpha
  have f3 : IntegrableOn (fun τ => Ca * RA τ) (Icc 0 (H * s)) := hRAI.const_mul Ca
  have f12 : IntegrableOn (fun τ => CD τ - TT τ + alpha * Ad τ) (Icc 0 (H * s)) := f1.add f2
  have f123 : IntegrableOn (fun τ => CD τ - TT τ + alpha * Ad τ + Ca * RA τ)
      (Icc 0 (H * s)) := f12.add f3
  have fR : IntegrableOn (fun τ => RB τ + RCD τ + RE τ) (Icc 0 (H * s)) :=
    (hRBI.add hRCDI).add hREI
  have f4 : IntegrableOn (fun τ => (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ))
      (Icc 0 (H * s)) := fR.const_mul _
  have fRR : IntegrableOn (fun τ => RB τ + RCD τ) (Icc 0 (H * s)) := hRBI.add hRCDI
  have g1 : (∫ τ in Icc 0 (H * s), (CD τ - TT τ + alpha * Ad τ + Ca * RA τ +
      (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ))) =
      (∫ τ in Icc 0 (H * s), (CD τ - TT τ + alpha * Ad τ + Ca * RA τ)) +
      (∫ τ in Icc 0 (H * s), (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ)) :=
    integral_add f123 f4
  have g2 : (∫ τ in Icc 0 (H * s), (CD τ - TT τ + alpha * Ad τ + Ca * RA τ)) =
      (∫ τ in Icc 0 (H * s), (CD τ - TT τ + alpha * Ad τ)) +
      (∫ τ in Icc 0 (H * s), Ca * RA τ) :=
    integral_add f12 f3
  have g3 : (∫ τ in Icc 0 (H * s), (CD τ - TT τ + alpha * Ad τ)) =
      (∫ τ in Icc 0 (H * s), (CD τ - TT τ)) + (∫ τ in Icc 0 (H * s), alpha * Ad τ) :=
    integral_add f1 f2
  have g4 : (∫ τ in Icc 0 (H * s), (CD τ - TT τ)) =
      (∫ τ in Icc 0 (H * s), CD τ) - (∫ τ in Icc 0 (H * s), TT τ) :=
    integral_sub hCDI hTTI
  have g5 : (∫ τ in Icc 0 (H * s), alpha * Ad τ) = alpha * (∫ τ in Icc 0 (H * s), Ad τ) := by
    rw [integral_const_mul]
  have g6 : (∫ τ in Icc 0 (H * s), Ca * RA τ) = Ca * (∫ τ in Icc 0 (H * s), RA τ) := by
    rw [integral_const_mul]
  have g7 : (∫ τ in Icc 0 (H * s), (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ)) =
      (C7 + (4 * K + 4)) * (∫ τ in Icc 0 (H * s), (RB τ + RCD τ + RE τ)) := by
    rw [integral_const_mul]
  have g8 : (∫ τ in Icc 0 (H * s), (RB τ + RCD τ + RE τ)) =
      (∫ τ in Icc 0 (H * s), (RB τ + RCD τ)) + (∫ τ in Icc 0 (H * s), RE τ) :=
    integral_add fRR hREI
  have g9 : (∫ τ in Icc 0 (H * s), (RB τ + RCD τ)) =
      (∫ τ in Icc 0 (H * s), RB τ) + (∫ τ in Icc 0 (H * s), RCD τ) :=
    integral_add hRBI hRCDI
  have g5' : (∫ τ in Icc 0 (H * s), alpha * Ad τ) = alpha * (actionFamily p a P H s c).toReal := by
    rw [g5, hAdInt]
  have g6' : (∫ τ in Icc 0 (H * s), Ca * RA τ) = Ca * chordBudgetU p a P H s c := by
    rw [g6, hRAInt]
  have g10 : (∫ τ in Icc 0 (H * s), (RB τ + RCD τ + RE τ)) =
      (∫ τ in Icc 0 (H * s), RB τ) + (∫ τ in Icc 0 (H * s), RCD τ) + (∫ τ in Icc 0 (H * s), RE τ) := by
    rw [g8, g9]
  have g7' : (∫ τ in Icc 0 (H * s), (C7 + (4 * K + 4)) * (RB τ + RCD τ + RE τ)) =
      (C7 + (4 * K + 4)) * ((∫ τ in Icc 0 (H * s), RB τ) + (∫ τ in Icc 0 (H * s), RCD τ) +
        (∫ τ in Icc 0 (H * s), RE τ)) := by
    rw [g7, g10]
  have htr := neg_le_abs (transitionIntegral p a P H s c)
  linarith [hmono, g1, g2, g3, g4, g5', g6', g7', hAdInt, hCDInt, hTTInt, hRAInt, htr]

end F20

/-- The chord budget is nonnegative (every factor of the integrand is nonnegative). -/
theorem chordBudgetU_nonneg {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) : 0 ≤ chordBudgetU p a P H s c := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  unfold chordBudgetU
  apply mul_nonneg (by unfold ell; exact div_nonneg hlam (sq_nonneg H))
  apply setIntegral_nonneg measurableSet_Icc
  intro τ _
  apply Finset.sum_nonneg
  intro b hb
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (mul_nonneg (stressMu_nonneg _) (stressPsi_nonneg _))
  apply setIntegral_nonneg measurableSet_Icc
  intro u _
  exact mul_nonneg (velocityWeight_nonneg _)
    (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _)

section F21
variable {n d : ℕ}

theorem pair_correction_bound_of
    (hci : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
      {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j),
      AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
        (ciDeriv p a P H τ (c.test b) b i j) τ)
    (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma = sigma → p.extBound = B → StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
      C * (p.k + p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
        p.lam * budgetB p a s + chordBudgetU p a P H s c) +
        alpha * (actionFamily p a P H s c).toReal + |transitionIntegral p a P H s c|   := by
  obtain ⟨Ca, Cf, hCa, hCf, hF20⟩ := family_integral_le hci alpha halpha
  obtain ⟨Cφ, hCφ0, hφ⟩ := phi_boundary
  obtain ⟨CB, hCB0, hBudG⟩ := remB_budget
  obtain ⟨CC, hCC0, hCDBudG⟩ := remCD_budget
  obtain ⟨CE, hCE0, hEBudG⟩ := remE_budget B hB
  have hP1 : 0 ≤ Cf * CB := mul_nonneg hCf hCB0
  have hP2 : 0 ≤ Cf * CC := mul_nonneg hCf hCC0
  have hP3 : 0 ≤ Cf * CE := mul_nonneg hCf hCE0
  have hP4 : 0 ≤ Cf * (CB * B) := mul_nonneg hCf (mul_nonneg hCB0 hB)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * Cφ + Ca + Cf * (CB + CC + CE + CB * B) + 1 := ⟨_, rfl⟩
  refine ⟨M, ?_, ?_⟩
  · linarith [hM, hCφ0, hCa, hP1, hP2, hP3, hP4]
  intro n d p a hσ hBp ha P H s hH hs c hc
  have hk : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hH0 : 0 < H := speedScale_pos hH
  have hHs : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  obtain ⟨hbW, hbT, hbB, -⟩ := (RepulsiveChaos.StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs
  have hcB := chordBudgetU_nonneg ha P hH hs c hc
  have hA := hF20 p a ha P hH hs c hc
  -- frame boundary terms
  have hφH := hφ p a ha P hH hs c hc (H * s) ⟨hHs, le_rfl⟩
  have hφ0 := hφ p a ha P hH hs c hc 0 ⟨le_rfl, hHs⟩
  have hΦ : ∑ b ∈ c.frames, (corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b) ≤
      2 * Cφ * (p.k + p.lam * (p.k : ℝ) ^ 2) := by
    have h1 : ∑ b ∈ c.frames, (corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b) ≤
        ∑ b ∈ c.frames, |corrPhi p a P H (H * s) c b| + ∑ b ∈ c.frames, |corrPhi p a P H 0 c b| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      linarith [le_abs_self (corrPhi p a P H (H * s) c b), neg_le_abs (corrPhi p a P H 0 c b)]
    linarith [h1, hφH, hφ0]
  -- remB, remCD, remE budgets
  have hEle : budgetE a s ≤ B * p.k := by
    have h := RepulsiveChaos.StressRest.budgetE_le p a ha hs
    rw [hBp] at h
    exact h
  have hkE : (p.k : ℝ) * budgetE a s ≤ (p.k : ℝ) * (B * p.k) := mul_le_mul_of_nonneg_left hEle hk
  have hRB' := (hBudG p a ha hH hs c).2
  have hRB'' : Cf * (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      remB p a H τ b i j) ≤ Cf * (CB * p.lam * (budgetB p a s + p.k * (B * p.k))) :=
    mul_le_mul_of_nonneg_left (hRB'.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hCB0 hlam))) hCf
  have hRCD' := (hCDBudG p a ha hH hs c).2
  have hRCD'' : Cf * (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      (remC p a H τ b i j + remD p a H τ b i j)) ≤ Cf * (CC * (budgetT p a s + budgetW p a s)) :=
    mul_le_mul_of_nonneg_left hRCD' hCf
  have hRE' := (hEBudG p a hBp ha hH hs c).2
  have hRE'' : Cf * (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, remE a H b i τ) ≤
      Cf * (CE * p.k) := mul_le_mul_of_nonneg_left hRE' hCf
  -- coefficient bookkeeping
  have hMa : 0 ≤ M - 2 * Cφ - Cf * CE := by linarith [hM, hCa, hP1, hP2, hP4]
  have hMb : 0 ≤ M - 2 * Cφ - Cf * (CB * B) := by linarith [hM, hCa, hP1, hP2, hP3]
  have hMc : 0 ≤ M - Ca := by linarith [hM, hP1, hP2, hP3, hP4]
  have hMd : 0 ≤ M - Cf * CB := by linarith [hM, hCa, hP2, hP3, hP4]
  have hMe : 0 ≤ M - Cf * CC := by linarith [hM, hCa, hP1, hP3, hP4]
  have q1 : 0 ≤ (M - 2 * Cφ - Cf * CE) * (p.k : ℝ) := mul_nonneg hMa hk
  have q2 : 0 ≤ (M - 2 * Cφ - Cf * (CB * B)) * (p.lam * (p.k : ℝ) ^ 2) :=
    mul_nonneg hMb (mul_nonneg hlam (sq_nonneg _))
  have q3 : 0 ≤ (M - Ca) * chordBudgetU p a P H s c := mul_nonneg hMc hcB
  have q4 : 0 ≤ (M - Cf * CB) * (p.lam * budgetB p a s) := mul_nonneg hMd (mul_nonneg hlam hbB)
  have q5 : 0 ≤ (M - Cf * CC) * (budgetT p a s + budgetW p a s) :=
    mul_nonneg hMe (add_nonneg hbT hbW)
  linarith [hA, hΦ, hRB'', hRCD'', hRE'', q1, q2, q3, q4, q5, hM]

end F21

end RepulsiveChaos.StressChord
