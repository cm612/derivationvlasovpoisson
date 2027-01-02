module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.F2.Bias
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.BackwardRefData

/-!
# Block F2 support: two-sided exponential-tail reduction

If a nonnegative truncation `χ ≤ 1` and a real random variable `R` satisfy the two
one-sided exponential moment bounds `E[χ exp(±lam R)] ≤ exp K`, then
`P(χ = 1 ∧ δ < |R|) ≤ 2 exp(K - lam δ)`.

This is the measure-theoretic core of the two exponential tail conjuncts of
`trkF2All` (the `R_t(y)` tail and, after Jensen, the `(φ_a * R_t)(X_i(t))` tail).
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- **Two-sided exponential tail bound.**  If `χ` takes values in `[0,1]` and the
positive and negative exponential moments of `R` are bounded by `exp K`, then the
event `χ = 1` with `|R| > δ` has probability at most `2 exp (K - lam δ)`. -/
lemma trkF2_chebyshev_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (χ R : Ω → ℝ)
    (hχm : AEMeasurable χ μ) (hRm : AEMeasurable R μ)
    {lam δ K : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1)
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω)) ∂μ
        ≤ ENNReal.ofReal (Real.exp K)) :
    μ {ω | χ ω = 1 ∧ δ < |R ω|} ≤
      ENNReal.ofReal (2 * Real.exp (K - lam * δ)) := by
  have hFmeas : ∀ ε : ℝ, AEMeasurable
      (fun ω : Ω => ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))) μ := by
    intro ε
    have hlin : AEMeasurable (fun ω : Ω => ε * lam * R ω) μ :=
      (hRm.const_mul (ε * lam))
    have hexp : AEMeasurable (fun ω : Ω => Real.exp (ε * lam * R ω)) μ :=
      Real.continuous_exp.measurable.comp_aemeasurable hlin
    have hmul : AEMeasurable (fun ω : Ω => χ ω * Real.exp (ε * lam * R ω)) μ :=
      hχm.mul hexp
    exact ENNReal.measurable_ofReal.comp_aemeasurable hmul
  have hone : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      μ {ω | χ ω = 1 ∧ δ < ε * R ω} ≤
        ENNReal.ofReal (Real.exp (K - lam * δ)) := by
    intro ε hε
    -- rewrite the event as one where the Markov threshold is dominated
    have hsub : {ω : Ω | χ ω = 1 ∧ δ < ε * R ω} ⊆
        {ω : Ω | ENNReal.ofReal (Real.exp (lam * δ)) ≤
          ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))} := by
      intro ω hω
      rcases hω with ⟨hχ, hR⟩
      rw [Set.mem_ofPred_eq]
      apply ENNReal.ofReal_le_ofReal
      have hprod : lam * δ ≤ ε * lam * R ω := by
        have h1 : lam * δ ≤ lam * (ε * R ω) :=
          mul_le_mul_of_nonneg_left hR.le hlam
        have hcomm : ε * lam * R ω = lam * (ε * R ω) := by ring
        rw [hcomm]
        exact h1
      have hExpLe : Real.exp (lam * δ) ≤ Real.exp (ε * lam * R ω) :=
        Real.exp_le_exp.mpr hprod
      calc Real.exp (lam * δ) ≤ Real.exp (ε * lam * R ω) := hExpLe
        _ = 1 * Real.exp (ε * lam * R ω) := by ring
        _ ≤ χ ω * Real.exp (ε * lam * R ω) := by
            exact mul_le_mul_of_nonneg_right (by linarith [hχ1 ω]) (Real.exp_pos _).le
    have hMark := meas_ge_le_lintegral_div (hFmeas ε)
      (by positivity : ENNReal.ofReal (Real.exp (lam * δ)) ≠ 0)
      ENNReal.ofReal_ne_top
    have hmono : μ {ω : Ω | ENNReal.ofReal (Real.exp (lam * δ)) ≤
          ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))} ≤
        (∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω)) ∂μ) /
          ENNReal.ofReal (Real.exp (lam * δ)) := hMark
    calc μ {ω | χ ω = 1 ∧ δ < ε * R ω}
        ≤ μ {ω | ENNReal.ofReal (Real.exp (lam * δ)) ≤
            ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))} :=
          measure_mono hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω)) ∂μ) /
            ENNReal.ofReal (Real.exp (lam * δ)) := hmono
      _ ≤ ENNReal.ofReal (Real.exp K) / ENNReal.ofReal (Real.exp (lam * δ)) :=
          ENNReal.div_le_div_right (hExp ε hε) _
      _ = ENNReal.ofReal (Real.exp (K - lam * δ)) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
          congr 1
          rw [Real.exp_sub]
  have hone1 := hone 1 (Or.inl rfl)
  have hone2 := hone (-1) (Or.inr rfl)
  have hsubset : {ω : Ω | χ ω = 1 ∧ δ < |R ω|} ⊆
      {ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} ∪
        {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω} := by
    intro ω hω
    rcases hω with ⟨hχ, hR⟩
    rcases le_total 0 (R ω) with hpos | hneg
    · left
      exact ⟨hχ, by simpa using hR.trans_le (by rw [abs_of_nonneg hpos])⟩
    · right
      exact ⟨hχ, by have : |R ω| = -R ω := abs_of_nonpos hneg; nlinarith⟩
  calc μ {ω | χ ω = 1 ∧ δ < |R ω|}
      ≤ μ ({ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} ∪
          {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω}) := measure_mono hsubset
    _ ≤ μ {ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} +
          μ {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (K - lam * δ)) +
          ENNReal.ofReal (Real.exp (K - lam * δ)) := add_le_add hone1 hone2
    _ = ENNReal.ofReal (2 * Real.exp (K - lam * δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring


/-- The backward test `trkF2_u` agrees with the P3 backward test once the reference flow
has the canonical S2 endpoint. -/
lemma trkF2_u_eq_P3 {T C0 ν : ℝ} {N : ℕ} {φ : Pos → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C0 E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (G : trkF2_FlowMap)
    (hEnd : ∀ (s t : ℝ) (z : Phase) (w : C(ℝ≥0, Pos)),
      (G s t z w) t = trkS2_flowMap hField hT hν0 w s t z)
    (s t : ℝ) (y : Pos) (k : Fin 3) (z : Phase) :
    trkF2_u φ (trkF1_a N) W G s t y k z =
      ∫ w : C(ℝ≥0, Pos),
        trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT hν0 w s t z).1 k ∂W := by
  unfold trkF2_u
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change trkF2_Ja φ (trkF1_a N) y (G s t z w t).1 k =
    trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT hν0 w s t z).1 k
  rw [hEnd s t z w]
  rfl

/-- The H4 backward predicate for `trkF2_u` and its velocity gradient follows from the
P3 backward obligation `trkP3_Backward_of_RefData` and the canonical endpoint identity. -/
lemma trkF2_backward_of_P3Core {T C0 m κ ν C₀' : ℝ} {N : ℕ} {φ : Pos → ℝ}
    (hφ : trkP3_Mollifier φ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hField : trkS2_FieldData T C0 E) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hBack : trkP3_Backward_of_RefData)
    {G : trkF2_FlowMap}
    (hEnd : ∀ (s t : ℝ) (z : Phase) (w : C(ℝ≥0, Pos)),
      (G s t z w) t = trkS2_flowMap hField hT.le hν0 w s t z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : Pos) (k : Fin 3) :
    trkH4_Backward ν t E
      (fun s z => trkF2_u φ (trkF1_a N) W G s t y k z)
      (fun s z => gradient
        (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2) := by
  have hcore := hBack T C0 m κ ν C₀' N hT hm hκ hN φ hφ fIn W E γ hD hField
    hν0 hν1 t ht y k
  have hu : ∀ s z, trkF2_u φ (trkF1_a N) W G s t y k z =
      (fun s z => ∫ w : C(ℝ≥0, Pos),
        trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W) s z := by
    intro s z
    exact trkF2_u_eq_P3 hField hT.le hν0 G hEnd s t y k z
  have hG : ∀ (s : ℝ) (z : Phase), gradient
        (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2 =
      (fun s z => gradient
        (fun v : Pos => ∫ w : C(ℝ≥0, Pos),
          trkP3_Ja φ (trkP3_a N) y
            (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 k ∂W) z.2) s z := by
    intro s z
    have hv : (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) =
        (fun v : Pos => ∫ w : C(ℝ≥0, Pos),
          trkP3_Ja φ (trkP3_a N) y
            (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 k ∂W) := by
      funext v
      exact hu s (z.1, v)
    rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun p : ℝ × Phase => trkF2_u φ (trkF1_a N) W G p.1 t y k p.2) =
        (fun p : ℝ × Phase => (fun s z => ∫ w : C(ℝ≥0, Pos),
          trkP3_Ja φ (trkP3_a N) y
            (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W) p.1 p.2) := by
      funext p
      exact hu p.1 p.2
    rw [heq]
    exact hcore.contDiffOn
  · intro s hs
    have heq : (fun z => trkF2_u φ (trkF1_a N) W G s t y k z) =
        (fun z => ∫ w : C(ℝ≥0, Pos),
          trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W) := by
      funext z
      exact hu s z
    rw [heq]
    exact hcore.contDiff_z s hs
  · obtain ⟨M, hM⟩ := hcore.deriv_bounded_z
    refine ⟨M, fun j hj1 hj3 s hs z => ?_⟩
    have heq : (fun z => trkF2_u φ (trkF1_a N) W G s t y k z) =
        (fun z => ∫ w : C(ℝ≥0, Pos),
          trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W) := by
      funext z
      exact hu s z
    rw [heq]
    exact hM j hj1 hj3 s hs z
  · intro s hs z
    let P3u : ℝ → Phase → ℝ := fun s z => ∫ w : C(ℝ≥0, Pos),
      trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W
    have htime_fun : (fun r : ℝ => trkF2_u φ (trkF1_a N) W G r t y k z) =
        fun r : ℝ => P3u r z := by
      funext r
      exact hu r z
    have hx_fun : (fun x : Pos => trkF2_u φ (trkF1_a N) W G s t y k (x, z.2)) =
        fun x : Pos => P3u s (x, z.2) := by
      funext x
      exact hu s (x, z.2)
    have hv_fun : (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) =
        fun v : Pos => P3u s (z.1, v) := by
      funext v
      exact hu s (z.1, v)
    have htime : fderiv ℝ (fun r : ℝ => trkF2_u φ (trkF1_a N) W G r t y k z) s 1 =
        fderiv ℝ (fun r : ℝ => P3u r z) s 1 := by rw [htime_fun]
    have hx : gradient (fun x : Pos => trkF2_u φ (trkF1_a N) W G s t y k (x, z.2)) z.1 =
        gradient (fun x : Pos => P3u s (x, z.2)) z.1 := by rw [hx_fun]
    have hv : gradient (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2 =
        gradient (fun v : Pos => P3u s (z.1, v)) z.2 := by rw [hv_fun]
    have hl : Laplacian.laplacian (fun v : Pos => trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2 =
        Laplacian.laplacian (fun v : Pos => P3u s (z.1, v)) z.2 := by rw [hv_fun]
    rw [htime, hx, hv, hl]
    exact hcore.pde s hs z
  · intro s z
    rfl
  · obtain ⟨M, hM⟩ := hcore.u_bounded
    refine ⟨M, fun s hs z => ?_⟩
    rw [hu s z]
    exact hM s hs z
  · obtain ⟨M, hM⟩ := hcore.grad_bounded
    refine ⟨M, fun s hs z => ?_⟩
    rw [hG s z]
    exact hM s hs z
  · obtain ⟨K, hK⟩ := hcore.phase_reg
    refine ⟨K, fun s hs => ?_⟩
    have hfun : trkF2_u φ (trkF1_a N) W G s t y k = fun z => ∫ w : C(ℝ≥0, Pos),
        trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 k ∂W :=
      funext fun z => hu s z
    have := hK s hs
    rw [hfun]
    exact this


/-- `a^3 = L^2 / N` for the F1 scale `a = (L^2/N)^{1/3}`. -/
lemma trkF2_a_cube (N : ℕ) (hN : 2 ≤ N) :
    (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold trkF1_a
  have hx : 0 ≤ (trkF1_L N) ^ 2 / (N : ℝ) := by positivity
  have hstep : (((trkF1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) =
      (trkF1_L N) ^ 2 / (N : ℝ) := by
    rw [← Real.rpow_mul hx (1 / 3 : ℝ) (3 : ℝ)]
    have h13 : (1 / 3 : ℝ) * 3 = 1 := by norm_num
    rw [h13, Real.rpow_one]
  rw [← Real.rpow_natCast]
  exact hstep

/-- **First F2 exponential tail conjunct from an H4-shaped exponential moment bound.**
If `E[χ exp(± N a² R)] ≤ exp (C_H N a³ L)`, then for any constant `C_F ≥ C_H + c`
with `C_F ≥ 2`, the event `χ = 1` and `|R| > C_F a L` has probability at most
`C_F exp (-c L³)`. -/
theorem trkF2_R_tail_of_expLHS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (χ R : Ω → ℝ)
    (hχm : AEMeasurable χ μ) (hRm : AEMeasurable R μ)
    (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {C_H C_F c : ℝ}
    (hCF : C_H + c ≤ C_F) (hCF2 : 2 ≤ C_F) (hc : 0 < c)
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (χ ω * Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 * R ω)) ∂μ
        ≤ ENNReal.ofReal
          (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N))) :
    μ {ω | χ ω = 1 ∧ C_F * trkF1_a N * trkF1_L N < |R ω|} ≤
      ENNReal.ofReal (C_F * Real.exp (-c * (trkF1_L N) ^ 3)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < trkF1_a N := trkF2_a_pos N hN
  have hL1 : 1 ≤ trkF1_L N := trkF2_L_ge_one N
  have hL : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hlam : 0 ≤ (N : ℝ) * (trkF1_a N) ^ 2 := by positivity
  have hδ : 0 ≤ C_F * trkF1_a N * trkF1_L N := by positivity
  have hExp' : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (χ ω * Real.exp (ε * ((N : ℝ) * (trkF1_a N) ^ 2) * R ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N)) := by
    intro ε hε
    simpa only [mul_assoc] using hExp ε hε
  have htail := trkF2_chebyshev_tail χ R hχm hRm hlam hδ hχ0 hχ1 hExp'
  refine htail.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hcube : (N : ℝ) * (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 := by
    rw [trkF2_a_cube N hN]
    field_simp [hNpos.ne']
  have hexp_eq : C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N -
      (N : ℝ) * (trkF1_a N) ^ 2 * (C_F * trkF1_a N * trkF1_L N) =
      (C_H - C_F) * (trkF1_L N) ^ 3 := by
    have h1 : (N : ℝ) * (trkF1_a N) ^ 2 * (C_F * trkF1_a N * trkF1_L N) =
        C_F * ((N : ℝ) * (trkF1_a N) ^ 3) * trkF1_L N := by ring
    have h2 : C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N =
        C_H * (trkF1_L N) ^ 3 := by
      calc C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N
          = C_H * ((N : ℝ) * (trkF1_a N) ^ 3) * trkF1_L N := by ring
        _ = C_H * ((trkF1_L N) ^ 2) * trkF1_L N := by rw [hcube]
        _ = C_H * (trkF1_L N) ^ 3 := by ring
    rw [h2, h1, hcube]
    ring
  have hstep : 2 * Real.exp
        (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N -
          (N : ℝ) * (trkF1_a N) ^ 2 * (C_F * trkF1_a N * trkF1_L N)) ≤
      C_F * Real.exp (-c * (trkF1_L N) ^ 3) := by
    rw [hexp_eq]
    have hL3 : 0 ≤ (trkF1_L N) ^ 3 := by positivity
    have hexp_le : Real.exp ((C_H - C_F) * (trkF1_L N) ^ 3) ≤
        Real.exp (-c * (trkF1_L N) ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hcoef : C_H - C_F ≤ -c := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoef hL3]
    calc 2 * Real.exp ((C_H - C_F) * (trkF1_L N) ^ 3)
        ≤ 2 * Real.exp (-c * (trkF1_L N) ^ 3) := by
          exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ ≤ C_F * Real.exp (-c * (trkF1_L N) ^ 3) := by
          exact mul_le_mul_of_nonneg_right hCF2 (Real.exp_pos _).le
  exact hstep


/-- The H4 remainder `trkH4_R` is the F2 remainder `trkF2_R` when the test function,
its velocity gradient and the reference average agree. -/
lemma trkF2_R_eq_H4_R (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (mfun : ℝ → ℝ)
    (Gfun : ℝ → Phase → Pos) {n : ℕ} (Z : ℝ → Config n)
    (t : ℝ) (y : Pos) (k : Fin 3) (G : trkF2_FlowMap)
    (hm : mfun t = trkF2_m φ a fIn W γ t y k)
    (hG : ∀ (s : ℝ) (z : Phase), Gfun s z =
      gradient (fun v : Pos => trkF2_u φ a W G s t y k (z.1, v)) z.2) :
    trkH4_R φ a N E fIn W γ mfun Gfun Z t y k =
      trkF2_R φ a fIn W γ G N E Z t y k := by
  unfold trkH4_R trkF2_R
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm]
  have hJ : trkH4_Ja φ a y (Z t i).1 k = trkF2_Ja φ a y (Z t i).1 k := rfl
  rw [hJ]
  congr 1
  refine intervalIntegral.integral_congr fun s _hs => ?_
  rw [hG s (Z s i)]
  change inner ℝ (trkF1_c φ a N E Z s i)
      (gradient (fun v : Pos => trkF2_u φ a W G s t y k ((Z s i).1, v)) (Z s i).2) =
    (fderiv ℝ (fun v : Pos => trkF2_u φ a W G s t y k ((Z s i).1, v)) (Z s i).2)
      (trkF1_c φ a N E Z s i)
  rw [real_inner_comm, inner_gradient_left]


set_option maxHeartbeats 800000 in
/-- **First F2 tail conjunct from the exact H4 `eq:exp` bound.**  This reduces the tail
of `trkF2_R` to the H4 exponential moment of `trkH4_R` (with the matching `Gfun` and
`mfun`), the measurability of `χ` and `R`, and the constant comparison `C_H + c ≤ C_F`. -/
theorem trkF2_tail_R_of_H4exp {T m b M0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {G : trkF2_FlowMap} {Z : Config n × Noise n → ℝ → Config n}
    {t : ℝ} {y : Pos} {k : Fin 3} (hN : 2 ≤ N)
    (hχm : AEMeasurable (fun ω => trkF1_chi φ m N b M0 T E (Z ω) t)
      (sampleLaw n fIn W))
    (hRm : AEMeasurable (fun ω =>
      trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k) (sampleLaw n fIn W))
    {C_H C_F c : ℝ} (hCF : C_H + c ≤ C_F) (hCF2 : 2 ≤ C_F) (hc : 0 < c)
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (trkF1_chi φ m N b M0 T E (Z ω) t *
            Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 *
              trkH4_R φ (trkF1_a N) N E fIn W γ
                (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y k)
                (fun s z => gradient (fun v : Pos =>
                  trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2)
                (Z ω) t y k)) ∂(sampleLaw n fIn W)
        ≤ ENNReal.ofReal
          (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N))) :
    (sampleLaw n fIn W) {ω | t < trkF1_tau φ m N b M0 T E (Z ω) ∧
        C_F * trkF1_a N * trkF1_L N <
          |trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k|} ≤
      ENNReal.ofReal (C_F * Real.exp (-c * (trkF1_L N) ^ 3)) := by
  classical
  let R : Config n × Noise n → ℝ := fun ω =>
    trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k
  let χ : Config n × Noise n → ℝ := fun ω =>
    trkF1_chi φ m N b M0 T E (Z ω) t
  have hR_eq : ∀ ω, trkH4_R φ (trkF1_a N) N E fIn W γ
        (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y k)
        (fun s z => gradient (fun v : Pos =>
          trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2)
        (Z ω) t y k = R ω := by
    intro ω
    exact trkF2_R_eq_H4_R φ (trkF1_a N) N E fIn W γ
      (fun r => trkF2_m φ (trkF1_a N) fIn W γ r y k)
      (fun s z => gradient (fun v : Pos =>
        trkF2_u φ (trkF1_a N) W G s t y k (z.1, v)) z.2)
      (Z ω) t y k G rfl (fun s z => rfl)
  have hExpR : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (χ ω * Real.exp (ε * (N : ℝ) * (trkF1_a N) ^ 2 * R ω))
        ∂(sampleLaw n fIn W) ≤
        ENNReal.ofReal
          (Real.exp (C_H * (N : ℝ) * (trkF1_a N) ^ 3 * trkF1_L N)) := by
    intro ε hε
    simpa only [χ, R, hR_eq] using hExp ε hε
  have hχ0 : ∀ ω, 0 ≤ χ ω := by
    intro ω
    by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω) <;>
      simp [χ, trkF1_chi, h]
  have hχ1 : ∀ ω, χ ω ≤ 1 := by
    intro ω
    by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω) <;>
      simp [χ, trkF1_chi, h]
  have htail := trkF2_R_tail_of_expLHS χ R hχm hRm hχ0 hχ1 hN hCF hCF2 hc hExpR
  have hset : {ω : Config n × Noise n |
        t < trkF1_tau φ m N b M0 T E (Z ω) ∧
          C_F * trkF1_a N * trkF1_L N < |R ω|} =
      {ω : Config n × Noise n |
        χ ω = 1 ∧ C_F * trkF1_a N * trkF1_L N < |R ω|} := by
    ext ω
    by_cases h : t < trkF1_tau φ m N b M0 T E (Z ω) <;>
      simp [χ, trkF1_chi, h]
  rw [hset]
  exact htail

end VPFPChaos.Tracking.F2
