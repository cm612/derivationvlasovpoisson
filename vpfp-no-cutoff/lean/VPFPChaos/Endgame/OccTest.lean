module

public import VPFPChaos.Endgame.OccDefs

/-! # Time spent by a pair at short distances: the test function

The cut occupation function `relCut ρ U Ψ` and its periodic sum `psiRel`, with the proofs of `Stops/FirstTest.lean` (general radii). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

variable {I : Interaction}

theorem relCut_contDiff {N : ℕ} {l0 B h₀ ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => relCut ρ U Φ q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hr := hρ
  by_cases hq : q.1 = 0
  · have hev : (fun q' : Phase => relCut ρ U Φ q'.1 q'.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {q' : Phase | ‖q'.1‖ < ρ / 2} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have hmem : q ∈ {q' : Phase | ‖q'.1‖ < ρ / 2} := by
        show ‖q.1‖ < ρ / 2
        rw [hq, norm_zero]
        linarith
      filter_upwards [hopen.mem_nhds hmem] with q' hq'
      show relCut ρ U Φ q'.1 q'.2 = 0
      unfold relCut
      have hA : (4 * ‖q'.1‖ ^ 2 / ρ ^ 2 - 1) / 3 ≤ 0 := by
        have h3 : ‖q'.1‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hq') 2
        have h4 : 4 * ‖q'.1‖ ^ 2 / ρ ^ 2 ≤ 1 := by
          rw [div_le_iff₀ (pow_pos hr 2)]
          nlinarith
        linarith
      rw [Real.smoothTransition.zero_of_nonpos hA]
      ring
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hopen : IsOpen {q' : Phase | q'.1 ≠ 0} := (isOpen_ne).preimage continuous_fst
    have hΦ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' : Phase => Φ q'.1 q'.2) q :=
      h.smooth.contDiffAt (hopen.mem_nhds hq)
    have hz2 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase => ‖q'.1‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_fst
    have hu2 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase => ‖q'.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    have hA' : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        (4 * ‖q'.1‖ ^ 2 / ρ ^ 2 - 1) / 3) :=
      (((contDiff_const.mul hz2).div_const (ρ ^ 2)).sub contDiff_const).div_const 3
    have hB' : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        ‖q'.2‖ ^ 2 / U ^ 2 - 1) :=
      ((hu2.div_const (U ^ 2))).sub contDiff_const
    have hS1 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        Real.smoothTransition ((4 * ‖q'.1‖ ^ 2 / ρ ^ 2 - 1) / 3)) :=
      Real.smoothTransition.contDiff.comp hA'
    have hS2 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        1 - Real.smoothTransition (‖q'.2‖ ^ 2 / U ^ 2 - 1)) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp hB')
    unfold relCut
    exact ((hS1.contDiffAt.mul hS2.contDiffAt).mul hΦ)

theorem relCut_compact {N : ℕ} {l0 B h₀ ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) :
    HasCompactSupport (fun q : Phase => relCut ρ U Φ q.1 q.2) := by
  apply HasCompactSupport.intro (K := Metric.closedBall (0 : Pos) (1 / 8) ×ˢ
    Metric.closedBall (0 : Pos) (2 * U))
  · exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  · intro q hq
    show relCut ρ U Φ q.1 q.2 = 0
    have hv := hU
    by_cases hz : ‖q.1‖ ≤ 1 / 8
    · have hu : 2 * U < ‖q.2‖ := by
        by_contra hcon
        push_neg at hcon
        exact hq (Set.mk_mem_prod (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hcon))
      have hbig : 1 ≤ ‖q.2‖ ^ 2 / U ^ 2 - 1 := by
        have h4 : 4 < ‖q.2‖ ^ 2 / U ^ 2 := by
          rw [lt_div_iff₀ (pow_pos hv 2)]
          nlinarith [norm_nonneg q.2]
        linarith
      unfold relCut
      rw [Real.smoothTransition.one_of_one_le hbig, sub_self, mul_zero, zero_mul]
    · push_neg at hz
      unfold relCut
      rw [h.supp q.1 q.2 hz]
      simp

theorem relCut_supp {N : ℕ} {l0 B h₀ ρ U : ℝ} {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) (z u : Pos) (hz : 1 / 8 < ‖z‖) :
    relCut ρ U Φ z u = 0 := by
  unfold relCut
  rw [h.supp z u hz]
  simp

theorem relCut_nonneg {N : ℕ} {l0 B h₀ ρ U : ℝ} {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) (z u : Pos) :
    0 ≤ relCut ρ U Φ z u := by
  unfold relCut
  exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))) (h.nonneg z u)

theorem relCut_eq {ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) {Φ : Pos → Pos → ℝ} {z u : Pos} (hz : ρ ≤ ‖z‖)
    (hu : ‖u‖ ≤ U) : relCut ρ U Φ z u = Φ z u := by
  have hr := hρ
  have hv := hU
  have hA : 1 ≤ (4 * ‖z‖ ^ 2 / ρ ^ 2 - 1) / 3 := by
    have h3 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr.le hz 2
    have h4 : 1 ≤ ‖z‖ ^ 2 / ρ ^ 2 := (one_le_div (pow_pos hr 2)).2 h3
    have e : 4 * ‖z‖ ^ 2 / ρ ^ 2 = 4 * (‖z‖ ^ 2 / ρ ^ 2) := by ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hB : ‖u‖ ^ 2 / U ^ 2 - 1 ≤ 0 := by
    have h5 : ‖u‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h6 : ‖u‖ ^ 2 / U ^ 2 ≤ 1 := (div_le_one (pow_pos hv 2)).2 h5
    linarith
  unfold relCut
  rw [Real.smoothTransition.one_of_one_le hA, Real.smoothTransition.zero_of_nonpos hB]
  ring

/-- The derivatives are bounded: they are those of a compactly supported function at `(z - n, u)`. -/
theorem psiRel_C3b {N : ℕ} {l0 B h₀ ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) :
    ∃ K : ℝ, IsC3b (psiRel I ρ U Φ) K := by
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => relCut ρ U Φ q.1 q.2) :=
    relCut_contDiff hρ hU h
  have hgcs : HasCompactSupport (fun q : Phase => relCut ρ U Φ q.1 q.2) :=
    relCut_compact hρ hU h
  have hgs : ∀ z u, 1 / 8 < ‖z‖ → (fun q : Phase => relCut ρ U Φ q.1 q.2) (z, u) = 0 :=
    fun z u hz => relCut_supp h z u hz
  obtain ⟨C, hC0, hC⟩ := perSum_iter_bound I.geom hgc hgcs hgs
  let L0 : (Fin 2 → Phase) →ₗ[ℝ] Phase :=
    { toFun := relOf
      map_add' := by
        intro w v
        simp only [relOf, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        ext <;> simp <;> abel
      map_smul' := by
        intro c w
        simp only [relOf, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        ext <;> simp [smul_sub] }
  let L : (Fin 2 → Phase) →L[ℝ] Phase := LinearMap.toContinuousLinearMap L0
  have hLw : ∀ w, L w = relOf w := fun w => rfl
  have hψ : psiRel I ρ U Φ = perSum I.geom (fun q : Phase => relCut ρ U Φ q.1 q.2) ∘ L := by
    funext w
    exact rfl
  have hP : ContDiff ℝ (⊤ : ℕ∞) (perSum I.geom (fun q : Phase => relCut ρ U Φ q.1 q.2)) :=
    perSum_contDiff I.geom hgs hgc
  have hK : ∀ i ≤ 3, ‖L‖ ^ i ≤ (1 + ‖L‖) ^ 3 := by
    intro i hi
    have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
    calc ‖L‖ ^ i ≤ (1 + ‖L‖) ^ i := pow_le_pow_left₀ hL0 (by linarith) i
      _ ≤ (1 + ‖L‖) ^ 3 := pow_le_pow_right₀ (by linarith) hi
  refine ⟨(1 + ‖L‖) ^ 3 * C, ?_⟩
  rw [hψ]
  have hP3 : ContDiff ℝ 3 (perSum I.geom (fun q : Phase => relCut ρ U Φ q.1 q.2) ∘ L) :=
    (hP.comp L.contDiff).of_le (by simp)
  refine ⟨hP3, ?_, ?_, ?_, ?_⟩
  · intro w
    have h0 := hC 0 (by norm_num) (L w)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans (le_mul_of_one_le_left hC0 (one_le_pow₀ (by linarith [norm_nonneg L])))
  · intro w
    rw [← norm_iteratedFDeriv_one]
    exact (iter_comp_bound hP (i := 1) (fun q => hC 1 (by norm_num) q) w).trans
      (mul_le_mul_of_nonneg_right (hK 1 (by norm_num)) hC0)
  · intro w
    exact (iter_comp_bound hP (i := 2) (fun q => hC 2 (by norm_num) q) w).trans
      (mul_le_mul_of_nonneg_right (hK 2 (by norm_num)) hC0)
  · intro w
    exact (iter_comp_bound hP (i := 3) (fun q => hC 3 (le_refl _) q) w).trans
      (mul_le_mul_of_nonneg_right (hK 3 (le_refl _)) hC0)

theorem psiRel_nonneg {N : ℕ} {l0 B h₀ ρ U : ℝ} {Φ : Pos → Pos → ℝ} (h : IsOcc I N l0 B h₀ Φ) (w : Fin 2 → Phase) :
    0 ≤ psiRel I ρ U Φ w := by
  unfold psiRel perSum
  exact tsum_nonneg fun n => relCut_nonneg h _ _

end VPFPChaos.Endgame
