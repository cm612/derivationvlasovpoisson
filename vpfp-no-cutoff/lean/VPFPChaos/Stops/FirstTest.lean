module

public import VPFPChaos.Stops.FirstDefs
public import VPFPChaos.Infra.ODE.RegKernel
public import VPFPChaos.Hierarchy.Weight
public import VPFPChaos.Infra.Dynkin.Taylor

/-! # Section A of `first_approach_pair`: the cut test function and its periodic sum

Decomposed from `scratch/audit/FirstApproachPlan.lean`; statements verbatim. -/

@[expose] public section

namespace VPFPChaos.Stops

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

variable {I : Interaction}

/-- `r_* > 0` for `N ≥ 3`. -/
theorem rStar_pos {N : ℕ} (hN : 3 ≤ N) : 0 < rStar N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos hN1
  unfold rStar
  exact inv_pos.2 (mul_pos hN0 hlog)

/-- `velU` is positive for `M ≥ 1`. -/
theorem velU_pos {N : ℕ} {M : ℝ} (hM : 1 ≤ M) : 0 < velU N M := by
  unfold velU
  have h1 : 0 ≤ 2 * M * Real.sqrt (Lg N) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  linarith

/-- Two distinct periods are at distance at least `1`. -/
theorem periods_sep (G : Geometry) {n m : Pos} (hn : n ∈ G.periods) (hm : m ∈ G.periods)
    (hnm : n ≠ m) : 1 ≤ ‖n - m‖ := by
  have hd : n - m ∈ G.periods := Geometry.sub_mem_periods G hn hm
  have h0 : n - m ≠ 0 := sub_ne_zero.2 hnm
  cases G with
  | whole =>
    have : n - m = 0 := by simpa [Geometry.periods] using hd
    exact absurd this h0
  | torus => exact VPFPChaos.Hierarchy.lattice_norm_ge _ hd h0

theorem phiCut_contDiff {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => phiCut N M Φ q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hr := rStar_pos (N := N) hN
  by_cases hq : q.1 = 0
  · have hev : (fun q' : Phase => phiCut N M Φ q'.1 q'.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {q' : Phase | ‖q'.1‖ < rStar N / 2} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have hmem : q ∈ {q' : Phase | ‖q'.1‖ < rStar N / 2} := by
        show ‖q.1‖ < rStar N / 2
        rw [hq, norm_zero]
        linarith
      filter_upwards [hopen.mem_nhds hmem] with q' hq'
      show phiCut N M Φ q'.1 q'.2 = 0
      unfold phiCut
      have hA : (4 * ‖q'.1‖ ^ 2 / rStar N ^ 2 - 1) / 3 ≤ 0 := by
        have h3 : ‖q'.1‖ ^ 2 ≤ (rStar N / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hq') 2
        have h4 : 4 * ‖q'.1‖ ^ 2 / rStar N ^ 2 ≤ 1 := by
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
        (4 * ‖q'.1‖ ^ 2 / rStar N ^ 2 - 1) / 3) :=
      (((contDiff_const.mul hz2).div_const (rStar N ^ 2)).sub contDiff_const).div_const 3
    have hB' : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        ‖q'.2‖ ^ 2 / velU N M ^ 2 - 1) :=
      ((hu2.div_const (velU N M ^ 2))).sub contDiff_const
    have hS1 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        Real.smoothTransition ((4 * ‖q'.1‖ ^ 2 / rStar N ^ 2 - 1) / 3)) :=
      Real.smoothTransition.contDiff.comp hA'
    have hS2 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase =>
        1 - Real.smoothTransition (‖q'.2‖ ^ 2 / velU N M ^ 2 - 1)) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp hB')
    unfold phiCut
    exact ((hS1.contDiffAt.mul hS2.contDiffAt).mul hΦ)

theorem phiCut_compact {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    HasCompactSupport (fun q : Phase => phiCut N M Φ q.1 q.2) := by
  apply HasCompactSupport.intro (K := Metric.closedBall (0 : Pos) (1 / 8) ×ˢ
    Metric.closedBall (0 : Pos) (2 * velU N M))
  · exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  · intro q hq
    show phiCut N M Φ q.1 q.2 = 0
    have hv := velU_pos (N := N) hM
    by_cases hz : ‖q.1‖ ≤ 1 / 8
    · have hu : 2 * velU N M < ‖q.2‖ := by
        by_contra hcon
        push_neg at hcon
        exact hq (Set.mk_mem_prod (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hcon))
      have hbig : 1 ≤ ‖q.2‖ ^ 2 / velU N M ^ 2 - 1 := by
        have h4 : 4 < ‖q.2‖ ^ 2 / velU N M ^ 2 := by
          rw [lt_div_iff₀ (pow_pos hv 2)]
          nlinarith [norm_nonneg q.2]
        linarith
      unfold phiCut
      rw [Real.smoothTransition.one_of_one_le hbig, sub_self, mul_zero, zero_mul]
    · push_neg at hz
      unfold phiCut
      rw [h.supp q.1 q.2 hz]
      simp

theorem phiCut_supp {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (z u : Pos) (hz : 1 / 8 < ‖z‖) :
    phiCut N M Φ z u = 0 := by
  unfold phiCut
  rw [h.supp z u hz]
  simp

theorem phiCut_nonneg {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (z u : Pos) :
    0 ≤ phiCut N M Φ z u := by
  unfold phiCut
  exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))) (h.range z u).1

theorem phiCut_eq {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} {z u : Pos} (hz : rStar N ≤ ‖z‖)
    (hu : ‖u‖ ≤ velU N M) : phiCut N M Φ z u = Φ z u := by
  have hr := rStar_pos (N := N) hN
  have hv := velU_pos (N := N) hM
  have hA : 1 ≤ (4 * ‖z‖ ^ 2 / rStar N ^ 2 - 1) / 3 := by
    have h3 : rStar N ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr.le hz 2
    have h4 : 1 ≤ ‖z‖ ^ 2 / rStar N ^ 2 := (one_le_div (pow_pos hr 2)).2 h3
    have e : 4 * ‖z‖ ^ 2 / rStar N ^ 2 = 4 * (‖z‖ ^ 2 / rStar N ^ 2) := by ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hB : ‖u‖ ^ 2 / velU N M ^ 2 - 1 ≤ 0 := by
    have h5 : ‖u‖ ^ 2 ≤ velU N M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h6 : ‖u‖ ^ 2 / velU N M ^ 2 ≤ 1 := (div_le_one (pow_pos hv 2)).2 h5
    linarith
  unfold phiCut
  rw [Real.smoothTransition.one_of_one_le hA, Real.smoothTransition.zero_of_nonpos hB]
  ring

/-- Two periods are at distance `≥ 1`: a function supported in `|z| ≤ 1/8` has at most one nonzero term. -/
theorem perSum_eq {β : Type*} [AddCommMonoid β] [TopologicalSpace β] [T2Space β] (G : Geometry) {h : Phase → β}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) {n : Pos} (hn : n ∈ G.periods) {z u : Pos} (hz : ‖z - n‖ < 1 / 2) :
    perSum G h (z, u) = h (z - n, u) := by
  unfold perSum
  refine tsum_eq_single (⟨n, hn⟩ : G.periods) ?_
  intro b hb
  have hbn : (b : Pos) ≠ n := fun h' => hb (Subtype.ext h')
  have h1 := periods_sep G b.2 hn hbn
  have key : ‖z - (b : Pos)‖ = ‖((b : Pos) - n) - (z - n)‖ := by
    rw [← norm_neg]; congr 1; abel
  have hfar : 1 / 8 < ‖z - (b : Pos)‖ := by
    rw [key]
    have := norm_sub_norm_le ((b : Pos) - n) (z - n)
    linarith
  exact hs _ _ hfar

theorem perSum_eq_zero {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (G : Geometry) {h : Phase → β}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) {z u : Pos} (hz : 1 / 8 < Metric.infDist z G.periods) :
    perSum G h (z, u) = 0 := by
  unfold perSum
  have hz0 : ∀ b : G.periods, h ((z, u).1 - (b : Pos), (z, u).2) = 0 := fun b =>
    hs _ _ (lt_of_lt_of_le hz (by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem b.2))
  exact (tsum_congr hz0).trans tsum_zero

/-- The periodic sum of a smooth compactly supported function is smooth (locally one term). -/
theorem perSum_contDiff (G : Geometry) {h : Phase → ℝ} (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0)
    (hc : ContDiff ℝ (⊤ : ℕ∞) h) : ContDiff ℝ (⊤ : ℕ∞) (perSum G h) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hd : 1 / 8 < Metric.infDist q.1 G.periods
  · have hopen : IsOpen {q' : Phase | 1 / 8 < Metric.infDist q'.1 G.periods} :=
      isOpen_lt continuous_const ((Metric.continuous_infDist_pt G.periods).comp continuous_fst)
    have hev : perSum G h =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hd] with q' hq'
      exact perSum_eq_zero G hs (z := q'.1) (u := q'.2) hq'
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at hd
    obtain ⟨n, hn, hnd⟩ := (isClosed_periods G).exists_infDist_eq_dist ⟨0, Geometry.zero_mem_periods G⟩ q.1
    have hnq : ‖q.1 - n‖ ≤ 1 / 8 := by
      have h1 : dist q.1 n ≤ 1 / 8 := hnd ▸ hd
      rwa [dist_eq_norm] at h1
    have hopen : IsOpen {q' : Phase | ‖q'.1 - n‖ < 1 / 2} :=
      isOpen_lt ((continuous_norm).comp (continuous_fst.sub continuous_const)) continuous_const
    have hq2 : q ∈ {q' : Phase | ‖q'.1 - n‖ < 1 / 2} := by
      show ‖q.1 - n‖ < 1 / 2
      linarith
    have hev : perSum G h =ᶠ[𝓝 q] fun q' : Phase => h (q'.1 - n, q'.2) := by
      filter_upwards [hopen.mem_nhds hq2] with q' hq'
      exact perSum_eq G hs hn (u := q'.2) (show ‖q'.1 - n‖ < 1 / 2 from hq')
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase => h (q'.1 - n, q'.2)) :=
      hc.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact hsm.contDiffAt.congr_of_eventuallyEq hev

/-- Global bound on the iterated derivatives (orders at most `3`) of a periodic sum of a compactly
supported smooth function. -/
theorem perSum_iter_bound (G : Geometry) {g : Phase → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) g)
    (hcs : HasCompactSupport g) (hs : ∀ z u, 1 / 8 < ‖z‖ → g (z, u) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 3, ∀ q : Phase, ‖iteratedFDeriv ℝ i (perSum G g) q‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hcs.exists_bound_iteratedFDeriv hc 3
  refine ⟨C, hC0, fun i hi q => ?_⟩
  by_cases hd : 1 / 8 < Metric.infDist q.1 G.periods
  · have hopen : IsOpen {q' : Phase | 1 / 8 < Metric.infDist q'.1 G.periods} :=
      isOpen_lt continuous_const ((Metric.continuous_infDist_pt G.periods).comp continuous_fst)
    have hev : perSum G g =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hd] with q' hq'
      exact perSum_eq_zero G hs (z := q'.1) (u := q'.2) hq'
    have h0 : iteratedFDeriv ℝ i (perSum G g) q = iteratedFDeriv ℝ i (fun _ : Phase => (0 : ℝ)) q :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hev i).eq_of_nhds
    rw [h0]
    simpa using hC0
  · push_neg at hd
    obtain ⟨n, hn, hnd⟩ := (isClosed_periods G).exists_infDist_eq_dist ⟨0, Geometry.zero_mem_periods G⟩ q.1
    have hopen : IsOpen {q' : Phase | ‖q'.1 - n‖ < 1 / 2} :=
      isOpen_lt ((continuous_norm).comp (continuous_fst.sub continuous_const)) continuous_const
    have hq2 : q ∈ {q' : Phase | ‖q'.1 - n‖ < 1 / 2} := by
      show ‖q.1 - n‖ < 1 / 2
      have h1 : dist q.1 n ≤ 1 / 8 := hnd ▸ hd
      rw [dist_eq_norm] at h1
      linarith
    have hev : perSum G g =ᶠ[𝓝 q] fun q' : Phase => g (q'.1 - n, q'.2) := by
      filter_upwards [hopen.mem_nhds hq2] with q' hq'
      exact perSum_eq G hs hn (u := q'.2) (show ‖q'.1 - n‖ < 1 / 2 from hq')
    have ha : (fun q' : Phase => g (q'.1 - n, q'.2)) = fun q' : Phase => g (q' + (-(n : Pos), 0)) := by
      funext q'
      congr 1
      exact Prod.ext (by simp [sub_eq_add_neg]) (by simp)
    have h0 : iteratedFDeriv ℝ i (perSum G g) q =
        iteratedFDeriv ℝ i (fun q' : Phase => g (q'.1 - n, q'.2)) q :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hev i).eq_of_nhds
    rw [h0, ha, iteratedFDeriv_comp_add_right]
    exact hC i hi _

/-- Composition with a continuous linear map keeps the iterated derivative bound, up to the
factor `‖L‖ ^ i`. -/
theorem iter_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] Phase}
    {P : Phase → ℝ} {C : ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) {i : ℕ}
    (hC : ∀ q : Phase, ‖iteratedFDeriv ℝ i P q‖ ≤ C) (w : E) :
    ‖iteratedFDeriv ℝ i (P ∘ L) w‖ ≤ ‖L‖ ^ i * C := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hP w (by simp)]
  have hm := (iteratedFDeriv ℝ i P (L w)).norm_compContinuousLinearMap_le (fun _ : Fin i => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  have h1 := hC (L w)
  have hL : 0 ≤ ‖L‖ ^ i := by positivity
  calc _ ≤ _ := hm
    _ ≤ C * ‖L‖ ^ i := mul_le_mul_of_nonneg_right h1 hL
    _ = ‖L‖ ^ i * C := by ring

/-- The derivatives are bounded: they are those of a compactly supported function at `(z - n, u)`. -/
theorem psiPair_C3b {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    ∃ K : ℝ, IsC3b (psiPair I N M Φ) K := by
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => phiCut N M Φ q.1 q.2) :=
    phiCut_contDiff hN hM h
  have hgcs : HasCompactSupport (fun q : Phase => phiCut N M Φ q.1 q.2) :=
    phiCut_compact hN hM h
  have hgs : ∀ z u, 1 / 8 < ‖z‖ → (fun q : Phase => phiCut N M Φ q.1 q.2) (z, u) = 0 :=
    fun z u hz => phiCut_supp h z u hz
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
  have hψ : psiPair I N M Φ = perSum I.geom (fun q : Phase => phiCut N M Φ q.1 q.2) ∘ L := by
    funext w
    exact rfl
  have hP : ContDiff ℝ (⊤ : ℕ∞) (perSum I.geom (fun q : Phase => phiCut N M Φ q.1 q.2)) :=
    perSum_contDiff I.geom hgs hgc
  have hK : ∀ i ≤ 3, ‖L‖ ^ i ≤ (1 + ‖L‖) ^ 3 := by
    intro i hi
    have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
    calc ‖L‖ ^ i ≤ (1 + ‖L‖) ^ i := pow_le_pow_left₀ hL0 (by linarith) i
      _ ≤ (1 + ‖L‖) ^ 3 := pow_le_pow_right₀ (by linarith) hi
  refine ⟨(1 + ‖L‖) ^ 3 * C, ?_⟩
  rw [hψ]
  have hP3 : ContDiff ℝ 3 (perSum I.geom (fun q : Phase => phiCut N M Φ q.1 q.2) ∘ L) :=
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

theorem psiPair_nonneg {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase) :
    0 ≤ psiPair I N M Φ w := by
  unfold psiPair perSum
  exact tsum_nonneg fun n => phiCut_nonneg h _ _

end VPFPChaos.Stops
