module

public import CoulombCutoff.Long.S5Paths.PathcountCore
public import CoulombCutoff.Long.S1Intro.VacuumEst
public import CoulombCutoff.Long.S2Law.VPBoundsLong

/-!
# rev3 §5.7: two-time visit estimates, volume tools (node B.5.11)

Tools for `visit_two_time_one` and `visit_two_time_two` of `Long/S5Paths/ProofPaths.lean`
(rev3 L1994-2001): the volume of a ball of `Pos` (`visitAux_closedBall`), the Liouville + Lipschitz
estimate for one visit (`visitAux_one`), the fibrewise estimate with `eq:disp` for two visits
(`visitAux_two`), the bound of the reference density on `[0, T]` (`visitAux_ref_le`), `μ_a ≤ G dz`
(`visitAux_vlasov_le`), and the uniform Lipschitz constant of `φ_{a+s,a}` (`visitAux_lip`).

Differs from the paper: none (the constants are not tracked).

Main declarations: `visitAux_one`, `visitAux_two`, `visitAux_ref_le`, `visitAux_lip`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- Volume of the unit ball of `Pos`. -/
noncomputable def visitUnitVol : ENNReal := volume (ball (0 : Pos) 1)

/-- The unit ball has finite volume. -/
theorem visitUnitVol_lt_top : visitUnitVol < ⊤ := measure_ball_lt_top

/-- Volume of a closed ball of `Pos`. -/
theorem visitAux_closedBall (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ 3) * visitUnitVol := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]; rfl

/-- The `f`-volume of a preimage of a position ball times a velocity ball. -/
theorem visitAux_one {Ψ : Phase → Phase} (hmp : MeasurePreserving Ψ volume volume) (zi : Phase)
    (R ρ K : ℝ) (p : Pos) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hL : ∀ z, ‖Ψ z - Ψ zi‖ ≤ K * ‖z - zi‖) :
    volume {z : Phase | ‖z - zi‖ ≤ R ∧ ‖(Ψ z).1 - p‖ ≤ ρ} ≤
      ENNReal.ofReal (ρ ^ 3 * (K * R) ^ 3) * (visitUnitVol * visitUnitVol) := by
  have hsub : {z : Phase | ‖z - zi‖ ≤ R ∧ ‖(Ψ z).1 - p‖ ≤ ρ} ⊆
      Ψ ⁻¹' (closedBall p ρ ×ˢ closedBall (Ψ zi).2 (K * R)) := by
    rintro z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa [dist_eq_norm] using h2
    · have : ‖(Ψ z).2 - (Ψ zi).2‖ ≤ ‖Ψ z - Ψ zi‖ := by simpa using norm_snd_le (Ψ z - Ψ zi)
      simp only [mem_closedBall, dist_eq_norm]
      exact this.trans ((hL z).trans (mul_le_mul_of_nonneg_left h1 hK))
  refine (measure_mono hsub).trans ?_
  rw [hmp.measure_preimage (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, visitAux_closedBall _ hρ,
    visitAux_closedBall _ (mul_nonneg hK hR)]
  rw [ENNReal.ofReal_mul (by positivity)]
  rw [show ∀ a b c d : ENNReal, a * c * (b * d) = a * b * (c * d) from fun a b c d => by ring]

/-- `W` is bounded for a datum `eq:data` (from the decay). -/
theorem visitAux_W_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ z, W z ≤ F := by
  obtain ⟨CW, hCW⟩ := hD.W_decay
  refine ⟨|CW|, abs_nonneg _, fun z => ?_⟩
  have h1 : 1 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [norm_nonneg z.2])
  have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hs1 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hD.n_gt])
  calc W z ≤ CW * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := hCW z
    _ ≤ |CW| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hs0
    _ ≤ |CW| := mul_le_of_le_one_right (abs_nonneg _) hs1

/-- The reference density is bounded on `[0, T]` uniformly in `f, φ, N` (`referenceDensity_bounds`
and `W ≲ 1`). -/
theorem visitAux_ref_le {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ}
    {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ Gm : ℝ, 0 ≤ Gm ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
        referenceDensity ϕ Cg W fin φ N t z ≤ Gm := by
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨F, hF0, hF⟩ := visitAux_W_le hP.datum
  refine ⟨|Cr| * F, by positivity, fun f φ N Kε hS t ht z => ?_⟩
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := hb z
  have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
      referenceDensity ϕ Cg W fin φ N t z * ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≥ 0 := by
    have := hpos z
    positivity
  have hW := hF (φ 0 t z)
  have : referenceDensity ϕ Cg W fin φ N t z ≤ Cr * transportedWeight W φ t z := by linarith
  calc _ ≤ Cr * transportedWeight W φ t z := this
    _ ≤ |Cr| * transportedWeight W φ t z := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le
    _ ≤ |Cr| * F := mul_le_mul_of_nonneg_left hW (abs_nonneg _)

/-- Fibrewise bound with the dispersion hypothesis: the preimage under a measure preserving `Ψ`
of `{x ∈ B(p, ρ₁), (Θ y).1 ∈ B(q, ρ₂)}` has volume `≤ C ρ₁³ (ρ₂/κ)³` if `κ |v - v'| ≤ |X(x,v) - X(x,v')|`. -/
theorem visitAux_two {Ψ Θ : Phase → Phase} (hmp : MeasurePreserving Ψ volume volume)
    (hΘ : Continuous Θ) {κ : ℝ} (hκ : 0 < κ)
    (hdisp : ∀ x v v' : Pos, κ * ‖v - v'‖ ≤ ‖(Θ (x, v)).1 - (Θ (x, v')).1‖) (p q : Pos)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    volume {z : Phase | ‖(Ψ z).1 - p‖ ≤ ρ₁ ∧ ‖(Θ (Ψ z)).1 - q‖ ≤ ρ₂} ≤
      ENNReal.ofReal (ρ₁ ^ 3 * (2 * ρ₂ / κ) ^ 3) * (visitUnitVol * visitUnitVol) := by
  set B : Set Phase := {y | ‖y.1 - p‖ ≤ ρ₁ ∧ ‖(Θ y).1 - q‖ ≤ ρ₂} with hB
  have hBc : IsClosed B := by
    have h1 : IsClosed {y : Phase | ‖y.1 - p‖ ≤ ρ₁} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {y : Phase | ‖(Θ y).1 - q‖ ≤ ρ₂} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hpre : {z : Phase | ‖(Ψ z).1 - p‖ ≤ ρ₁ ∧ ‖(Θ (Ψ z)).1 - q‖ ≤ ρ₂} = Ψ ⁻¹' B := rfl
  rw [hpre, hmp.measure_preimage hBc.measurableSet.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hBc.measurableSet]
  have hfib : ∀ x : Pos, volume (Prod.mk x ⁻¹' B) ≤
      (closedBall p ρ₁).indicator (fun _ => ENNReal.ofReal ((2 * ρ₂ / κ) ^ 3) * visitUnitVol) x := by
    intro x
    by_cases hx : x ∈ closedBall p ρ₁
    · rw [Set.indicator_of_mem hx]
      by_cases hne : (Prod.mk x ⁻¹' B).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        have hsub : Prod.mk x ⁻¹' B ⊆ closedBall v₀ (2 * ρ₂ / κ) := by
          intro v hv
          simp only [mem_closedBall, dist_eq_norm]
          have h1 := hdisp x v v₀
          have h2 : ‖(Θ (x, v)).1 - (Θ (x, v₀)).1‖ ≤ 2 * ρ₂ := by
            have a1 := hv.2
            have a2 := hv₀.2
            calc ‖(Θ (x, v)).1 - (Θ (x, v₀)).1‖
                = ‖((Θ (x, v)).1 - q) - ((Θ (x, v₀)).1 - q)‖ := by congr 1; abel
              _ ≤ ‖(Θ (x, v)).1 - q‖ + ‖(Θ (x, v₀)).1 - q‖ := norm_sub_le _ _
              _ ≤ 2 * ρ₂ := by linarith
          rw [le_div_iff₀ hκ]
          linarith
        refine (measure_mono hsub).trans (le_of_eq ?_)
        rw [visitAux_closedBall _ (by positivity)]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]; simp
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hv
        exact hx (by simpa [mem_closedBall, dist_eq_norm] using hv.1)
      rw [this]; simp
  refine (lintegral_mono hfib).trans ?_
  rw [lintegral_indicator_const measurableSet_closedBall, visitAux_closedBall _ hρ₁,
    ENNReal.ofReal_mul (by positivity)]
  rw [show ∀ a b c d : ENNReal, a * c * (b * d) = a * b * (c * d) from fun a b c d => by ring]
  refine le_of_eq ?_
  ring

/-- A bounded density: `μ_a ≤ G · volume`. -/
theorem visitAux_vlasov_le {g : ℝ → Phase → ℝ} {a Gm : ℝ} (h : ∀ z, g a z ≤ Gm) (S : Set Phase) :
    vlasovMeasure g a S ≤ ENNReal.ofReal Gm * volume S := by
  have : vlasovMeasure g a ≤ ENNReal.ofReal Gm • volume := by
    unfold vlasovMeasure
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (h z))
  exact this S

/-- Lipschitz bound of the flow `φ_{a+s, a}` in the norm of `Phase`, uniform in the scale. -/
theorem visitAux_lip {ω : ℝ} {T : ℝ} {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hD : IsLongDatum W n fin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → Phase → ℝ), IsClassicalVPSolution ω f → f 0 = fin →
      ∀ (φ : ℝ → ℝ → Phase → Phase), IsVlasovCharacteristic ω f φ →
      ∀ a s : ℝ, 0 ≤ a → 0 ≤ s → a + s ≤ T → ∀ z z' : Phase,
        ‖φ (a + s) a z - φ (a + s) a z'‖ ≤ K * ‖z - z'‖ := by
  obtain ⟨Cφ, α, hCφ⟩ := vp_bounds_long ω hω T hT W n fin hD
  refine ⟨max Cφ 0, le_max_right _ _, fun f hf hf0 φ hφ a s ha hs has z z' => ?_⟩
  have hBd := hCφ f hf hf0 φ hφ
  have h1 := vacuum_flow_lipschitz hBd (s := a + s) (t := a) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ z z'
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end CoulombCutoff
