module

public import CoulombCutoff.Long.S5Paths.Impulse

/-!
# rev3 §5.2: auxiliary lemmas for the path tube estimate (node B.5.5)

Deterministic and measure-theoretic ingredients of `pathtube_bound` (rev3 L1642-1655):
uniform constants for the reference density (bounded density, bounded spatial density with an
integrable velocity profile) and the Lipschitz bound of the flow, and the single-time bound
for the `μ_{t_0}`-measure of a position-velocity box transported by the flow.

Main declarations: `pathAux_consts`, `pathAux_box_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- Uniform constants for the reference density and the flow: `g_t ≤ G` on `[0, T]`, the velocity
profile of `g_t(x, ·)` has lower integral `≤ R`, and the flows `φ_{s,t}` with `s, t ∈ [-1, T+1]` are
`Lip`-Lipschitz. -/
theorem pathAux_consts {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ G R Lip : ℝ, 0 ≤ G ∧ 0 ≤ R ∧ 0 ≤ Lip ∧
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε →
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z, 0 ≤ referenceDensity ϕ Cg W fin φ N t z ∧
            referenceDensity ϕ Cg W fin φ N t z ≤ G) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
            ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v)) ≤
              ENNReal.ofReal R) ∧
        (∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
            ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) := by
  obtain ⟨Cb, α, hCb⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨CW, hCW⟩ := hP.datum.W_decay
  have hn0 : 0 ≤ n := by linarith [hP.datum.n_gt]
  have hT := hP.T_pos
  set Cb' := |Cb| with hCb'
  set D : ℝ := Cb' * (T + 1 - -1) * T with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hT.le
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hint := vpLong_integrable_angleBr_rpow_neg hP.datum.n_gt
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hAng : ∀ w : Pos, angleBr w ^ (-n) ≤ 1 := fun w => by
    have h1 : 1 ≤ angleBr w := by
      unfold angleBr
      exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖])
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  refine ⟨|Cr| * |CW|, |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * I)),
    |Cb|, by positivity, by positivity, abs_nonneg _, ?_⟩
  intro f φ N Kε hS
  have hB := hCb f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have hgpos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z := by
    intro t ht z
    obtain ⟨-, hpos, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hpos z
  have hgW : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z, referenceDensity ϕ Cg W fin φ N t z ≤
      |Cr| * transportedWeight W φ t z := by
    intro t ht z
    obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hb z
    have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
        referenceDensity ϕ Cg W fin φ N t z *
          ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≥ 0 := by
      have := hpos z; positivity
    have h3 : referenceDensity ϕ Cg W fin φ N t z ≤ Cr * transportedWeight W φ t z := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht z
    refine ⟨(hgpos t ht z).le, (hgW t ht z).trans ?_⟩
    have hW := hCW (φ 0 t z)
    have : transportedWeight W φ t z ≤ |CW| := by
      unfold transportedWeight
      refine hW.trans ?_
      calc CW * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n)
          ≤ |CW| * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ |CW| * 1 := mul_le_mul_of_nonneg_left (hAng _) (abs_nonneg _)
        _ = |CW| := mul_one _
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · intro t ht x
    have hdisp : ∀ v : Pos, ‖v - (φ 0 t (x, v)).2‖ ≤ D := by
      intro v
      have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ y, ‖selfField ω f τ y‖ ≤ Cb' := fun τ hτ y =>
        (hB.field_le τ hτ y).trans (le_abs_self _)
      have h := vpLong_char_free_dist_le hS.char hE (abs_nonneg _) (by linarith)
        (a := -1) (b := T + 1) (t := t) ⟨by linarith, by linarith⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, v)
      have h2 : ‖(φ 0 t (x, v)).2 - v‖ ≤ ‖φ 0 t (x, v) - (x - t • v, v)‖ := by
        have := norm_snd_le (φ 0 t (x, v) - (x - t • v, v))
        simpa using this
      rw [norm_sub_rev]
      refine h2.trans (h.trans ?_)
      rw [hD]
      have : |t| ≤ T := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (by linarith))
    have hle : ∀ v : Pos, referenceDensity ϕ Cg W fin φ N t (x, v) ≤
        |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) := by
      intro v
      have hpe := angleBr_rpow_le hn0 v (φ 0 t (x, v)).2 (hdisp v)
      have hW := hCW (φ 0 t (x, v))
      have hWn : transportedWeight W φ t (x, v) ≤
          |CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)) := by
        unfold transportedWeight
        refine hW.trans ?_
        have : Real.sqrt (1 + ‖(φ 0 t (x, v)).2‖ ^ 2) ^ (-n) =
            angleBr (φ 0 t (x, v)).2 ^ (-n) := rfl
        rw [this]
        calc CW * angleBr (φ 0 t (x, v)).2 ^ (-n) ≤ |CW| * angleBr (φ 0 t (x, v)).2 ^ (-n) :=
              mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hpe (abs_nonneg _)
      exact (hgW t ht (x, v)).trans (mul_le_mul_of_nonneg_left hWn (abs_nonneg _))
    calc ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v))
        ≤ ∫⁻ v : Pos, ENNReal.ofReal
            (|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hle v)
      _ = ENNReal.ofReal (∫ v : Pos,
            |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((hint.const_mul _).const_mul _ |>.const_mul _)
            (Filter.Eventually.of_forall fun v => by
              have : 0 ≤ angleBr v ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
              positivity)]
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  · intro s hs t ht z z'
    have hfl := (hB.flow_bounds s hs t ht)
    have hd : Differentiable ℝ (φ s t) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ s t) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- The mass of a closed ball of `Pos`. -/
theorem pathAux_vol_closedBall (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]

/-- **Single-time box bound**: for `t₀, t₀ + s ∈ [0, T]` the `μ_{t₀}`-mass of the set of `z'` whose
flowed position (at elapsed time `s`) lies in `closedBall y r` and flowed velocity in
`closedBall u ρ` is `≤ vol(B_r) · min(G vol(B_ρ), R)` (volume preservation of the flow and the
bounds on the density `g_{t₀+s}`). -/
theorem pathAux_box_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {g : ℝ → Phase → ℝ} {ι : Phase → ℝ} (hg : ∀ t z, g t z = ι (φ 0 t z)) {T G R : ℝ}
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z, 0 ≤ g t z ∧ g t z ≤ G)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g t (x, v)) ≤
      ENNReal.ofReal R)
    {t₀ s : ℝ} (hts : t₀ + s ∈ Set.Icc (0 : ℝ) T)
    (y u : Pos) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    vlasovMeasure g t₀ {z' | ‖refPos φ t₀ s z' - y‖ ≤ r ∧ ‖refVel φ t₀ s z' - u‖ ≤ ρ} ≤
      (ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1)) *
        min (ENNReal.ofReal G * (ENNReal.ofReal (ρ ^ 3) * volume (ball (0 : Pos) 1)))
          (ENNReal.ofReal R) := by
  set ψ := φ (t₀ + s) t₀ with hψ
  have hmp : MeasurePreserving ψ volume volume :=
    hφ.measurePreserving_of_classical hω hf (t₀ + s) t₀
  have hemb : MeasurableEmbedding ψ := hφ.measurableEmbedding hω hf (t₀ + s) t₀
  set B : Set Phase := closedBall y r ×ˢ closedBall u ρ with hB
  have hBm : MeasurableSet B := measurableSet_closedBall.prod measurableSet_closedBall
  have hsub : {z' | ‖refPos φ t₀ s z' - y‖ ≤ r ∧ ‖refVel φ t₀ s z' - u‖ ≤ ρ} ⊆ ψ ⁻¹' B := by
    intro z' hz'
    simp only [Set.mem_preimage, hB, Set.mem_prod, mem_closedBall, dist_eq_norm]
    exact hz'
  refine (measure_mono hsub).trans ?_
  unfold vlasovMeasure
  rw [withDensity_apply _ (hemb.measurable hBm)]
  have hcomp : ∀ z, φ t₀ (t₀ + s) (ψ z) = z := fun z => by
    rw [hψ, IsVlasovCharacteristic.comp hω hf hφ, hφ.self]
  have h1 : ∫⁻ z in ψ ⁻¹' B, ENNReal.ofReal (g t₀ z) =
      ∫⁻ w in B, ENNReal.ofReal (g (t₀ + s) w) := by
    have := hmp.setLIntegral_comp_preimage_emb hemb
      (fun w => ENNReal.ofReal (g t₀ (φ t₀ (t₀ + s) w))) B
    simp only [hcomp] at this
    rw [this]
    refine setLIntegral_congr_fun hBm fun w _ => ?_
    rw [hg t₀, hg (t₀ + s) w, IsVlasovCharacteristic.comp hω hf hφ]
  rw [h1, hB, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ?_
  have hin : ∀ x : Pos, ∫⁻ v in closedBall u ρ, ENNReal.ofReal (g (t₀ + s) (x, v)) ≤
      min (ENNReal.ofReal G * (ENNReal.ofReal (ρ ^ 3) * volume (ball (0 : Pos) 1)))
        (ENNReal.ofReal R) := by
    intro x
    refine le_min ?_ ?_
    · calc ∫⁻ v in closedBall u ρ, ENNReal.ofReal (g (t₀ + s) (x, v))
          ≤ ∫⁻ v in closedBall u ρ, ENNReal.ofReal G :=
            lintegral_mono fun v => ENNReal.ofReal_le_ofReal ((hG _ hts _).2)
        _ = ENNReal.ofReal G * volume (closedBall u ρ) := setLIntegral_const _ _
        _ = _ := by rw [pathAux_vol_closedBall u hρ]
    · exact (setLIntegral_le_lintegral _ _).trans (hR _ hts x)
  calc ∫⁻ x in closedBall y r, ∫⁻ v in closedBall u ρ, ENNReal.ofReal (g (t₀ + s) (x, v))
      ≤ ∫⁻ x in closedBall y r, min (ENNReal.ofReal G *
          (ENNReal.ofReal (ρ ^ 3) * volume (ball (0 : Pos) 1))) (ENNReal.ofReal R) :=
        lintegral_mono fun x => hin x
    _ = _ := by
        rw [setLIntegral_const, pathAux_vol_closedBall y hr, mul_comm]

/-- Single-time spatial ball bound with no restriction on the flowed velocity. -/
theorem pathAux_pos_ball_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {g : ℝ → Phase → ℝ} {ι : Phase → ℝ} (hg : ∀ t z, g t z = ι (φ 0 t z))
    {R t₀ s : ℝ}
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (t₀ + s) (x, v)) ≤ ENNReal.ofReal R)
    (y : Pos) {r : ℝ} (hr : 0 ≤ r) :
    vlasovMeasure g t₀ {z' | ‖refPos φ t₀ s z' - y‖ ≤ r} ≤
      ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) * ENNReal.ofReal R := by
  let ψ := φ (t₀ + s) t₀
  have hmp : MeasurePreserving ψ volume volume :=
    hφ.measurePreserving_of_classical hω hf (t₀ + s) t₀
  have hemb : MeasurableEmbedding ψ := hφ.measurableEmbedding hω hf (t₀ + s) t₀
  let B : Set Phase := closedBall y r ×ˢ Set.univ
  have hBm : MeasurableSet B := measurableSet_closedBall.prod MeasurableSet.univ
  have hsub : {z' | ‖refPos φ t₀ s z' - y‖ ≤ r} ⊆ ψ ⁻¹' B := by
    intro z' hz'
    exact ⟨by simpa only [mem_closedBall, dist_eq_norm, Set.mem_setOf_eq, refPos, ψ] using hz', trivial⟩
  refine (measure_mono hsub).trans ?_
  unfold vlasovMeasure
  rw [withDensity_apply _ (hemb.measurable hBm)]
  have hcomp (z : Phase) : φ t₀ (t₀ + s) (ψ z) = z := by
    dsimp [ψ]
    rw [IsVlasovCharacteristic.comp hω hf hφ, hφ.self]
  have h₁ : ∫⁻ z in ψ ⁻¹' B, ENNReal.ofReal (g t₀ z) =
      ∫⁻ w in B, ENNReal.ofReal (g (t₀ + s) w) := by
    have h := hmp.setLIntegral_comp_preimage_emb hemb
      (fun w => ENNReal.ofReal (g t₀ (φ t₀ (t₀ + s) w))) B
    simp only [hcomp] at h
    rw [h]
    refine setLIntegral_congr_fun hBm fun w _ => ?_
    rw [hg t₀, hg (t₀ + s) w, IsVlasovCharacteristic.comp hω hf hφ]
  rw [h₁, show B = closedBall y r ×ˢ Set.univ from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]
  refine (lintegral_prod_le _).trans ?_
  calc
    _ ≤ ∫⁻ _x in closedBall y r, ENNReal.ofReal R := lintegral_mono hR
    _ = _ := by
      rw [setLIntegral_const, pathAux_vol_closedBall y hr, mul_comm (ENNReal.ofReal R)]

/-- `d/ds x_s(z) = v_s(z)` (the characteristic equation `ẋ = v`, rev3 L1640). -/
theorem pathAux_refPos_hasDerivAt {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (a : ℝ) (z : Phase) (r : ℝ) :
    HasDerivAt (fun r => refPos φ a r z) (refVel φ a r z) r := by
  have h := (hφ.deriv a z (a + r)).comp_const_add a r
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ (a + r) a z)).comp_hasDerivAt r h
  exact h2

/-- Relative velocity bound: if the flow is `Lip`-Lipschitz and `phaseDist z z' ≤ D`, the relative
reference velocity at an elapsed time `r ∈ [0, L]` is at most `Lip D`. -/
theorem pathAux_relvel_le {φ : ℝ → ℝ → Phase → Phase} {T Lip D : ℝ} {t₀ L : ℝ} (ht₀ : 0 ≤ t₀)
    (hL : t₀ + L ≤ T)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖)
    {z z' : Phase} (hz : phaseDist z z' ≤ D) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) L)
    (hLip0 : 0 ≤ Lip) : ‖refVel φ t₀ r z' - refVel φ t₀ r z‖ ≤ Lip * D := by
  have hLr := hLip (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2, hr.1]⟩ t₀
    ⟨by linarith, by linarith [hr.2, hr.1]⟩ z' z
  have hv : ‖refVel φ t₀ r z' - refVel φ t₀ r z‖ ≤ ‖φ (t₀ + r) t₀ z' - φ (t₀ + r) t₀ z‖ := by
    have := norm_snd_le (φ (t₀ + r) t₀ z' - φ (t₀ + r) t₀ z)
    simpa [refVel] using this
  have hn : ‖z' - z‖ ≤ D := by
    rw [norm_sub_rev]
    refine le_trans ?_ hz
    rw [Prod.norm_def, phaseDist, Prod.fst_sub, Prod.snd_sub]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hv.trans (hLr.trans (mul_le_mul_of_nonneg_left hn hLip0))

/-- Relative displacement over a time step: if the flow is `Lip`-Lipschitz and
`phaseDist z z' ≤ D`, the relative position `x_s(z') - x_s(z)` moves by at most `Lip D |s₂ - s₁|`
between elapsed times `s₁, s₂ ∈ [0, L]` (relative speeds `O(W)`, rev3 L1642-1655). -/
theorem pathAux_relpos_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T Lip D : ℝ} {t₀ L : ℝ} (ht₀ : 0 ≤ t₀) (hL : t₀ + L ≤ T)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖)
    {z z' : Phase} (hz : phaseDist z z' ≤ D) {s₁ s₂ : ℝ} (h1 : s₁ ∈ Set.Icc (0 : ℝ) L)
    (h2 : s₂ ∈ Set.Icc (0 : ℝ) L) (hLip0 : 0 ≤ Lip) :
    ‖(refPos φ t₀ s₂ z' - refPos φ t₀ s₂ z) - (refPos φ t₀ s₁ z' - refPos φ t₀ s₁ z)‖ ≤
      Lip * D * ‖s₂ - s₁‖ := by
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt
      (fun r => refPos φ t₀ r z' - refPos φ t₀ r z) (refVel φ t₀ r z' - refVel φ t₀ r z)
      (Set.Icc (0 : ℝ) L) r := fun r _ =>
    ((pathAux_refPos_hasDerivAt hφ t₀ z' r).sub (pathAux_refPos_hasDerivAt hφ t₀ z r)).hasDerivWithinAt
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) L, ‖refVel φ t₀ r z' - refVel φ t₀ r z‖ ≤ Lip * D :=
    fun r hr => pathAux_relvel_le ht₀ hL hLip hz hr hLip0
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _) h1 h2

end CoulombCutoff
