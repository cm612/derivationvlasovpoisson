module

public import RepulsiveChaos.Restart.Shell.Taylor.FlowDisplacement
public import RepulsiveChaos.Restart.Shell.Taylor.Cost
public import RepulsiveChaos.Restart.Shell.Taylor.Annulus

/-! TS7: integration of the fixed-lag cost over the lag interval. On the lag interval the clamped
`visitG` / `annG` integrands of the library coincide with the unclamped ones of `shellVisit` and
`shellAnnulus`, which gives the integrability and the identity `charge ∫ c = U w (...)` up to the
length of the lag interval (at most `lagEnd`). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Visit integrand of `shellVisit` at lag `u`. -/
noncomputable def vfun (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (ball : ℝ) (u : ℝ) : ℝ :=
  if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
    shellEll δ N late sh.r + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0

/-- Annulus integrand (without the crossing flag) at lag `u`, with the window parameter `w`. -/
noncomputable def afun (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (ball w : ℝ) (u : ℝ) : ℝ :=
  if |‖relRefPos φ t u z z'‖ - sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
    shellEll δ N late sh.r + min 1 (sh.r + ‖relRefVel φ t u z z'‖) else 0

lemma ite_ell_bound (P : Prop) [Decidable P] (ell r x : ℝ) (hell : 0 ≤ ell) (hr : 0 ≤ r)
    (hx : 0 ≤ x) : ‖(if P then ell + min 1 (r + x) else 0)‖ ≤ ell + 1 := by
  split_ifs with h
  · have hm0 : 0 ≤ min 1 (r+x) := le_min zero_le_one (by linarith)
    rw [Real.norm_of_nonneg (by linarith)]
    linarith [min_le_left 1 (r+x)]
  · rw [norm_zero]; linarith

lemma lagStart_nonneg (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : (1:ℝ) ≤ N) (late : Bool) :
    0 ≤ lagStart δ N late := by
  unfold lagStart
  split_ifs
  · unfold radiusR
    exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

lemma lagStart_le_lagEnd (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : (1:ℝ) ≤ N) (late : Bool) :
    lagStart δ N late ≤ lagEnd δ N late := by
  unfold lagStart
  split_ifs
  · exact radiusR_le_lagEnd δ hδ N hN late
  · exact lagEnd_nonneg δ hδ N hN late


/-- (TS7) Integration of the bound of TS5 over the lags: `B U w (min w 1 · visit + annulus)`. -/
theorem lag_cost_integral (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, ∀ w ∈ Icc (0:ℝ) 1,
        let c : ℝ → ℝ := fun u => ((max sh.r (coreRadius δ N))^2)⁻¹*
            (w^2*sh.r^3 + w^2*(if ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0) +
             w*(if sh.crossesCore = true ∧ |‖relRefPos φ t u z z'‖-sh.r| ≤ ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖ ≤ ball*sh.r then
                shellEll δ N late sh.r+min 1 (sh.r+‖relRefVel φ t u z z'‖) else 0))
        IntegrableOn c (Icc (lagStart δ N late) (lagEnd δ N late)) volume ∧
        charge N*∫ u in Icc (lagStart δ N late) (lagEnd δ N late), c u ≤
          shellTaylorCost δ N late sh ball φ t z z' w := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₁, hN₁⟩ := outer_avgTau_eventually δ hδ' (pad/2) (by linarith)
  refine ⟨N₁, ?_⟩
  intro N f φ t late sh hN hS z z' w hw
  intro c
  have hNr : (1:ℝ) ≤ N := by
    have h2N : (2:ℝ) ≤ N := by exact_mod_cast hS.two_le
    linarith
  have hN1 : N₁ ≤ N := hN
  have hLpad : lagEnd δ N late ≤ pad/2 := le_trans (lagEnd_le_avgTau δ hδ N hNr late) (hN₁ N hN1)
  have hL0 : 0 ≤ lagEnd δ N late := lagEnd_nonneg δ hδ N hNr late
  have hls0 : 0 ≤ lagStart δ N late := lagStart_nonneg δ hδ N hNr late
  have hlsL : lagStart δ N late ≤ lagEnd δ N late := lagStart_le_lagEnd δ hδ N hNr late
  have hr : 0 < sh.r := hS.valid.1
  have hT0 : 0 ≤ T := le_trans hS.time.1 hS.time.2
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hw0 : 0 ≤ w := hw.1
  have hell : 0 ≤ shellEll δ N late sh.r := by
    unfold shellEll
    exact div_nonneg hr.le hL0
  have hwin0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hwinb : T + pad/2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad/2 := by linarith
  have hφ : ReferenceFlow T pad f φ := hS.flow.1
  have hI : MeasurableSet (Icc (lagStart δ N late) (lagEnd δ N late)) := measurableSet_Icc
  -- clamp identity on the lag interval
  have hcl : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      max 0 (min (T+pad/2) (t+u)) = t+u := by
    intro u hu
    have h1 : t+u ≤ T+pad/2 := by linarith [hu.2, hS.time.2]
    have h0 : 0 ≤ t+u := by linarith [hu.1, hls0, hS.time.1]
    rw [min_eq_right h1, max_eq_right h0]
  have hVeq : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      vfun δ N late sh φ t z z' ball u = visitG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) z u z' := by
    intro u hu
    unfold vfun visitG relRefPos relRefVel
    rw [hcl u hu]
  have hAeq : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      afun δ N late sh φ t z z' ball w u = annG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) w z u z' := by
    intro u hu
    unfold afun annG relRefPos relRefVel
    rw [hcl u hu]
  -- measurability and integrability of the two integrands on the lag interval
  have hmV : Measurable (fun u : ℝ => visitG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) z u z') :=
    Measurable.comp (g := fun p : ℝ × Phase => visitG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) z p.1 p.2)
      (f := fun u : ℝ => (u, z'))
      (visitG_measurable hφ hwin0 hwinb hab ht ball sh.r (shellEll δ N late sh.r) z)
      (Measurable.prodMk measurable_id measurable_const)
  have hmA : Measurable (fun u : ℝ => annG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) w z u z') :=
    Measurable.comp (g := fun p : ℝ × Phase => annG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) w z p.1 p.2)
      (f := fun u : ℝ => (u, z'))
      (annG_measurable hφ hwin0 hwinb hab ht ball sh.r (shellEll δ N late sh.r) w z)
      (Measurable.prodMk measurable_id measurable_const)
  haveI : IsFiniteMeasure (volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hVb : ∀ u, ‖visitG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) z u z'‖ ≤
      shellEll δ N late sh.r + 1 := fun u => by
    unfold visitG
    exact ite_ell_bound _ _ _ _ hell hr.le (norm_nonneg _)
  have hAb : ∀ u, ‖annG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) w z u z'‖ ≤
      shellEll δ N late sh.r + 1 := fun u => by
    unfold annG
    exact ite_ell_bound _ _ _ _ hell hr.le (norm_nonneg _)
  have hVvis : IntegrableOn (fun u : ℝ => visitG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) z u z')
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    Integrable.of_bound hmV.aestronglyMeasurable (shellEll δ N late sh.r + 1)
      (ae_restrict_of_forall_mem hI (fun u _ => hVb u))
  have hAvis : IntegrableOn (fun u : ℝ => annG φ 0 (T+pad/2) t ball sh.r (shellEll δ N late sh.r) w z u z')
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    Integrable.of_bound hmA.aestronglyMeasurable (shellEll δ N late sh.r + 1)
      (ae_restrict_of_forall_mem hI (fun u _ => hAb u))
  have hVint : IntegrableOn (vfun δ N late sh φ t z z' ball) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    hVvis.congr_fun (fun u hu => (hVeq u hu).symm) hI
  have hAint : IntegrableOn (afun δ N late sh φ t z z' ball w) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    hAvis.congr_fun (fun u hu => (hAeq u hu).symm) hI
  have hAun : IntegrableOn (fun u => if sh.crossesCore = true then afun δ N late sh φ t z z' ball w u else 0)
      (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    split_ifs with hc
    · exact hAint
    · exact integrableOn_zero
  -- pointwise decomposition of the integrand c
  have hceq : ∀ u, c u = ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3) +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*vfun δ N late sh φ t z z' ball u +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w*(if sh.crossesCore = true then afun δ N late sh φ t z z' ball w u else 0) := by
    intro u
    simp only [c, vfun, afun]
    by_cases hc : sh.crossesCore = true
    · simp only [hc, true_and, if_true]
      ring
    · simp only [hc, Bool.false_eq_true, false_and, if_false]
      ring
  have hcint : IntegrableOn (fun u => ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3) +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*vfun δ N late sh φ t z z' ball u +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w*(if sh.crossesCore = true then afun δ N late sh φ t z z' ball w u else 0))
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    ((integrableOn_const measure_Icc_lt_top.ne).add (hVint.const_mul _)).add (hAun.const_mul _)
  refine ⟨hcint.congr_fun (fun u _ => (hceq u).symm) hI, ?_⟩
  have hwm : min w 1 = w := min_eq_left hw.2
  have hr3 : 0 ≤ sh.r^3 := pow_nonneg hr.le 3
  have hK0 : 0 ≤ ((max sh.r (coreRadius δ N))^2)⁻¹ := by positivity
  have hch0 : 0 ≤ charge N := by unfold charge; positivity
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hS.two_le
    linarith
  have hrr : sh.r * sh.r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hIlen : ∫ _u in Icc (lagStart δ N late) (lagEnd δ N late),
      ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3) =
      ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3)*(lagEnd δ N late - lagStart δ N late) := by
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlsL]
    ring
  have hsplit : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), c u =
      ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3)*(lagEnd δ N late - lagStart δ N late) +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        vfun δ N late sh φ t z z' ball u) +
      ((max sh.r (coreRadius δ N))^2)⁻¹*w*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (if sh.crossesCore = true then afun δ N late sh φ t z z' ball w u else 0)) := by
    rw [setIntegral_congr_fun hI (fun u _ => hceq u)]
    have hA1 : IntegrableOn (fun u : ℝ => ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3)) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hA2 : IntegrableOn (fun u : ℝ => ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*vfun δ N late sh φ t z z' ball u)
        (Icc (lagStart δ N late) (lagEnd δ N late)) := hVint.const_mul _
    have hA3 : IntegrableOn (fun u : ℝ => ((max sh.r (coreRadius δ N))^2)⁻¹*w*(if sh.crossesCore = true then afun δ N late sh φ t z z' ball w u else 0))
        (Icc (lagStart δ N late) (lagEnd δ N late)) := hAun.const_mul _
    have hAB : IntegrableOn (fun u : ℝ => ((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3) + ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*vfun δ N late sh φ t z z' ball u)
        (Icc (lagStart δ N late) (lagEnd δ N late)) := hA1.add hA2
    rw [integral_add hAB hA3]
    rw [integral_add hA1 hA2, hIlen]
    rw [integral_const_mul, integral_const_mul]
  have hAnn : shellAnnulus δ N late sh ball φ t z z' w =
      if sh.crossesCore = true then sh.r⁻¹ *
        ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), afun δ N late sh φ t z z' ball w u
      else 0 := by
    unfold shellAnnulus afun
    rfl
  have hVis : shellVisit δ N late sh.r ball φ t z z' = shellMass δ N late sh.r / N +
      sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u := rfl
  have hm : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r^2 := by
    unfold shellMass
    field_simp
  have hlen0 : 0 ≤ lagStart δ N late := hls0
  unfold shellTaylorCost shellU
  rw [hwm, hAnn, hVis, hsplit, hm]
  by_cases hc : sh.crossesCore = true
  · simp only [hc, ite_true]
    have hdiff : charge N * sh.r / (max sh.r (coreRadius δ N))^2 * w *
        (w * (lagEnd δ N late * sh.r^2 + sh.r⁻¹ *
          ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u) +
          sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), afun δ N late sh φ t z z' ball w u)
        - charge N * (((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3)*(lagEnd δ N late - lagStart δ N late) +
          ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u) +
          ((max sh.r (coreRadius δ N))^2)⁻¹*w*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late), afun δ N late sh φ t z z' ball w u))
        = charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2*sh.r^3*lagStart δ N late) := by
      linear_combination (charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2 *
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u) +
        w * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), afun δ N late sh φ t z z' ball w u)) * hrr
    have hnn : 0 ≤ charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2*sh.r^3*lagStart δ N late) :=
      mul_nonneg (mul_nonneg hch0 hK0) (mul_nonneg (mul_nonneg (sq_nonneg w) hr3) hlen0)
    refine sub_nonneg.1 ?_
    rw [hdiff]
    exact hnn
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, integral_zero, mul_zero, add_zero]
    have hdiff : charge N * sh.r / (max sh.r (coreRadius δ N))^2 * w *
        (w * (lagEnd δ N late * sh.r^2 + sh.r⁻¹ *
          ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u))
        - charge N * (((max sh.r (coreRadius δ N))^2)⁻¹*(w^2*sh.r^3)*(lagEnd δ N late - lagStart δ N late) +
          ((max sh.r (coreRadius δ N))^2)⁻¹*w^2*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u))
        = charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2*sh.r^3*lagStart δ N late) := by
      linear_combination (charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2 *
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), vfun δ N late sh φ t z z' ball u))) * hrr
    have hnn : 0 ≤ charge N * ((max sh.r (coreRadius δ N))^2)⁻¹ * (w^2*sh.r^3*lagStart δ N late) :=
      mul_nonneg (mul_nonneg hch0 hK0) (mul_nonneg (mul_nonneg (sq_nonneg w) hr3) hlen0)
    refine sub_nonneg.1 ?_
    rw [hdiff]
    exact hnn

end RepulsiveChaos
