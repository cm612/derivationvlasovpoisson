module

public import ChaosF.Final.Proofs.ThcM
public import ChaosF.Final.Proofs.ThcA
public import ChaosF.Section2.Proofs.LikRateBias
public import ChaosF.Gen.KernelTime

/-! # Thermal part, item (2): continuity of the thermal score sum along the flow.

`thc_cont`: for thermal data, a good initial configuration `Z0` and `N >= 1`, the map
`u |-> scoreSumS (thc_A gamma f) f K u (particleFlow zeta beta u Z0)` is continuous on `[0,T]`
(`K = coreForce zeta (coreRadius beta N)`).

Ingredients: `gen_centred_jointCont` (joint continuity of the centred kernel, from `VelData` of `thc_A`, `thc_vel`), the
continuity of the flow (`thc_flow_cont`), and the continuity of the cutoff force `coreForce` (proved here: it is continuous
away from `0` as a composition, and at `0` by the bound `|K(x)| <= eps^-2 (|x|/eps)^(1-sigma*)` on `|x| < 3 eps/4`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos ChaosF.Proofs

/-- The core profile is continuous on `(0, infty)`. -/
lemma thc_profile_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) : ContinuousAt (coreProfile ζ) r := by
  have hζc : ContinuousAt ζ r := hζ.smooth.continuousOn.continuousAt (Ici_mem_nhds hr)
  unfold coreProfile
  refine ContinuousAt.add (hζc.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))) ?_
  exact (continuousAt_const.sub hζc).mul (continuousAt_id.rpow_const (Or.inl hr.ne'))

/-- The core force is continuous away from the origin. -/
lemma thc_coreForce_cont_ne {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    ContinuousAt (coreForce ζ ε) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hr : 0 < ‖x‖ / ε := div_pos hn hε
  have hF : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x := by
    have h1 : ContinuousAt (fun y : Pos => ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) x :=
      continuousAt_const.mul
        (ContinuousAt.comp (g := coreProfile ζ) (f := fun y : Pos => ‖y‖ / ε) (thc_profile_cont hζ hr)
          ((continuous_norm.div_const ε).continuousAt))
    have h2 : ContinuousAt (fun y : Pos => ‖y‖⁻¹ • y) x :=
      (continuous_norm.continuousAt.inv₀ hn.ne').smul continuousAt_id
    exact h1.smul h2
  refine hF.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  have hy' : y ≠ 0 := hy
  simp only [coreForce, if_neg hy']

/-- Near the origin, `|coreForce x| = eps^-2 (|x|/eps)^(1-sigma*)` (the profile is `r^(1-sigma*)` there). -/
lemma thc_coreForce_norm_small {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : ‖x‖ < 3 / 4 * ε) : ‖coreForce ζ ε x‖ = ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [coreForce, Real.zero_rpow (show (1 - sigmaStar) ≠ 0 by norm_num [sigmaStar, eta])]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr : ‖x‖ / ε ≤ 3 / 4 := by
    rw [div_le_iff₀ hε]; linarith
  have hζ1 : ζ (‖x‖ / ε) = 1 := hζ.one_of_le _ (div_nonneg hn.le hε.le) hr
  have hprof : coreProfile ζ (‖x‖ / ε) = (‖x‖ / ε) ^ (1 - sigmaStar) := by
    unfold coreProfile; rw [hζ1]; ring
  have hc : 0 ≤ ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar) :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (div_nonneg hn.le hε.le) _)
  unfold coreForce
  rw [if_neg hx0, norm_smul, norm_smul, hprof, Real.norm_of_nonneg hc, norm_inv, norm_norm]
  rw [inv_mul_cancel₀ hn.ne']
  ring

/-- The core force is continuous at the origin. -/
lemma thc_coreForce_cont_zero {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt (coreForce ζ ε) 0 := by
  have h0 : coreForce ζ ε 0 = 0 := by simp [coreForce]
  unfold ContinuousAt
  rw [h0]
  refine squeeze_zero_norm' (a := fun y : Pos => ε ^ (-2 : ℝ) * (‖y‖ / ε) ^ (1 - sigmaStar)) ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : Pos) (show 0 < 3 / 4 * ε by positivity)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [thc_coreForce_norm_small hζ hε hy]
  · have hc : ContinuousAt (fun y : Pos => ε ^ (-2 : ℝ) * (‖y‖ / ε) ^ (1 - sigmaStar)) 0 :=
      continuousAt_const.mul ((continuous_norm.div_const ε).continuousAt.rpow_const
        (Or.inr (by norm_num [sigmaStar, eta])))
    have h := hc.tendsto
    simpa [Real.zero_rpow (show (1 - sigmaStar) ≠ 0 by norm_num [sigmaStar, eta])] using h

/-- The core force `K_eps` is continuous. -/
theorem thc_coreForce_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (coreForce ζ ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; exact thc_coreForce_cont_zero hζ hε
  · exact thc_coreForce_cont_ne hζ hε hx

/-- Item (2): the thermal score sum along the flow of a good datum is continuous on `[0,T]`. -/
theorem thc_cont {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} {N : ℕ} (hN : 1 ≤ N) (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β) :
    ContinuousOn (fun u => scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u
      (particleFlow ζ β u Z₀)) (Icc 0 T) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  set K := coreForce ζ (coreRadius β N) with hK
  have hKc : Continuous K := thc_coreForce_cont hζ hε
  have hKodd : ∀ x, K (-x) = -K x := fun x => coreForce_neg ζ _ x
  have hKb : ∀ x, ‖K x‖ ≤ 8 / (coreRadius β N) ^ 2 := fun x => lk_rb_core_bound hζ hε x
  have hDf := hf.toDensData
  have hV := thc_vel hf
  have hterm : ∀ i j : Fin N, ContinuousOn (fun u => centredS (thc_A γ f) f K u
      (particleFlow ζ β u Z₀ i) (particleFlow ζ β u Z₀ j)) (Icc 0 T) := by
    intro i j
    have hc := gen_centred_jointCont hDf hV hKc hKodd hKb
    have hmap : Continuous (fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) :=
      continuous_id.prodMk ((thc_flow_cont ζ β Z₀ hZ i).prodMk (thc_flow_cont ζ β Z₀ hZ j))
    refine ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredS (thc_A γ f) f K q.1 q.2.1 q.2.2)
      (f := fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) hc hmap.continuousOn ?_
    intro u hu
    exact ⟨⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩, mem_univ _, mem_univ _⟩
  unfold scoreSumS pairSum
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact hterm i j

end ChaosF
