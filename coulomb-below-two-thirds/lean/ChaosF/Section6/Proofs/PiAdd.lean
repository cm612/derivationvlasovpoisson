module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.PredDefs
public import RepulsiveChaos.Infra.Flow.Reference
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped Topology
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem pi_core_continuous {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (coreForce ζ ε) := by
  have hc : Continuous (fun x : Pos => ζ (‖x‖ / ε)) :=
    hζ.smooth.continuousOn.comp_continuous (continuous_norm.div_const ε)
      (fun x => div_nonneg (norm_nonneg x) hε.le)
  have hsigma : 0 < 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, show coreForce ζ ε 0 = 0 by simp [coreForce]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hloc : ∀ᶠ x : Pos in 𝓝 0, ‖x‖ / ε < 3 / 4 := by
      exact ((continuous_norm.div_const ε).continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:Pos)‖ / ε < 3/4)))
    have heq : (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) =ᶠ[𝓝 0]
        (fun x => ‖coreForce ζ ε x‖) := by
      filter_upwards [hloc] with x hx
      by_cases h0 : x = 0
      · subst x; simp [coreForce, Real.zero_rpow hsigma.ne']
      · have hn := norm_pos_iff.mpr h0
        rw [coreForce, if_neg h0, coreProfile, hζ.one_of_le _ (div_nonneg hn.le hε.le) hx.le]
        simp only [one_mul, sub_self, zero_mul, add_zero, norm_smul, norm_inv, norm_norm]
        rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne', mul_one]
    have ht : ContinuousAt (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) 0 :=
      continuousAt_const.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr hsigma.le))
    have ht' : Tendsto (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) (𝓝 0) (𝓝 0) := by
      unfold ContinuousAt at ht
      simpa [Real.zero_rpow hsigma.ne'] using ht
    exact ht'.congr' heq
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnx : ‖x‖ / ε ≠ 0 := div_ne_zero hn hε.ne'
    have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x := by
      unfold coreProfile
      exact (hc.continuousAt.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr hsigma.le))).add
        ((continuousAt_const.sub hc.continuousAt).mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inl hnx)))
    have hh : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
      (continuousAt_const.mul hprof).smul ((continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id)
    apply hh.congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [coreForce, hy]

theorem pi_markerW_bounds (Em : ℝ → ℝ) (hEm : ∀ t, Em t ∈ Icc (0 : ℝ) 1)
    (ω : ℝ → ℝ) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1) (ψ : Pos → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) (x : ℝ → Pos) (R a b : ℝ) :
    PartF.Level1.markerW Em x R ω ψ a b ∈ Icc (0 : ℝ) 1 := by
  have hi : Integrable ψ := by
    by_contra ho
    rw [integral_undef ho] at hψ1
    norm_num at hψ1
  let q (ξ : Pos) := ⨆ t : Icc a b, Em t * ω (R⁻¹ * ‖x t + R • ξ‖)
  have hq (ξ : Pos) : q ξ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Real.iSup_nonneg fun t => mul_nonneg (hEm t).1 (hω _).1, Real.iSup_le (fun t => ?_) zero_le_one⟩
    exact mul_le_one₀ (hEm t).2 (hω _).1 (hω _).2
  change (∫ ξ, ψ ξ * q ξ) ∈ Icc (0 : ℝ) 1
  refine ⟨integral_nonneg (fun ξ => mul_nonneg (hψ ξ) (hq ξ).1), ?_⟩
  rw [← hψ1]
  exact integral_mono_of_nonneg (ae_of_all _ fun ξ => mul_nonneg (hψ ξ) (hq ξ).1) hi
    (ae_of_all _ fun ξ => mul_le_of_le_one_right (hψ ξ) (hq ξ).2)

theorem pi_mark_unit {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (hP : F.P.Ok) (Em : ℝ → ℝ) (hEm : ∀ t, Em t ∈ Icc (0 : ℝ) 1) (i j : Fin N) :
    F.mark s Z Em i j ∈ Icc (0 : ℝ) 1 := by
  have hw (i k : Fin N) : F.mw s Z Em i k ∈ Icc (0 : ℝ) 1 :=
    pi_markerW_bounds Em hEm F.P.ωm hP.ωm.2.1 F.P.ψm hP.ψm.nonneg hP.ψm.one _ _ _ _
  have hmul (k : Fin N) : (1 - F.mw s Z Em i k) * (1 - F.mw s Z Em j k) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (sub_nonneg.mpr (hw i k).2) (sub_nonneg.mpr (hw j k).2), ?_⟩
    exact mul_le_one₀ (by linarith [(hw i k).1]) (sub_nonneg.mpr (hw j k).2) (by linarith [(hw j k).1])
  unfold Pred.mark
  exact ⟨Finset.prod_nonneg fun k _ => (hmul k).1, Finset.prod_le_one₀ (fun k _ => (hmul k).1) (fun k _ => (hmul k).2)⟩

theorem pi_mark_zero {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.mark s Z (fun _ => 0) i j = 1 := by
  simp [Pred.mark, Pred.mw, PartF.Level1.markerW]

theorem pi_path_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (pad Cf cf : ℝ)
    (hE : F.E.Good pad Cf cf) (hs : s ∈ Icc 0 F.E.T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ F.E.T)
    (i : Fin N) : ContinuousOn (F.path s Z i) (Icc a b) := by
  intro t ht
  have hwin (u : ℝ) (hu : u ∈ Icc 0 F.E.T) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hu.1,hE.data.pad_pos],by linarith [hu.2,hE.data.pad_pos]⟩
  exact (hE.flow.deriv s (hwin _ hs) t (hwin _ ⟨ha.trans ht.1,ht.2.trans hb⟩) _).continuousAt.continuousWithinAt

set_option maxHeartbeats 400000 in
theorem pi_work_integrand_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (hsetup : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ContinuousOn (fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)) (Icc s F.θ) := by
  have hd := hsetup.env.data
  have hs : s ∈ Icc 0 F.E.T := ⟨hsetup.ok.start.trans hsetup.mem.1,hsetup.mem.2.trans hsetup.ok.stop⟩
  have hwin (u : ℝ) (hu : u ∈ Icc 0 F.E.T) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hu.1,hd.pad_pos],by linarith [hu.2,hd.pad_pos]⟩
  have hpath (i : Fin N) := pi_path_cont s Z pad Cf cf hsetup.env hs hs.1 hsetup.ok.stop i
  have hfield := dns_reference_clamped_field hd (RepulsiveChaos.tpClamp F.E.T)
    (RepulsiveChaos.tpClamp_continuous _) (fun t => hwin _ (RepulsiveChaos.tpClamp_mem hd.T_pos.le t))
  have hEc (i : Fin N) : ContinuousOn (fun t => E F.E.f t (F.path s Z i t).1) (Icc s F.θ) := by
    apply (hfield.comp_continuousOn (continuousOn_id.prodMk (hpath i).fst)).congr
    intro t ht
    change E F.E.f t (F.path s Z i t).1 = E F.E.f (RepulsiveChaos.tpClamp F.E.T t) (F.path s Z i t).1
    rw [RepulsiveChaos.tpClamp_of_mem ⟨hs.1.trans ht.1,ht.2.trans hsetup.ok.stop⟩]
  have hacc (i j : Fin N) : ContinuousOn (F.acc s Z i j) (Icc s F.θ) := by
    unfold Pred.acc
    exact ((show ContinuousOn (fun _ : ℝ => charge N) (Icc s F.θ) from continuousOn_const).smul (continuousOn_finsetSum _ fun k _ =>
      hsetup.ok.trunc.smooth.continuous.comp_continuousOn (((hpath i).sub (hpath k)).fst))).sub (hEc i)
  have hcorr (i j : Fin N) : ContinuousOn (F.corr s Z i j) (Icc s F.θ) := by
    have hA := hacc i j
    have hB : ContinuousOn (fun u => u • F.acc s Z i j u) (Icc s F.θ) := continuousOn_id.smul hA
    have hiA := hA.integrableOn_Icc (μ := volume)
    have hiB := hB.integrableOn_Icc (μ := volume)
    -- use explicitly typed primitives
    have ha' : ContinuousOn (fun t => ∫ u in s..t, F.acc s Z i j u) (Icc s F.θ) := by
      rw [← uIcc_of_le hsetup.mem.2] at hiA ⊢
      exact intervalIntegral.continuousOn_primitive_interval hiA
    have hb' : ContinuousOn (fun t => ∫ u in s..t, u • F.acc s Z i j u) (Icc s F.θ) := by
      rw [← uIcc_of_le hsetup.mem.2] at hiB ⊢
      exact intervalIntegral.continuousOn_primitive_interval hiB
    apply ((continuousOn_id.smul ha').sub hb').prodMk ha' |>.congr
    intro t ht
    unfold Pred.corr
    congr 1
    simp_rw [sub_smul]
    have htA : IntervalIntegrable (fun u => t • F.acc s Z i j u) volume s t :=
      (((show ContinuousOn (fun _ : ℝ => t) (Icc s F.θ) from continuousOn_const).smul hA).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have htB : IntervalIntegrable (fun u => u • F.acc s Z i j u) volume s t :=
      (hB.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    rw [intervalIntegral.integral_sub htA htB, intervalIntegral.integral_smul]
    rfl
  have hpred (i j : Fin N) : ContinuousOn (F.pred s Z i j) (Icc s F.θ) :=
    (hpath i).add ((show ContinuousOn (fun _ : ℝ => (F.den s Z i j)⁻¹) (Icc s F.θ) from continuousOn_const).smul (hcorr i j))
  have hdz : ContinuousOn (F.dz s Z i j) (Icc s F.θ) := (hpred i j).sub (hpred j i)
  have hscore (i : Fin N) : ContinuousOn (fun t => F.E.s t (F.path s Z i t)) (Icc s F.θ) :=
    (hsetup.env.vel.cont).comp (continuousOn_id.prodMk (hpath i))
      (fun t ht => ⟨hwin _ ⟨hs.1.trans ht.1,ht.2.trans hsetup.ok.stop⟩,mem_univ _⟩)
  have hcoef : ContinuousOn (F.coef s Z i j) (Icc s F.θ) := by
    rw [show F.coef s Z i j = fun t => F.P.ω (‖(F.rel s Z i j F.α).2‖ / scBf N) •
      (F.E.s t (F.path s Z i t) - F.E.s t (F.path s Z j t)) from funext fun t => ChaosF.S6.Pred.coef_eq_vel F s Z i j t]
    exact (show ContinuousOn (fun _ : ℝ => F.P.ω (‖(F.rel s Z i j F.α).2‖ / scBf N)) (Icc s F.θ) from continuousOn_const).smul ((hscore i).sub (hscore j))
  have hε : 0 < F.E.ε N := by
    unfold Env.ε coreRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) hsetup.two)) _
  have hK : Continuous (fineK F.E F.Kt N) := (pi_core_continuous hsetup.env.cut hε).sub hsetup.ok.smoothed.smooth.continuous
  exact (hK.comp_continuousOn hdz.fst).inner hcoef

theorem pi_add_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Z : Config N) (Em : ℝ → ℝ) (S : Finset (Fin N)),
      (∀ t₁ t₂ t₃, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ F.θ → F.Pi s Z Em (Icc t₁ t₃) S = F.Pi s Z Em (Icc t₁ t₂) S + F.Pi s Z Em (Icc t₂ t₃) S) ∧
      (∀ t, F.Pi s Z Em (Icc t t) S = 0) ∧ (∀ i j, F.mark s Z (fun _ => 0) i j = 1) ∧ ((∀ t, Em t ∈ Icc (0 : ℝ) 1) → ∀ i j, F.mark s Z Em i j ∈ Icc (0 : ℝ) 1) := by
  refine ⟨2,fun F N s hN hsetup Z Em S => ⟨?_,?_,pi_mark_zero s Z,?_⟩⟩
  · intro t₁ t₂ t₃ h1 h12 h23 h3
    have hadd (i j : Fin N) : F.work s Z (Icc t₁ t₃) i j =
        F.work s Z (Icc t₁ t₂) i j + F.work s Z (Icc t₂ t₃) i j := by
      let g := fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)
      have hc := pi_work_integrand_cont s Z P Bs T pad Cf cf hsetup i j
      have h12i : IntervalIntegrable g volume t₁ t₂ := (hc.mono (by rw [uIcc_of_le h12]; exact Icc_subset_Icc h1 (h23.trans h3))).intervalIntegrable
      have h23i : IntervalIntegrable g volume t₂ t₃ := (hc.mono (by rw [uIcc_of_le h23]; exact Icc_subset_Icc (h1.trans h12) h3)).intervalIntegrable
      change charge N * (∫ t in Icc t₁ t₃, g t) = charge N * (∫ t in Icc t₁ t₂, g t) + charge N * (∫ t in Icc t₂ t₃, g t)
      simp only [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le h12, ←intervalIntegral.integral_of_le h23,
        ←intervalIntegral.integral_of_le (h12.trans h23), ←mul_add, intervalIntegral.integral_add_adjacent_intervals h12i h23i]
    unfold Pred.Pi
    simp_rw [hadd, mul_add, Finset.sum_add_distrib]
  · intro t
    simp [Pred.Pi, Pred.work, Pred.workAt, integral_Icc_eq_integral_Ioc]
  · intro hEm i j
    exact pi_mark_unit s Z (hsetup.prof ▸ hP) Em hEm i j

end ChaosF.Proofs
