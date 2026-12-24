module

public import RepulsiveChaos.Restart.Shell.Taylor.Centred

/-! GG1: measurability of the shell gradient in the two marks, via joint continuity of the
shell primitive and measurability of a parametric Fréchet derivative. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Joint continuity in the two marks of the time-integrated clamped centred integrand. -/
theorem gg2_Q_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {Mk : ℝ} (hKb : ∀ x, ‖K x‖ ≤ Mk)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ) {t τ a b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad)
    (hb : 0 ≤ b) (hbτ : b ≤ τ) (hτ : 0 < τ) :
    Continuous (fun p : Phase × Phase => ∫ u in Icc a b, gg2Integrand f K φ t τ b p.1 p.2 u) := by
  have hMk : 0 ≤ Mk := (norm_nonneg _).trans (hKb 0)
  have hΦc : Continuous (fun q : (Phase × Phase) × ℝ => gg2Integrand f K φ t τ b q.1.1 q.1.2 q.2) :=
    gg2_clamp_cont hf hKc hKodd hKb hMk hφ.1 ht hcov hb
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  refine continuous_of_dominated (bound := fun _ => 8 * C * Mk) (fun p => ?_) (fun p => ?_)
    (integrable_const _) (ae_of_all _ fun u => ?_)
  · exact (hΦc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u => gg2_integrand_bound hf hKb hcov hb hbτ hτ p.1 p.2 u
  · exact hΦc.comp (continuous_id.prodMk continuous_const)

/-- (GG1) `(z,z') ↦ shellGradient … z z'` is measurable: `shellPrimitive` is jointly continuous in `(z, z')` (`tp_G_continuousOn`, continuity of `sh.kernel`, flow continuity),
so `e ↦ P(z+Ue, z')` is jointly continuous in `(e,z,z')` and `measurable_fderiv_with_param` applies; evaluate at `e = 0`. -/
theorem shellGradient_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (Function.uncurry (shellGradient δ N late sh f φ t)) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Na, hNa⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨Na, fun N f φ t late sh hN hS => ?_⟩
  have hf := hS.data
  obtain ⟨hr0, -, -, hKc, hKodd, -, hKb, -⟩ := hS.valid
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hNav : avgTau δ N ≤ pad / 2 := hNa N hN
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos (by linarith) _
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hradpos : 0 < radiusR δ N := by
    unfold radiusR; exact Real.rpow_pos_of_pos (by linarith) _
  have hlag : 0 ≤ lagStart δ N late ∧ lagStart δ N late ≤ lagEnd δ N late ∧
      0 ≤ lagEnd δ N late ∧ lagEnd δ N late ≤ avgTau δ N ∧ lagEnd δ N late ≤ pad / 2 := by
    unfold lagStart lagEnd
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨ha, hab, hb, hbτ, hbp⟩ := hlag
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hbp]⟩
  have hQ := gg2_Q_cont hf hKc hKodd hKb hS.flow (a := lagStart δ N late) ht hcov hb hbτ hτ
  have hPeq : ∀ p1 p2 : Phase, shellPrimitive δ N late sh f φ t p1 p2 =
      charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        gg2Integrand f sh.kernel φ t (avgTau δ N) (lagEnd δ N late) p1 p2 u := by
    intro p1 p2
    unfold shellPrimitive
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold gg2Integrand
    rw [tpClamp_of_mem (⟨ha.trans hu.1, hu.2⟩ : u ∈ Icc 0 (lagEnd δ N late))]
  have hQ' : Continuous (fun p : Phase × Phase => shellPrimitive δ N late sh f φ t p.1 p.2) :=
    (hQ.const_mul (charge N)).congr (fun p => (hPeq p.1 p.2).symm)
  have hstep : Continuous (stepUnscale N) := by
    unfold stepUnscale
    have h1 : Continuous fun e : Phase => spacingD N • e.1 := continuous_fst.const_smul (spacingD N)
    exact h1.prodMk continuous_snd
  have h1 : Continuous fun q : (Phase × Phase) × Phase => q.1.1 + stepUnscale N q.2 :=
    (continuous_fst.comp continuous_fst).add (hstep.comp continuous_snd)
  have h2 : Continuous fun q : (Phase × Phase) × Phase => q.1.2 :=
    continuous_snd.comp continuous_fst
  have hmap : Continuous fun q : (Phase × Phase) × Phase => (q.1.1 + stepUnscale N q.2, q.1.2) :=
    h1.prodMk h2
  have hFc := hQ'.comp hmap
  have hm := measurable_fderiv_with_param ℝ (f := fun (p : Phase × Phase) (e : Phase) =>
    shellPrimitive δ N late sh f φ t (p.1 + stepUnscale N e) p.2) hFc
  have hz : Measurable fun q : Phase × Phase => ((q, (0 : Phase)) : (Phase × Phase) × Phase) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : Phase × Phase => (0 : Phase))
  have hgoal := hm.comp hz
  show Measurable fun q : Phase × Phase => fderiv ℝ
    (fun e : Phase => shellPrimitive δ N late sh f φ t (q.1 + stepUnscale N e) q.2) 0
  exact hgoal

end RepulsiveChaos
