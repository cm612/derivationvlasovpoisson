module

public import RieszChaos.ProofsB.Cut.MixJetImpulseDomination
public import RieszChaos.ProofsB.Cut.MixJetAnnulusEnlarged
public import RieszChaos.ProofsB.Cut.MixJetImpulseDerivative
public import RieszChaos.ProofsB.Mid.MidCenteredMajorantRows

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal Interval

set_option maxHeartbeats 680000 in
theorem cut_mix_impulse_measurable (D : CutTrial) {N : ℕ} {s L c B ν : ℝ}
    (hs : s ∈ Icc 0 D.T) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry (fun (i k : Phase) =>
      ∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k)) := by
  let V (q : (Phase × Phase) × ℝ) :=
    w q.2 • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 L q.2) s q.1.1 q.1.2
  have hV : Measurable V := by
    have hS := cut_mix_centered_time_measurable (f := D.F N) D.hα.one_lt D.frame D.hχ hs hL hL1 hc hcB hν
    have hswap : Measurable (fun q : (Phase × Phase) × ℝ => (q.2,q.1)) := measurable_swap
    have hS' := hS.comp hswap
    change Measurable (fun q : (Phase × Phase) × ℝ =>
      centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 L q.2) s q.1.1 q.1.2) at hS'
    exact (hw.comp measurable_snd).smul hS'
  have H' : Measurable (fun p : Phase × Phase => ∫ u,V (p,u) ∂(volume.restrict (Ioc 0 L))) :=
    hV.stronglyMeasurable.integral_prod_right'.measurable
  have he (p : Phase × Phase) :
      (∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s p.1 p.2) =
      ∫ u,V (p,u) ∂volume.restrict (Ioc 0 L) := by
    rw [intervalIntegral.integral_of_le hL]
    exact setIntegral_congr_fun measurableSet_Ioc (fun u hu => by unfold V; rw [clamp01_eq_of_mem_Ioc hu])
  simp_rw [Function.uncurry_def,he]
  exact H'

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 700000 in
theorem cut_mix_impulse_norm_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ C ≥ 0, ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧
    ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ L : ℝ, 0 < L → L ≤ H →
    ∀ c B ν d : ℝ,0<c→c≤B→4*B≤1→0<ν→0≤d→d<1/2→d≤2-D.α→
    ∀ w : ℝ→ℝ, Measurable w → (∀ u ∈ Icc 0 L, |w u| ≤ 1) →
    let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k
    let μ := vlasovMeasure (D.F N) s
    RowL1Bound μ U (C*L*(shellJ B c:ℝ)*B^(1+d)) ∧
      ∀ p : Phase, Integrable (fun z=>‖U p z‖^2) μ ∧ Integrable (fun z=>‖U z p‖^2) μ ∧
      (∫ z,‖U p z‖^2 ∂μ)≤C*L*(shellJ B c:ℝ)^2*B^(2*d) ∧
      (∫ z,‖U z p‖^2 ∂μ)≤C*L*(shellJ B c:ℝ)^2*B^(2*d) := by
  obtain ⟨K,C₀,hK,hC₀,HU⟩ := cut_mix_shifted_impulse_domination D hm hα2
  obtain ⟨C₁,hC₁,H₁⟩ := cut_mix_enlarged_impulse_L1 D hm
  obtain ⟨C₂,hC₂,H,hH,hH1,H₂⟩ := cut_mix_enlarged_impulse_L2 D hm hα2
  let C := max (C₁+C₀) (2*(C₂+C₀^2))
  have hC : 0 ≤ C := (add_nonneg hC₁ hC₀).trans (le_max_left _ _)
  refine ⟨C,hC,H,hH,hH1,?_⟩
  intro N hN s hs L hL hLH c B ν d hc hcB hB4 hν hd hd' hda w hw hwb U μ
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hL1 := hLH.trans hH1
  have hB := hc.trans_le hcB
  have hB1 : B ≤ 1 := by linarith
  let J : ℝ := shellJ B c
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let b := C₀*L*J*B^(1+d)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let A := midEnlargedImpulse D.α D.flow.Φ s L B c
  have hUm : Measurable (Function.uncurry U) := cut_mix_impulse_measurable D (N := N) hs hL.le hL1 hc hcB hν hw
  have hU (p q : Phase) : ‖U p q‖ ≤ A p q+b := by
    have h := HU N hN s hs L hL hL1 p.1 q.1 p.2 q.2 0 c B ν d hc hcB hν hB4 hd hd' (by linarith)
      (by simp; positivity) w hwb
    simpa only [U,A,b,J,add_zero,Prod.mk.eta] using h
  have hsym (p q : Phase) : A p q = A q p :=
    (mid_enlarged_impulse_symm_nonneg D.α D.flow.Φ s L B c hL.le hB p q).1
  have h1 (p : Phase) (f : Phase → Pos) (hfm : Measurable f) (hf : ∀ z,‖f z‖ ≤ A p z+b) :
      Integrable (fun z => ‖f z‖) μ ∧ (∫ z, ‖f z‖ ∂μ) ≤ C*L*J*B^(1+d) := by
    obtain ⟨hI,hR⟩ := H₁ N hN s hs L hL hL1 B c hc hcB hB4 p
    have hI' : Integrable (fun z => A p z+b) μ := hI.add (integrable_const b)
    have hIf := hI'.mono' hfm.norm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hf z)
    refine ⟨hIf,(integral_mono hIf hI' hf).trans ?_⟩
    rw [integral_add hI (integrable_const b)]
    simp only [integral_const,probReal_univ,one_smul]
    have H' := Real.rpow_le_rpow_of_exponent_ge hB hB1 (show 1+d ≤ 3-D.α by linarith)
    calc
      _ ≤ C₁*L*J*B^(1+d)+b := add_le_add (hR.trans (mul_le_mul_of_nonneg_left H' (by positivity))) le_rfl
      _ = (C₁+C₀)*L*J*B^(1+d) := by dsimp [b]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have h2 (p : Phase) (f : Phase → Pos) (hfm : Measurable f) (hf : ∀ z,‖f z‖ ≤ A p z+b) :
      Integrable (fun z => ‖f z‖^2) μ ∧ (∫ z, ‖f z‖^2 ∂μ) ≤ C*L*J^2*B^(2*d) := by
    obtain ⟨hI,hR⟩ := H₂ N hN s hs L hL hLH B c hc hcB hB4 p
    have hI' : Integrable (fun z => 2*(A p z^2+b^2)) μ := (hI.add (integrable_const _)).const_mul _
    have hpoint (z : Phase) : ‖f z‖^2 ≤ 2*(A p z^2+b^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hf z) 2).trans (by nlinarith [sq_nonneg (A p z-b)])
    have hIf := hI'.mono' (hfm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hpoint z)
    refine ⟨hIf,(integral_mono hIf hI' hpoint).trans ?_⟩
    rw [integral_const_mul,integral_add hI (integrable_const (b^2))]
    simp only [integral_const,probReal_univ,one_smul]
    have hp := Real.rpow_le_rpow_of_exponent_ge hB hB1 (show 2*d ≤ 4-2*D.α by linarith)
    have hb' : b^2 ≤ C₀^2*L*J^2*B^(2*d) := by
      have hpow : (B^(1+d))^2 ≤ B^(2*d) := by
        rw [← Real.rpow_natCast (B^(1+d)) 2,← Real.rpow_mul hB.le]
        apply Real.rpow_le_rpow_of_exponent_ge hB hB1
        norm_num
        linarith
      dsimp [b]
      simp only [mul_pow]
      gcongr
      exact pow_le_of_le_one hL.le hL1 (by norm_num)
    calc
      _ ≤ 2*(C₂*L*J^2*B^(2*d)+C₀^2*L*J^2*B^(2*d)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hR.trans (mul_le_mul_of_nonneg_left hp (by positivity))) hb') (by norm_num)
      _ = (2*(C₂+C₀^2))*L*J^2*B^(2*d) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hf₁ (p : Phase) : Measurable (U p) := by
    have hp : Measurable (fun q : Phase => (p,q)) := measurable_const.prodMk measurable_id
    have h := hUm.comp hp
    exact h
  have hf₂ (p : Phase) : Measurable (fun z => U z p) := by
    have hp : Measurable (fun q : Phase => (q,p)) := measurable_id.prodMk measurable_const
    have h := hUm.comp hp
    exact h
  have hU' (p z : Phase) : ‖U z p‖ ≤ A p z+b := (hU z p).trans_eq (congrArg (·+b) (hsym z p))
  refine ⟨⟨fun p => (h1 p (U p) (hf₁ p) (hU p)).1,
    fun p => (h1 p (fun z => U z p) (hf₂ p) (hU' p)).1,
    fun p => (h1 p (U p) (hf₁ p) (hU p)).2,
    fun p => (h1 p (fun z => U z p) (hf₂ p) (hU' p)).2⟩,fun p => ?_⟩
  obtain ⟨hI,hR⟩ := h2 p (U p) (hf₁ p) (hU p)
  obtain ⟨hI',hR'⟩ := h2 p (fun z => U z p) (hf₂ p) (hU' p)
  exact ⟨hI,hI',hR,hR'⟩

end RieszChaos.ProofsB
