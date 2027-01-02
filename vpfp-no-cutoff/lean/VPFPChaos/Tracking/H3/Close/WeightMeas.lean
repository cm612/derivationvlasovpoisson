module

public import VPFPChaos.Tracking.H3.Close.GradMeas
public import VPFPChaos.Tracking.F3.ChiMeasRef
public import VPFPChaos.Tracking.Support.SupportBasic

/-!
# Measurability and finiteness of the H3 exponential weight

The H3 weight is bounded by a fixed exponential constant because `u` and
`Gfun = ∇_v u` are uniformly bounded on the slab and the stopped drift is
bounded by `B`.  Its a.e. measurability follows from the canonical measurable
solution and the joint continuity of the backward gradient.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.F3

namespace VPFPChaos.Tracking.H3Close

/-- Pointwise absolute bound on the H3 weight. -/
lemma trkH3_weight_abs_le
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {ν t : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hT : t ≤ T) (hN : 1 ≤ N)
    (ω : Config n × Noise n) :
    |trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω| ≤
      Real.exp (|α| * ((n : ℝ) * (hB.u_bounded.choose + |mfun t|)
        + t * ((n : ℝ) * trkH3_B b N * hB.grad_bounded.choose))) := by
  by_cases hlt : s < trkH3_tau φ m N b M0 T E (Z ω)
  · have h := VPFPChaos.Tracking.H2.trkH2_weight_abs_le (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (ν := ν) (u := u) (Gfun := Gfun)
      (t := t) hB (n := n) k hk α mfun fIn W Z (s := s) hs hT hN ω hlt
    simpa [VPFPChaos.Tracking.H2.trkH2_weight_eq_trkH3,
      VPFPChaos.Tracking.H2.trkH2_tau_eq_trkH3,
      trkH2_B, trkH3_B, trkH2_a, trkH3_a, trkH2_L, trkH3_L] using h
  · have hchi0 : trkH3_chi φ m N b M0 T E (Z ω) s = 0 := by
      unfold trkH3_chi
      simp [hlt]
    have hwt0 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω = 0 := by
      unfold trkH3_weight
      rw [hchi0]
      ring
    rw [hwt0, abs_zero]
    exact (Real.exp_pos _).le

/-- Finiteness of the weighted marginal measure `μw` at any time `s ≤ t ≤ T`. -/
lemma trkH3_m6_μw_univ_ne_top
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} {b M0 : ℝ} {E : ℝ → Pos → Pos}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t) :
    VPFPChaos.Tracking.H3.trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s Set.univ ≠ ⊤ := by
  have : IsProbabilityMeasure (initialMeasure fIn) := trkF3_initialMeasure_isProb hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (sampleLaw n fIn W) := by
    unfold sampleLaw
    infer_instance
  let R : ℝ := Real.exp (|α| * ((n : ℝ) * (hB.u_bounded.choose + |mfun t|)
        + t * ((n : ℝ) * trkH3_B b N * hB.grad_bounded.choose)))
  rw [VPFPChaos.Tracking.H3.trkH3_m6_μw_apply_univ]
  have hle : (∫⁻ ω, ENNReal.ofReal
      (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
      ∂(sampleLaw n fIn W)) ≤ ENNReal.ofReal R := by
    calc (∫⁻ ω, ENNReal.ofReal
          (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
          ∂(sampleLaw n fIn W))
        ≤ ∫⁻ _ω, ENNReal.ofReal R ∂(sampleLaw n fIn W) := by
          refine lintegral_mono fun ω => ?_
          exact ENNReal.ofReal_le_ofReal
            (abs_le.mp (trkH3_weight_abs_le (φ := φ) (m := m) (N := N) (b := b)
              (M0 := M0) (T := T) (E := E) (ν := ν) (u := u) (Gfun := Gfun)
              (t := t) hB k hk α mfun fIn W Z hs ht.2 (by omega : 1 ≤ N) ω)).2
      _ = ENNReal.ofReal R * (sampleLaw n fIn W) Set.univ := lintegral_const _
      _ = ENNReal.ofReal R := by rw [measure_univ, mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- Almost-everywhere measurability of the H3 exponential weight. -/
lemma trkH3_weight_aemeasurable
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t) :
    AEMeasurable (fun ω => trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
      (sampleLaw n fIn W) := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  have : IsProbabilityMeasure (initialMeasure fIn) := trkF3_initialMeasure_isProb hD.mass
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  let I : Interaction := VPFPChaos.Tracking.F1.trkF1_scaledI N n hNpos hnpos ν hνpos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hZf : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω hω
    exact ⟨hω.continuousOn, hω.noCollision, hω.position, hω.velocity⟩
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  -- measurability of the stopping indicator
  have hchi : AEMeasurable (fun ω => trkH3_chi φ m N b M0 T E (Z ω) s) P := by
    let hφF1 : trkF1_Mollifier φ :=
      ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
    rcases hD.time_holder with ⟨CS, hCS, hTime⟩
    have h := VPFPChaos.Tracking.F3.trkF3_chi_aemeasurable_ref
      (φ := φ) (b := b) (M0 := M0) hφF1 hT hm hκ hN hL0 hIn hnlow hD
      CS hCS hTime hZf s hsT
    convert h using 1
    ext ω
    rfl
  -- measurability of the exterior state sum
  have hZslice : AEMeasurable (fun ω : Config n × Noise n => Z ω s) P :=
    trkF3_Z_slice_aemeasurable_ref (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
      hT hN hL0 hIn hnlow hD hZf hsT
  have hu_cont : Continuous (u s) := (hB.contDiff_z s hs).continuous
  have hsum : AEMeasurable (fun ω : Config n × Noise n =>
      ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0) P := by
    have hterm : ∀ j : Fin n, AEMeasurable (fun ω : Config n × Noise n =>
        if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0) P := by
      intro j
      by_cases hj : k ≤ (j : ℕ)
      · simp only [hj, ↓reduceIte]
        have hcomp : Measurable (fun z : Config n => u s (z j) - mfun t) :=
          ((hu_cont.comp (continuous_apply j)).measurable).sub measurable_const
        exact hcomp.comp_aemeasurable hZslice
      · simp only [hj, ↓reduceIte]
        exact aemeasurable_const
    have hs1 := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun (j : Fin n) (ω : Config n × Noise n) =>
        if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0)
      (fun j _ => hterm j)
    have hEq : (fun ω : Config n × Noise n =>
        ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0) =
        ∑ j : Fin n, fun ω : Config n × Noise n =>
          if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0 := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hEq]
    exact hs1
  -- global-measurable gradient extension
  let Sgrad : Set (ℝ × Phase) := Icc (0 : ℝ) t ×ˢ (univ : Set Phase)
  let Gglob : ℝ × Phase → Pos := fun p => if p ∈ Sgrad then Gfun p.1 p.2 else 0
  have hGglob : Measurable Gglob := by
    have hcont := trkH3_Backward_grad_continuousOn hB
    have hpw := ContinuousOn.measurable_piecewise
      (f := fun p : ℝ × Phase => Gfun p.1 p.2) (g := fun _ : ℝ × Phase => (0 : Pos))
      hcont continuous_const.continuousOn (measurableSet_Icc.prod MeasurableSet.univ)
    have hEq : Gglob = Sgrad.piecewise (fun p : ℝ × Phase => Gfun p.1 p.2)
        (fun _ : ℝ × Phase => (0 : Pos)) := rfl
    rw [hEq]
    exact hpw
  -- canonical measurable representative of the solution
  let μinit : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  have hpmA : AEMeasurable (fun ω : Config n × Noise n => pathMap I Tnn ω.1 ω.2)
      (sampleLaw n fIn W) :=
    VPFPChaos.pathMap_aemeasurable_of I Tnn μinit W hD.wiener
  rcases hpmA with ⟨pm, hpm_meas, hpm_ae⟩
  have hZMjoint : Measurable (Function.uncurry (trkH3_ZcanPathM I Tnn pm)) :=
    trkH3_ZcanPathM_measurable (I := I) (Tnn := Tnn) (pm := pm) hpm_meas
  have hcan := trkF3_canonical_eq_ae_ref
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (C₀' := C₀')
    (N := N) (n := n) hT hN hL0 hIn hnlow hD hZf
  have hZeqZM : ∀ᵐ ω ∂P, ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z ω r = trkH3_ZcanPathM I Tnn pm ω r := by
    filter_upwards [hcan, hpm_ae] with ω hω hpm
    intro r hr
    rw [hω r hr]
    have hmem : r ∈ Icc (0 : ℝ) (Tnn : ℝ) := by
      refine ⟨hr.1, ?_⟩
      change r ≤ T
      exact hr.2
    change (fun i : Fin n => VPFPChaos.Tracking.F1.trkF1_pathVal (Tnn := Tnn)
        ⟨r, hmem⟩ (pathMap I Tnn ω.1 ω.2 i)) = trkH3_ZcanPathM I Tnn pm ω r
    funext i
    have hpm_i : (fun ω : Config n × Noise n => pathMap I Tnn ω.1 ω.2) ω = pm ω := hpm
    have hpm_i' : pathMap I Tnn ω.1 ω.2 i = pm ω i := congrFun hpm_i i
    change VPFPChaos.Tracking.F1.trkF1_pathVal (Tnn := Tnn) ⟨r, hmem⟩
      (pathMap I Tnn ω.1 ω.2 i) = trkH3_ZcanPathM I Tnn pm ω r i
    rw [hpm_i']
    simp only [trkH3_ZcanPathM]
    rw [dif_pos hmem]
  -- continuity of Ka and measurability of the coefficient map
  let a := trkH3_a N
  have hapos : 0 < a := VPFPChaos.Tracking.Support.trkSupport_trkH3_a_pos (by omega : 1 ≤ N)
  let hφF1 : trkF1_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  have hKa_cont : Continuous (trkH3_Ka φ a) := by
    have h := VPFPChaos.Tracking.F3.trkF3_Ka_continuous (φ := φ) hφF1
      (a := a) hapos
    have hEq : trkH3_Ka φ a = trkF1_Ka φ a := rfl
    rw [hEq]
    exact h
  let cAt : ℝ → Config n → Fin n → Pos := fun r z i =>
    (N : ℝ)⁻¹ • ∑ j : Fin n, trkH3_Ka φ a ((z i).1 - (z j).1) - E r (z i).1
  have hcAt : Measurable (fun p : ℝ × Config n => fun i : Fin n => cAt p.1 p.2 i) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hsumTerm : Continuous (fun z : Config n =>
        ∑ j : Fin n, trkH3_Ka φ a ((z i).1 - (z j).1)) := by
      refine continuous_finsetSum _ fun j _ => ?_
      have hzi : Continuous (fun z : Config n => (z i).1) :=
        continuous_fst.comp (continuous_apply i)
      have hzj : Continuous (fun z : Config n => (z j).1) :=
        continuous_fst.comp (continuous_apply j)
      exact hKa_cont.comp (hzi.sub hzj)
    have hEmeas : Measurable (fun p : ℝ × Config n => E p.1 (p.2 i).1) := by
      have hzi : Measurable (fun z : Config n => (z i).1) :=
        measurable_fst.comp (measurable_pi_apply i)
      have hpi : Measurable (fun p : ℝ × Config n => (p.2 i).1) := hzi.comp measurable_snd
      have hp : Measurable (fun p : ℝ × Config n => (p.1, (p.2 i).1)) :=
        measurable_fst.prodMk hpi
      exact hD.E_smooth.continuous.measurable.comp hp
    have h1 : Measurable (fun p : ℝ × Config n =>
        (N : ℝ)⁻¹ • ∑ j : Fin n, trkH3_Ka φ a ((p.2 i).1 - (p.2 j).1)) := by
      have hcont := hsumTerm.comp (continuous_snd : Continuous fun p : ℝ × Config n => p.2)
      exact hcont.measurable.const_smul (N : ℝ)⁻¹
    exact h1.sub hEmeas
  -- canonical integrand and its measurability
  let Jcan : (Config n × Noise n) × ℝ → ℝ := fun p =>
    ∑ j : Fin n, inner ℝ
      (cAt p.2 (trkH3_ZcanPathM I Tnn pm p.1 p.2) j)
      (Gglob (p.2, trkH3_ZcanPathM I Tnn pm p.1 p.2 j))
  have hJcan : Measurable Jcan := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hZM : Measurable (fun p : (Config n × Noise n) × ℝ =>
        trkH3_ZcanPathM I Tnn pm p.1 p.2) := hZMjoint
    have hcz : Measurable (fun p : (Config n × Noise n) × ℝ =>
        cAt p.2 (trkH3_ZcanPathM I Tnn pm p.1 p.2) j) := by
      exact (measurable_pi_apply j).comp (hcAt.comp (measurable_snd.prodMk hZM))
    have hGz : Measurable (fun p : (Config n × Noise n) × ℝ =>
        Gglob (p.2, trkH3_ZcanPathM I Tnn pm p.1 p.2 j)) := by
      refine hGglob.comp ?_
      exact measurable_snd.prodMk ((measurable_pi_apply j).comp hZM)
    exact continuous_inner.measurable.comp (hcz.prodMk hGz)
  have hIntCan : AEMeasurable (fun ω : Config n × Noise n =>
      ∫ r in (0 : ℝ)..s, Jcan (ω, r)) P := by
    have hAE : AEStronglyMeasurable Jcan ((sampleLaw n fIn W).prod volume) :=
      hJcan.aestronglyMeasurable
    have hAE' : AEStronglyMeasurable Jcan
        (P.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) s))) :=
      hAE.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hres := AEStronglyMeasurable.integral_prod_right'
      (μ := P) (ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) s)) hAE'
    have heq : (fun ω : Config n × Noise n => ∫ r in (0 : ℝ)..s, Jcan (ω, r)) =
        fun ω => ∫ r, Jcan (ω, r) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) s)) := by
      funext ω
      rw [intervalIntegral.integral_of_le hs.1]
    rw [heq]
    exact hres.aemeasurable
  -- compare with the original integrand
  let Jorig : (Config n × Noise n) × ℝ → ℝ := fun p =>
    ∑ j : Fin n, inner ℝ
      (trkH3_c φ a N E (Z p.1) p.2 j)
      (Gfun p.2 (Z p.1 p.2 j))
  have hIntEq : ∀ᵐ ω ∂P,
      (∫ r in (0 : ℝ)..s, Jorig (ω, r)) = ∫ r in (0 : ℝ)..s, Jcan (ω, r) := by
    filter_upwards [hZeqZM] with ω hω
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hrI : r ∈ Icc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩
    have hZeq := hω r hrI
    have hrt : r ∈ Icc (0 : ℝ) t := by
      rw [Set.uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans hs.2⟩
    have hc : ∀ j : Fin n, trkH3_c φ a N E (Z ω) r j =
        cAt r (Z ω r) j := by
      intro j
      rfl
    have hG : ∀ j : Fin n, Gfun r (Z ω r j) =
        Gglob (r, trkH3_ZcanPathM I Tnn pm ω r j) := by
      intro j
      have hS : (r, Z ω r j) ∈ Sgrad := by
        simp [Sgrad, hrt]
      have hZM : trkH3_ZcanPathM I Tnn pm ω r j = Z ω r j := by rw [hZeq]
      rw [hZM]
      simp [Gglob, hS]
    simp only [Jorig, Jcan, hc, hG]
    rw [hZeq]
  have hIntOrig : AEMeasurable (fun ω : Config n × Noise n =>
      ∫ r in (0 : ℝ)..s, Jorig (ω, r)) P := by
    refine hIntCan.congr ?_
    filter_upwards [hIntEq] with ω hω
    exact hω.symm
  -- assemble the weight
  have hExp : AEMeasurable (fun ω : Config n × Noise n =>
      Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
          (u s (Z ω s j) - mfun t) else 0)
        - α * ∫ r in (0 : ℝ)..s, Jorig (ω, r))) P := by
    refine Real.continuous_exp.measurable.comp_aemeasurable ?_
    refine AEMeasurable.sub ?_ ?_
    · exact hsum.const_mul α
    · exact hIntOrig.const_mul α
  change AEMeasurable (fun ω : Config n × Noise n =>
    trkH3_chi φ m N b M0 T E (Z ω) s *
      Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
          (u s (Z ω s j) - mfun t) else 0)
        - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j)))) P
  exact hchi.mul hExp

end VPFPChaos.Tracking.H3Close
