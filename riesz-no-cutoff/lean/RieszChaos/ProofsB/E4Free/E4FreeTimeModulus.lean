module

public import RieszChaos.ProofsB.E4Free.E4FreeGradTime
public import RieszChaos.ProofsB.E3Grad.SG26

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
/-- Time-linear value bound for the canonical difference kernel
`qKernel N s t Tau = P_{s,Tau} - P_{s,t}`. -/
theorem qKernel_value_time_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s t Tau : ℝ, s ∈ softTimeInterval T0 → t ∈ softTimeInterval T0 →
        Tau ∈ softTimeInterval T0 → s ≤ t → t ≤ Tau →
        ∀ z z' : Phase,
          |qKernel hb hΦ N s t Tau z z'| ≤
            C * (Tau - t) / (softCutoffScale σ N) ^ 2 := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦf : SoftVlasovFrameFields T0 f Φ := M6.m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨Csup, hCsup0, hCsup⟩ := M6.m4_Kx_bound hf hΦf hT0 hχ
  obtain ⟨CP, hCP0, hCP⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨CR, hCR0, hRC⟩ := M6.m4_Kx_rowcol hf hΦf hT0 hχ
  let Aval : ℝ := 2 * Csup + 2 * CR * CP
  have hAval0 : 0 ≤ Aval := by dsimp [Aval]; positivity
  let Cval : ℝ := Aval * Real.exp (2 * CR * T0)
  have hCval0 : 0 ≤ Cval := by dsimp [Cval]; positivity
  refine ⟨Cval, hCval0, fun N hN s t Tau hs ht hTau hst htTau z z' => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1le : softCutoffScale σ N ≤ 1 := softCutoffScale_le_one hb.hσ0 hN1
  let d : ℝ := softCutoffScale σ N
  let μ : Measure Phase := vlasovMeasure f 0
  let K : ℝ → Phase → Phase → ℝ := fun u => Kglob T0 χ d f Φ u
  let P : ℝ → Phase → Phase → ℝ := fun u => Pglob hb hΦ N Tau u
  let Pt : ℝ → Phase → Phase → ℝ := fun u => Pglob hb hΦ N t u
  let Qf : ℝ → Phase → Phase → ℝ := fun u z z' => P u z z' - Pt u z z'
  -- basic uniform bounds
  have hKb : ∀ (u : ℝ) (z z' : Phase), |K u z z'| ≤ Csup / d ^ 2 := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    exact hCsup d hd0 hd1le (kpProj 0 T0 u) hmem a b
  have hPsup : ∀ (u : ℝ) (a b : Phase), |P u a b| ≤ CP / d := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [P, Pglob, d, μ] using hCP N hN1 (kpProj 0 T0 u) hmem Tau hTau a b
  have hPtsup : ∀ (u : ℝ) (a b : Phase), |Pt u a b| ≤ CP / d := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [Pt, Pglob, d, μ] using hCP N hN1 (kpProj 0 T0 u) hmem t ht a b
  have hQsup : ∀ (u : ℝ) (a b : Phase), |Qf u a b| ≤ 2 * CP / d := by
    intro u a b
    have h1 := hPsup u a b
    have h2 := hPtsup u a b
    have hQd : Qf u a b = P u a b - Pt u a b := rfl
    rw [hQd]
    calc |P u a b - Pt u a b| ≤ |P u a b| + |Pt u a b| := abs_sub _ _
      _ ≤ CP / d + CP / d := add_le_add h1 h2
      _ = 2 * CP / d := by ring
  have hKcol : ∀ (u : ℝ) (b : Phase), ∫ w : Phase, |K u w b| ∂μ ≤ CR :=
    fun u b => Kglob_col_integral_le hb hΦ hN1 hCR0 hRC u b
  have hQmax0 : 0 ≤ 2 * CP / d := by positivity
  have hKc : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) :=
    Kglob_continuous hb hΦ hd0
  have hPc : Continuous (fun q : ℝ × (Phase × Phase) => P q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN1 Tau
  have hPtc : Continuous (fun q : ℝ × (Phase × Phase) => Pt q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN1 t
  have hQfc : Continuous (fun q : ℝ × (Phase × Phase) => Qf q.1 q.2.1 q.2.2) := by
    have h := hPc.sub hPtc
    have h' : Continuous (fun q : ℝ × (Phase × Phase) =>
        P q.1 q.2.1 q.2.2 - Pt q.1 q.2.1 q.2.2) := by
      rw [show (fun q : ℝ × (Phase × Phase) =>
            P q.1 q.2.1 q.2.2 - Pt q.1 q.2.1 q.2.2) =
          (fun q : ℝ × (Phase × Phase) => P q.1 q.2.1 q.2.2) -
            (fun q : ℝ × (Phase × Phase) => Pt q.1 q.2.1 q.2.2) from by
        funext q; rfl]
      exact h
    simpa [Qf] using h'
  -- boundary term
  let bd : Phase × Phase → ℝ := fun p =>
    (∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v p.1 p.2) -
      timeIntegratedKernel (compKernel μ K P) t Tau p.1 p.2
  have hbd_bound : ∀ p : Phase × Phase, |bd p| ≤ Aval * (Tau - t) / d ^ 2 := by
    intro p
    have hDelta : 0 ≤ Tau - t := sub_nonneg.mpr htTau
    have hfirst : |∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v p.1 p.2| ≤
        (2 * Csup / d ^ 2) * (Tau - t) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := 2 * Csup / d ^ 2)
        (f := fun v => SoftGrad.bSourceKernel χ d f Φ v p.1 p.2) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg hDelta] at h
        exact h
      · intro v hv
        rw [Real.norm_eq_abs]
        have hvS : v ∈ softTimeInterval T0 := by
          rw [Set.uIoc_of_le htTau] at hv
          exact ⟨le_trans ht.1 (le_of_lt hv.1), le_trans hv.2 hTau.2⟩
        have hb_eq : SoftGrad.bSourceKernel χ d f Φ v p.1 p.2 =
            regularisedPulledBackKernel 2 χ d f Φ v p.1 p.2 +
              regularisedPulledBackKernel 2 χ d f Φ v p.2 p.1 := rfl
        rw [hb_eq]
        have h1 := hCsup d hd0 hd1le v hvS p.1 p.2
        have h2 := hCsup d hd0 hd1le v hvS p.2 p.1
        refine (abs_add_le _ _).trans ?_
        calc |regularisedPulledBackKernel 2 χ d f Φ v p.1 p.2| +
              |regularisedPulledBackKernel 2 χ d f Φ v p.2 p.1|
            ≤ Csup / d ^ 2 + Csup / d ^ 2 := add_le_add h1 h2
          _ = 2 * Csup / d ^ 2 := by ring
    have hsecond : |timeIntegratedKernel (compKernel μ K P) t Tau p.1 p.2| ≤
        (2 * CR * (CP / d)) * (Tau - t) := by
      have hcomp_all : ∀ v : ℝ,
          |compKernel μ K P v p.1 p.2| ≤ 2 * CR * (CP / d) := by
        intro v
        have hKc_v : Continuous (fun q : Phase × Phase => K v q.1 q.2) :=
          hKc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
        have hPc_v : Continuous (fun q : Phase × Phase => P v q.1 q.2) :=
          hPc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
        have h := compKernel_abs_le_rowL1 (μ := μ) (K := K v) (Q := P v)
          (CK := Csup / d ^ 2) (CQ := CP / d) (CR := CR)
          hKc_v hPc_v (by positivity) (by positivity) hCR0
          (fun a b => hKb v a b) (fun a b => hPsup v a b) (hKcol v) p.1 p.2
        simpa only [compKernel] using h
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := 2 * CR * (CP / d))
        (f := fun v => compKernel μ K P v p.1 p.2) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg hDelta] at h
        exact h
      · intro v hv
        rw [Real.norm_eq_abs]
        exact hcomp_all v
    dsimp [bd]
    have hfactor : 2 * Csup / d ^ 2 + 2 * CR * (CP / d) ≤
        (2 * Csup + 2 * CR * CP) / d ^ 2 := by
      have hCRCP0 : 0 ≤ 2 * CR * CP := by positivity
      have hd2pos : 0 < d ^ 2 := pow_pos hd0 2
      have hle_d : 2 * CR * CP * d ≤ 2 * CR * CP := by
        calc 2 * CR * CP * d ≤ 2 * CR * CP * 1 :=
              mul_le_mul_of_nonneg_left hd1le hCRCP0
          _ = 2 * CR * CP := mul_one _
      have hcomb : 2 * Csup / d ^ 2 + 2 * CR * (CP / d) =
          (2 * Csup + 2 * CR * CP * d) / d ^ 2 := by
        field_simp [ne_of_gt hd0]
      rw [hcomb]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg d)
      linarith
    refine (abs_sub _ _).trans ?_
    have hsum := add_le_add hfirst hsecond
    refine hsum.trans ?_
    calc (2 * Csup / d ^ 2) * (Tau - t) +
          (2 * CR * (CP / d)) * (Tau - t)
        = (2 * Csup / d ^ 2 + 2 * CR * (CP / d)) * (Tau - t) := by ring
      _ ≤ ((2 * Csup + 2 * CR * CP) / d ^ 2) * (Tau - t) :=
          mul_le_mul_of_nonneg_right hfactor hDelta
      _ = Aval * (Tau - t) / d ^ 2 := by dsimp [Aval]; ring
  -- the majorant `G`
  let G : ℝ → ℝ := fun u =>
    sSup (Set.range (fun p : Phase × Phase => |Qf u p.1 p.2|))
  have hG_bdd : ∀ u, BddAbove (Set.range (fun p : Phase × Phase => |Qf u p.1 p.2|)) := by
    intro u
    refine ⟨2 * CP / d, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hQsup u p.1 p.2
  have hG_nonneg : ∀ u, 0 ≤ G u := by
    intro u
    exact le_trans (abs_nonneg _) (le_csSup (hG_bdd u) ⟨((0 : Phase), (0 : Phase)), rfl⟩)
  have hG_ge : ∀ u (p : Phase × Phase), |Qf u p.1 p.2| ≤ G u := by
    intro u p
    exact le_csSup (hG_bdd u) ⟨p, rfl⟩
  have hG_ub : ∀ u, G u ≤ 2 * CP / d := by
    intro u
    refine csSup_le ⟨|Qf u (0 : Phase) (0 : Phase)|, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact hQsup u p.1 p.2
  -- the Volterra identity for `Qf`
  have hQdecomp : ∀ u : ℝ, 0 ≤ u → u ≤ t → ∀ p : Phase × Phase,
      Qf u p.1 p.2 = bd p - timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2 := by
    intro u hu0 hut p
    have huS : u ∈ softTimeInterval T0 := ⟨hu0, le_trans hut ht.2⟩
    have hcan := canonP_diff_eq_sub_comp hb hΦ hN1 hTau hu0 hut htTau p.1 p.2
    have hPeq : P u p.1 p.2 = M6.m6CanonP hb hΦ N u Tau p.1 p.2 := by
      simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) huS p.1 p.2
    have hPteq : Pt u p.1 p.2 = M6.m6CanonP hb hΦ N u t p.1 p.2 := by
      simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) huS p.1 p.2
    have hQeq : Qf u p.1 p.2 =
        M6.m6CanonP hb hΦ N u Tau p.1 p.2 - M6.m6CanonP hb hΦ N u t p.1 p.2 := by
      simp only [Qf, hPeq, hPteq]
    rw [hQeq, hcan]
  -- pointwise difference estimates for Lipschitz continuity of `G`
  have hcomp_bound_pt : ∀ (v : ℝ) (p : Phase × Phase),
      |compKernel μ K Qf v p.1 p.2| ≤ 2 * CR * (2 * CP / d) := by
    intro v p
    have hKc_v : Continuous (fun q : Phase × Phase => K v q.1 q.2) :=
      hKc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
    have hQc_v : Continuous (fun q : Phase × Phase => Qf v q.1 q.2) :=
      hQfc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
    have h := compKernel_abs_le_rowL1 (μ := μ) (K := K v) (Q := Qf v)
      (CK := Csup / d ^ 2) (CQ := 2 * CP / d) (CR := CR)
      hKc_v hQc_v (by positivity) hQmax0 hCR0
      (fun a b => hKb v a b) (fun a b => hQsup v a b) (hKcol v) p.1 p.2
    simpa only [compKernel] using h
  have hcomp_cont_v : ∀ p : Phase × Phase,
      Continuous (fun v : ℝ => compKernel μ K Qf v p.1 p.2) := by
    intro p
    exact (compKernel_continuous (μ := μ) hKc hQfc
      (by positivity : 0 ≤ Csup / d ^ 2) hQmax0
      (fun u a b => hKb u a b) (fun u a b => hQsup u a b)).comp
      (f := fun v : ℝ => ((v, p) : ℝ × (Phase × Phase))) (by fun_prop)
  have hQdiff_le : ∀ u1 u2 : ℝ, 0 ≤ u1 → u2 ≤ t → u1 ≤ u2 → ∀ p : Phase × Phase,
      |Qf u2 p.1 p.2 - Qf u1 p.1 p.2| ≤ (4 * CR * CP / d) * (u2 - u1) := by
    intro u1 u2 hu10 hu2t hu12 p
    have hu1t : u1 ≤ t := le_trans hu12 hu2t
    have hc1 := hQdecomp u1 hu10 hu1t p
    have hc2 := hQdecomp u2 (le_trans hu10 hu12) hu2t p
    let F : ℝ → ℝ := fun v => compKernel μ K Qf v p.1 p.2
    have hT : ∀ a : ℝ, timeIntegratedKernel (compKernel μ K Qf) a t p.1 p.2 =
        ∫ v in a..t, F v := fun a => rfl
    have hdiff : Qf u2 p.1 p.2 - Qf u1 p.1 p.2 =
        ∫ v in u1..u2, F v := by
      rw [hc2, hc1]
      rw [hT u2, hT u1]
      have hint1 : IntervalIntegrable F volume u1 u2 :=
        (hcomp_cont_v p).continuousOn.intervalIntegrable_of_Icc hu12
      have hint2 : IntervalIntegrable F volume u2 t :=
        (hcomp_cont_v p).continuousOn.intervalIntegrable_of_Icc hu2t
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have h1 : (∫ v in u1..t, F v) =
          (∫ v in u2..t, F v) + (∫ v in u1..u2, F v) := by
        calc ∫ v in u1..t, F v = (∫ v in u1..u2, F v) + (∫ v in u2..t, F v) := hadd.symm
          _ = (∫ v in u2..t, F v) + (∫ v in u1..u2, F v) :=
              add_comm (∫ v in u1..u2, F v) (∫ v in u2..t, F v)
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u1) (b := u2) (C := 2 * CR * (2 * CP / d)) (f := F)
      (fun v _ => by rw [Real.norm_eq_abs]; exact hcomp_bound_pt v p)
    have hnorm' : |∫ v in u1..u2, F v| ≤ (2 * CR * (2 * CP / d)) * (u2 - u1) := by
      simpa [F, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu12)] using hnorm
    rw [hdiff]
    refine hnorm'.trans_eq ?_
    have hCeq : 2 * CR * (2 * CP / d) = 4 * CR * CP / d := by ring
    rw [hCeq]
  have hG_lip : ∀ u1 ∈ Set.Icc (0 : ℝ) t, ∀ u2 ∈ Set.Icc (0 : ℝ) t,
      |G u2 - G u1| ≤ (4 * CR * CP / d) * |u2 - u1| := by
    intro u1 hu1 u2 hu2
    have hL0 : 0 ≤ 4 * CR * CP / d := by positivity
    have hdiff_all : ∀ p : Phase × Phase,
        |Qf u2 p.1 p.2 - Qf u1 p.1 p.2| ≤ (4 * CR * CP / d) * |u2 - u1| := by
      intro p
      rcases le_total u1 u2 with hle | hle
      · have h := hQdiff_le u1 u2 hu1.1 hu2.2 hle p
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
      · have h := hQdiff_le u2 u1 hu2.1 hu1.2 hle p
        rw [abs_sub_comm (Qf u2 p.1 p.2) (Qf u1 p.1 p.2)]
        rw [abs_sub_comm u2 u1]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
    have h2 : G u2 ≤ G u1 + (4 * CR * CP / d) * |u2 - u1| := by
      refine csSup_le ⟨|Qf u2 (0 : Phase) (0 : Phase)|, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      have htri : |Qf u2 p.1 p.2| ≤
          |Qf u1 p.1 p.2| + |Qf u2 p.1 p.2 - Qf u1 p.1 p.2| := by
        have := abs_add_le (Qf u1 p.1 p.2) (Qf u2 p.1 p.2 - Qf u1 p.1 p.2)
        rwa [show Qf u1 p.1 p.2 + (Qf u2 p.1 p.2 - Qf u1 p.1 p.2) =
          Qf u2 p.1 p.2 by ring] at this
      exact htri.trans (add_le_add (hG_ge u1 p) (hdiff_all p))
    have h3 : G u1 ≤ G u2 + (4 * CR * CP / d) * |u2 - u1| := by
      refine csSup_le ⟨|Qf u1 (0 : Phase) (0 : Phase)|, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      have htri : |Qf u1 p.1 p.2| ≤
          |Qf u2 p.1 p.2| + |Qf u2 p.1 p.2 - Qf u1 p.1 p.2| := by
        have h := abs_add_le (Qf u2 p.1 p.2) (Qf u1 p.1 p.2 - Qf u2 p.1 p.2)
        rw [show Qf u2 p.1 p.2 + (Qf u1 p.1 p.2 - Qf u2 p.1 p.2) =
          Qf u1 p.1 p.2 by ring] at h
        have hlen := abs_sub_comm (Qf u1 p.1 p.2) (Qf u2 p.1 p.2)
        linarith
      exact htri.trans (add_le_add (hG_ge u2 p) (hdiff_all p))
    rw [abs_le]
    constructor <;> linarith
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) t) := by
    have hL0 : 0 ≤ 4 * CR * CP / d := by positivity
    have hLipOn : LipschitzOnWith (Real.toNNReal (4 * CR * CP / d)) G (Set.Icc (0 : ℝ) t) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro u1 hu1 u2 hu2
      rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]
      simpa [Real.norm_eq_abs, abs_sub_comm] using hG_lip u1 hu1 u2 hu2
    exact hLipOn.continuousOn
  -- Volterra inequality for `G`
  have ht0 : 0 ≤ t := ht.1
  let A : ℝ := Aval * (Tau - t) / d ^ 2
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (mul_nonneg hAval0 (sub_nonneg.mpr htTau)) (sq_nonneg d)
  have hboundG : ∀ u ∈ Set.Icc (0 : ℝ) t,
      G u ≤ A + (2 * CR) * ∫ r in u..t, G r := by
    intro u hu
    refine csSup_le ⟨|Qf u (0 : Phase) (0 : Phase)|, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    have hdecomp := hQdecomp u hu.1 hu.2 p
    have hle_ut : u ≤ t := hu.2
    have hint_bound : |timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2| ≤
        (2 * CR) * ∫ r in u..t, G r := by
      have hfun : timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2 =
          ∫ r in u..t, compKernel μ K Qf r p.1 p.2 := rfl
      rw [hfun]
      calc |∫ r in u..t, compKernel μ K Qf r p.1 p.2|
          ≤ ∫ r in u..t, |compKernel μ K Qf r p.1 p.2| :=
            intervalIntegral.abs_integral_le_integral_abs hle_ut
        _ ≤ ∫ r in u..t, 2 * CR * G r := by
            refine intervalIntegral.integral_mono_on hle_ut ?_ ?_ ?_
            · exact (hcomp_cont_v p).continuousOn.abs.intervalIntegrable_of_Icc hle_ut
            · have hGcont_sub : ContinuousOn G (Set.Icc u t) :=
                hGcont.mono (Set.Icc_subset_Icc hu.1 le_rfl)
              exact (hGcont_sub.intervalIntegrable_of_Icc hle_ut).const_mul (2 * CR)
            · intro r hr
              have hGge : |Qf r p.1 p.2| ≤ G r := hG_ge r p
              have hKc_r : Continuous (fun q : Phase × Phase => K r q.1 q.2) :=
                hKc.comp (f := fun q : Phase × Phase => (r, q)) (by fun_prop)
              have hQc_r : Continuous (fun q : Phase × Phase => Qf r q.1 q.2) :=
                hQfc.comp (f := fun q : Phase × Phase => (r, q)) (by fun_prop)
              have hQbnd : ∀ a b : Phase, |Qf r a b| ≤ G r :=
                fun a b => hG_ge r (a, b)
              have h2 := compKernel_abs_le_rowL1 (μ := μ) (K := K r) (Q := Qf r)
                (CK := Csup / d ^ 2) (CQ := G r) (CR := CR)
                hKc_r hQc_r (by positivity) (hG_nonneg r) hCR0
                (fun a b => hKb r a b) hQbnd (hKcol r) p.1 p.2
              simpa only [compKernel] using h2
        _ = (2 * CR) * ∫ r in u..t, G r := by
            rw [intervalIntegral.integral_const_mul]
    calc |Qf u p.1 p.2|
        = |bd p - timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2| := by rw [hdecomp]
      _ ≤ |bd p| + |timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2| := abs_sub _ _
      _ ≤ A + (2 * CR) * ∫ r in u..t, G r := by
          have hbd := hbd_bound p
          have hAeq : A = Aval * (Tau - t) / d ^ 2 := rfl
          rw [hAeq]
          exact add_le_add hbd hint_bound
  have hGr := backward_gronwall (g := G) (a := (0 : ℝ)) (b := t)
    (A := A) (K := 2 * CR) ht0 (by positivity) hGcont (fun r _ => hG_nonneg r) hboundG
  have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, hst⟩
  have hGs := hGr s hsIcc
  have hexp_le : Real.exp ((2 * CR) * (t - 0)) ≤ Real.exp ((2 * CR) * T0) := by
    apply Real.exp_le_exp.mpr
    have h2CR0 : 0 ≤ 2 * CR := by positivity
    have htT : t ≤ T0 := ht.2
    nlinarith
  have hQ_s : |Qf s z z'| ≤ G s := hG_ge s (z, z')
  have hqeq : |qKernel hb hΦ N s t Tau z z'| = |Qf s z z'| := by
    have hPeq : P s z z' = M6.m6CanonP hb hΦ N s Tau z z' := by
      simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) hs z z'
    have hPteq : Pt s z z' = M6.m6CanonP hb hΦ N s t z z' := by
      simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) hs z z'
    simp only [qKernel, Qf, hPeq, hPteq]
  rw [hqeq]
  refine hQ_s.trans (hGs.trans ?_)
  calc A * Real.exp ((2 * CR) * (t - 0))
      ≤ A * Real.exp ((2 * CR) * T0) := mul_le_mul_of_nonneg_left hexp_le hA0
    _ = Cval * (Tau - t) / d ^ 2 := by
        dsimp [A, Cval, Aval]
        field_simp [ne_of_gt hd0]

/-- Pointwise first-slot gradient bound for a difference of kernels from the
corresponding `HasFDerivAt` statements. -/
lemma gradNormKernel_sub_le_of_hasFDeriv {A B : Phase → Phase → ℝ}
    {DA DB : Phase →L[ℝ] ℝ} {z z' : Phase}
    (hA : HasFDerivAt (fun w : Phase => A w z') DA z)
    (hB : HasFDerivAt (fun w : Phase => B w z') DB z) :
    gradNormKernel (fun x y => A x y - B x y) z z' ≤ ‖DA‖ + ‖DB‖ := by
  have hfun : (fun w : Phase => (fun x y => A x y - B x y) w z') =
      (fun w : Phase => A w z') - (fun w : Phase => B w z') := rfl
  unfold gradNormKernel
  rw [hfun, (hA.sub hB).fderiv]
  exact norm_sub_le _ _

lemma gradNormKernel_sub_eq_fstDeriv_sub {Q1 Q2 : Phase → Phase → ℝ}
    (h1 : ContDiff ℝ 1 (fun p : Phase × Phase => Q1 p.1 p.2))
    (h2 : ContDiff ℝ 1 (fun p : Phase × Phase => Q2 p.1 p.2)) (z w : Phase) :
    gradNormKernel (fun a b => Q1 a b - Q2 a b) z w =
      ‖fstDeriv Q1 z w - fstDeriv Q2 z w‖ := by
  have hcd : ContDiff ℝ 1 (fun p : Phase × Phase =>
      (fun a b => Q1 a b - Q2 a b) p.1 p.2) := by
    simpa [Pi.sub_apply] using h1.sub h2
  rw [gradNormKernel_eq_norm_fstDeriv hcd z w]
  have hfd : fderiv ℝ (fun p : Phase × Phase => Q1 p.1 p.2 - Q2 p.1 p.2) (z, w) =
      fderiv ℝ (fun p : Phase × Phase => Q1 p.1 p.2) (z, w) -
        fderiv ℝ (fun p : Phase × Phase => Q2 p.1 p.2) (z, w) := by
    have h1d := (h1.differentiable one_ne_zero) (z, w)
    have h2d := (h2.differentiable one_ne_zero) (z, w)
    have h := h1d.hasFDerivAt.sub h2d.hasFDerivAt
    have hfun : (fun p : Phase × Phase => Q1 p.1 p.2 - Q2 p.1 p.2) =
        (fun p : Phase × Phase => Q1 p.1 p.2) -
          (fun p : Phase × Phase => Q2 p.1 p.2) := rfl
    rw [hfun]
    exact h.fderiv
  unfold fstDeriv
  rw [hfd, ContinuousLinearMap.sub_comp]

lemma gradNormKernel_sub_le {Q1 Q2 : Phase → Phase → ℝ}
    (h1 : ContDiff ℝ 1 (fun p : Phase × Phase => Q1 p.1 p.2))
    (h2 : ContDiff ℝ 1 (fun p : Phase × Phase => Q2 p.1 p.2)) (z w : Phase) :
    gradNormKernel (fun a b => Q1 a b - Q2 a b) z w ≤
      gradNormKernel Q1 z w + gradNormKernel Q2 z w := by
  rw [gradNormKernel_sub_eq_fstDeriv_sub h1 h2 z w,
    gradNormKernel_eq_norm_fstDeriv h1 z w, gradNormKernel_eq_norm_fstDeriv h2 z w]
  exact norm_sub_le _ _


end RieszChaos.ProofsB.E4Inc
