module

public import RieszChaos.ProofsB.M3.JointCutoff

public import RieszChaos.ProofsB.Mid.MidRawCertificate

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
set_option backward.isDefEq.respectTransparency false

/-- All seven midpoint conclusions for a specified correction. -/
def mthree_result (α T : ℝ) (f : ℝ → Phase → ℝ) (K : Set ℝ) (sc : ℝ → MidScales)
    (χ : ℝ → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : ℝ → (N : ℕ) → ConfigObservable N) : Prop :=
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z|  ≤  B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N)

set_option maxHeartbeats 790000 in
/-- Conditional N9 closure retaining the actual witness. The estimates follow
MidConditionalClosure, with the existential introduction removed. -/
theorem mthree_explicit_raw {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc) (χ : ℝ → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (raw : MidRawCertificate α T f K sc χ S scData.delta) :
    mthree_result α T f K sc χ S (fun z N =>
      mthree_cutoff (midSourceB (sc z) N) (midSourceT (sc z) N)
        (midCutoffLam scData.delta N) (raw.P z N) (raw.Z z N)) := by
  classical
  let δ := scData.delta
  let lam (N : ℕ) := midCutoffLam δ N
  let Q (z : ℝ) (N : ℕ) := shellSymmetrisedKernel α χ ((sc z).r N) f
  let B₀ (z : ℝ) (N : ℕ) (s : ℝ) (X : Config N) := pairKernelAverage (Q z N s) X
  let b (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 f s (B₀ z N s)
  let w (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 f s (raw.W z N s)
  let z₂ (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 f s (raw.Z z N s)
  let pt (z : ℝ) (N : ℕ) (s : ℝ) := (productLaw f s N).real {X | lam N/2 < |raw.P z N s X|}
  let E₁ (z : ℝ) (N : ℕ) (s : ℝ) (X : Config N) :=
    particleTransportDerivative T (S N) (raw.P z N) s X+B₀ z N s X+raw.W z N s X
  let E₂ (z : ℝ) (N : ℕ) (s : ℝ) (X : Config N) :=
    particleTransportDerivative T (S N) (raw.Z z N) s X-raw.W z N s X
  let Pstar (z : ℝ) (N : ℕ) : ConfigObservable N :=
    if midSourceB (sc z) N ≤ midSourceT (sc z) N then
      micTruncObs micLambda (lam N) (fun t X=>raw.P z N t X+raw.Z z N t X)
    else fun t X=>micTruncObs micLambda (lam N) (raw.P z N) t X+
      micTruncObs micLambda (lam N) (raw.Z z N) t X
  change mthree_result α T f K sc χ S Pstar
  have hb (z : ℝ) (N : ℕ) (s : ℝ) : 0 ≤ b z N s := Real.sqrt_nonneg _
  have hw (z : ℝ) (N : ℕ) (s : ℝ) : 0 ≤ w z N s := Real.sqrt_nonneg _
  have hz (z : ℝ) (N : ℕ) (s : ℝ) : 0 ≤ z₂ z N s := Real.sqrt_nonneg _
  have hlam (N : ℕ) : 0<lam N := midCutoffLam_pos δ N
  have hprob (N : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) T) : IsProbabilityMeasure (productLaw f s N) := by
    have hsub : s∈profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
    haveI : IsProbabilityMeasure (vlasovMeasure f s) := hf.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hsub
    rw [show productLaw f s N=Measure.pi (fun _ : Fin N=>vlasovMeasure f s) from rfl]
    infer_instance
  have hfixed (z : ℝ) (hzK : z∈K) (N : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) T) :
      (∀ t (τ : Equiv.Perm (Fin N)) X,Pstar z N t (X ∘ τ)=Pstar z N t X) ∧
      Measurable (Function.uncurry (Pstar z N)) ∧ TransportDifferentiable T (S N) (Pstar z N) ∧
      (∀ t X,|Pstar z N t X| ≤ 4*lam N) ∧ MicroIntegrable T f (S N) (Pstar z N) (Q z N) s ∧
      configL1Norm f s (Pstar z N s) ≤ configL1Norm f s (raw.P z N s)+configL1Norm f s (raw.Z z N s) ∧
      midResidualL1 T f (S N) (Pstar z N) (Q z N) s ≤
        configL1Norm f s (E₁ z N s)+configL1Norm f s (E₂ z N s)+
        (b z N s+w z N s)*Real.sqrt (pt z N s)+
        (if midSourceB (sc z) N ≤ midSourceT (sc z) N then b z N s else w z N s)*(2*z₂ z N s/lam N) := by
    haveI : IsProbabilityMeasure (productLaw f s N) := hprob N s hs
    have hsub : s∈profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
    have hfs := (hf.toBaseProfile.schwartz.contDiff s hsub).continuous.measurable
    have hPsm : Measurable (raw.Z z N s) := (raw.measZ z hzK N).comp (measurable_const.prodMk measurable_id)
    have hZrow : (∫ X,raw.Z z N s X^2 ∂(productLaw f s N))=(z₂ z N s)^2 := by
      unfold z₂ midRawL2
      rw [Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
    have hδZ := mid_tail_second (μ:=productLaw f s N) (raw.Z z N s) hPsm (raw.intZ2 z hzK N s hs)
      (div_pos (hlam N) (by norm_num : (0:ℝ)<2)) hZrow.le
    have hδZ' : (productLaw f s N).real {X | lam N/2 < |raw.Z z N s X|} ≤ (2*z₂ z N s/lam N)^2 := by
      refine hδZ.trans_eq ?_
      ring
    have hBrow : (∫ X,B₀ z N s X^2 ∂(productLaw f s N))=(b z N s)^2 := by
      unfold b midRawL2; rw [Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
    have hWrow : (∫ X,raw.W z N s X^2 ∂(productLaw f s N))=(w z N s)^2 := by
      unfold w midRawL2; rw [Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
    have H := mid_chosen_observable (hS N) hf.toBaseProfile.hT (raw.P z N) (raw.Z z N) (Q z N)
      (raw.measP z hzK N) (raw.measZ z hzK N) (raw.tdP z hzK N) (raw.tdZ z hzK N)
      (raw.symP z hzK N) (raw.symZ z hzK N) (hlam N) hsub hfs (raw.W z N s)
      (raw.intP z hzK N s hs) (raw.intZ z hzK N s hs) (raw.measW z hzK N s hs)
      (raw.measB z hzK N s hs) (raw.intE₁ z hzK N s hs) (raw.intE₂ z hzK N s hs)
      (raw.intB2 z hzK N s hs) (raw.intW2 z hzK N s hs)
      (hb z N s) (hw z N s) hBrow.le hWrow.le (show _ ≤ pt z N s from le_rfl) hδZ'
      (midSourceB (sc z) N ≤ midSourceT (sc z) N)
    have hratio : 0 ≤ 2*z₂ z N s/lam N := div_nonneg (mul_nonneg (by norm_num) (hz z N s)) (hlam N).le
    simpa only [Real.sqrt_sq hratio,Pstar,midResidualL1,E₁,E₂,B₀] using H
  have hzero : (0:ℝ)∈Icc (0:ℝ) T := ⟨le_rfl,hf.toBaseProfile.hT.le⟩
  have htail := mid_uniform_tail_budget scData T b w z₂ pt hb hw hz raw.Bsecond raw.Wsecond raw.Zsecond raw.Ptail
  have hrawBudget := mid_uniform_raw_residual scData
  have hUbudget := mid_uniform_cutoff_budget scData
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hzK N
    exact (hfixed z hzK N 0 hzero).1
  · intro z hzK N
    exact (hfixed z hzK N 0 hzero).2.1
  · intro z hzK N
    exact (hfixed z hzK N 0 hzero).2.2.1
  · intro z hzK N s hs
    exact (hfixed z hzK N s hs).2.2.2.2.1
  · refine ⟨fun _ N=>4*lam N,?_,δ/8,by unfold δ; linarith [scData.delta_pos],?_⟩
    · intro z hzK N s hs X
      exact (hfixed z hzK N s hs).2.2.2.1 s X
    · refine ⟨4,by norm_num,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN z hzK
      unfold lam midCutoffLam
      rw [max_eq_left hN]
      simp [show -δ/8=-(δ/8) by ring]
  · intro η hη
    obtain ⟨CP,hCP,HP⟩ := raw.Pfirst η hη
    obtain ⟨CZ,hCZ,HZ⟩ := raw.Zsecond η hη
    obtain ⟨CU,hCU,HU⟩ := hUbudget
    refine ⟨CP+CZ*CU,by positivity,?_⟩
    filter_upwards [HP,HZ,HU,scData.positive_lengths,scData.H_ge_one,eventually_ge_atTop (1:ℕ)] with
      N hp hz' hu hpos hH hN z hzK s hs
    haveI : IsProbabilityMeasure (productLaw f s N) := hprob N s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hpos z hzK
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hU0 := (hu z hzK).1
    have hHp : 0 ≤ (sc z).H N := by linarith [hH z hzK]
    have hU : midU (sc z) N ≤ CU*(sc z).H N := by
      refine (hu z hzK).2.1.trans ?_
      have H := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [scData.delta_pos] : -scData.delta ≤ 0)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hCU) hHp).trans_eq (by ring)
    have hZ2 := raw.intZ2 z hzK N s hs
    have hZabs : Integrable (fun X=>|raw.Z z N s X|^2) (productLaw f s N) := by simp only [sq_abs]; exact hZ2
    have H := mid_row_product_bound (μ:=productLaw f s N) (fun X=>|raw.Z z N s X|) (fun _=>1)
      (fun _=>abs_nonneg _) (fun _=>zero_le_one) hZabs (by simp) (hz z N s) zero_le_one
      (by simp only [sq_abs,z₂,midRawL2]; exact le_rfl) (by simp)
    have hZfirst : configL1Norm f s (raw.Z z N s) ≤ z₂ z N s := by simpa [configL1Norm] using H.2
    have hP0 : 0 ≤ configL1Norm f s (raw.P z N s) := integral_nonneg (fun _=>abs_nonneg _)
    have hP' : configL1Norm f s (raw.P z N s) ≤ CP*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hP0,abs_of_nonneg (show 0 ≤ Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d by positivity)] using hp z hzK s hs
    have hzL : z₂ z N s ≤ CZ*(N:ℝ)^η*((sc z).L N*midU (sc z) N) := by
      have HH := hz' z hzK s hs
      change ‖z₂ z N s‖≤_ at HH
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hz z N s),abs_of_nonneg (mul_nonneg hL.le hU0)] using HH
    have hzL' := hzL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hL.le) (by positivity : 0 ≤ CZ*(N:ℝ)^η))
    have hfirst := (hfixed z hzK N s hs).2.2.2.2.2.1
    have hpstar0 : 0 ≤ configL1Norm f s (Pstar z N s) := integral_nonneg (fun _=>abs_nonneg _)
    simp only [Real.norm_eq_abs,abs_of_nonneg hpstar0,abs_of_nonneg (show 0 ≤ Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d+(sc z).L N*(sc z).H N by positivity)]
    refine (hfirst.trans (add_le_add hP' (hZfirst.trans hzL'))).trans ?_
    have H1 : 0 ≤ CZ*CU*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by positivity
    have H2 : 0 ≤ CP*(N:ℝ)^η*((sc z).L N*(sc z).H N) := by positivity
    nlinarith only [H1,H2]
  · refine ⟨δ/2,by unfold δ; linarith [scData.delta_pos],?_⟩
    intro η hη
    obtain ⟨CR,hCR,HR⟩ := raw.rawResidual η hη
    obtain ⟨CQ,hCQ,HQ⟩ := hrawBudget
    obtain ⟨CT,hCT,HT⟩ := htail
    refine ⟨CR*CQ+CT,by positivity,?_⟩
    filter_upwards [HR,HQ,HT,scData.positive_lengths,scData.H_ge_one,eventually_ge_atTop (1:ℕ)] with
      N hR hQ hT hpos hH hN z hzK s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hpos z hzK
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hH0 : 0 ≤ (sc z).H N := by linarith [hH z hzK]
    have hs0 : 0 ≤ midRawResidualScale (sc z) N := by
      simp only [midRawResidualScale,mid1First,mid1Second,mid2First,mid2Second,mid3,midU,midD,midG,midC1,midC2,midM1,midM2,midX,midKappa]
      positivity
    have hE0 : 0 ≤ configL1Norm f s (E₁ z N s)+configL1Norm f s (E₂ z N s) :=
      add_nonneg (integral_nonneg (fun _=>abs_nonneg _)) (integral_nonneg (fun _=>abs_nonneg _))
    have hR' : configL1Norm f s (E₁ z N s)+configL1Norm f s (E₂ z N s) ≤ CR*(N:ℝ)^η*midRawResidualScale (sc z) N := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hs0,abs_of_nonneg hE0,E₁,E₂,B₀,Q] using hR z hzK s hs
    have hRaw := hR'.trans (mul_le_mul_of_nonneg_left (hQ z hzK) (by positivity : 0 ≤ CR*(N:ℝ)^η))
    let base := (sc z).h N^(-(1:ℝ)/2)*(sc z).r N^(sc z).d
    let dec := (N:ℝ)^(-(δ/2))*(sc z).H N
    have hdec : (N:ℝ)^(-scData.delta)*(sc z).H N ≤ dec :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by unfold δ; linarith [scData.delta_pos])) hH0
    have hRaw' : configL1Norm f s (E₁ z N s)+configL1Norm f s (E₂ z N s) ≤ CR*CQ*(N:ℝ)^η*(base+dec) := by
      exact (hRaw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl base) hdec) hCQ)
        (by positivity))).trans_eq (by ring)
    have hTail' := hT z hzK s hs
    rw [show -scData.delta/2=-(δ/2) by unfold δ; ring] at hTail'
    have hRes := (hfixed z hzK N s hs).2.2.2.2.2.2
    have hB0 : 0 ≤ base := by unfold base; positivity
    have hDec0 : 0 ≤ dec := by unfold dec; positivity
    have hRes0 : 0 ≤ midResidualL1 T f (S N) (Pstar z N) (Q z N) s := integral_nonneg (fun _=>abs_nonneg _)
    change ‖midResidualL1 T f (S N) (Pstar z N) (Q z N) s‖≤(CR*CQ+CT)*(N:ℝ)^η*‖base+dec‖
    simp only [Real.norm_eq_abs,abs_of_nonneg hRes0,abs_of_nonneg (add_nonneg hB0 hDec0)]
    have hTail'' := hTail'.trans_eq (show CT*(N:ℝ)^(-(δ/2))*(sc z).H N=CT*dec by unfold dec; ring)
    have hfinal := add_le_add hRaw' hTail''
    -- The expression of the tail is exactly the one in hfixed.
    refine hRes.trans ?_
    calc _ = (configL1Norm f s (E₁ z N s)+configL1Norm f s (E₂ z N s))+
       ((b z N s+w z N s)*Real.sqrt (pt z N s)+
        (if midSourceB (sc z) N ≤ midSourceT (sc z) N then b z N s else w z N s)*(2*z₂ z N s/lam N)) := by ring
      _  ≤  CR*CQ*(N:ℝ)^η*(base+dec)+CT*dec := hfinal
      _  ≤  _ := by
        change _  ≤  (CR*CQ+CT)*(N:ℝ)^η*(base+dec)
        have Hη := Real.one_le_rpow hn hη.le
        have Hextra1 : 0 ≤ CT*(N:ℝ)^η*base := by positivity
        have Hextra2 := mul_le_mul_of_nonneg_right Hη (mul_nonneg hCT hDec0)
        nlinarith only [Hextra1,Hextra2]

end RieszChaos.ProofsB
