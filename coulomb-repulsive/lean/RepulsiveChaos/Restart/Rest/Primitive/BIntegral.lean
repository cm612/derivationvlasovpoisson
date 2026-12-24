module
public import RepulsiveChaos.Restart.Rest.Primitive.BTransfer
public import RepulsiveChaos.Restart.Rest.Canonical.Moments
public import RepulsiveChaos.Restart.Rest.Step.PairSums

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- IP4-6: uniform polynomial cap on every B list, no velocity bound.
The scale q/(core*avgTau) actually tends to zero. -/
theorem crude_B_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ u ∈ Icc 0 T, ∀ (Y : Config N) (S : Finset (Fin N)), |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) Y| ≤ (N:ℝ)^5 := by
  obtain ⟨C,hC,Nc,hCrude⟩ := near_primitive_crude δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Np,hNp⟩ := polylog_le_rpow 1 C one_pos 1 hC.le
  refine ⟨max Nc Np,?_⟩
  intro f hf φ hφ N hN hN2 u hu Y S
  let P := primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u
  let τ := avgTau δ N
  have hτ : 0<τ := by unfold τ avgTau;positivity
  have hε : 0<coreRadius δ N := coreRadius_pos (by omega) δ
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hscale : charge N/(coreRadius δ N*τ)≤1 := by
    unfold charge coreRadius τ avgTau
    rw [← Real.rpow_neg_one,← Real.rpow_add hn,← Real.rpow_sub hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hp (z z' : Phase) : |P z z'|≤(N:ℝ) := by
    have h := hCrude N (by omega) hN2 f hf φ hφ u hu z z'
    have h' := (le_add_of_nonneg_left (abs_nonneg (primitiveP f φ (nearForce χ δ σ N) N τ u z z'))).trans h
    have h'' : |P z z'|≤C*logScale N*(charge N/(coreRadius δ N*τ)) := by
      have hh : |P z z'|≤(C*logScale N*charge N/coreRadius δ N)/τ :=
        (le_div_iff₀ hτ).mpr (by rw [mul_comm];exact h')
      exact hh.trans_eq (by field_simp [hε.ne',hτ.ne'])
    have hL : 0≤logScale N := by linarith [StepRest.step_logScale_one_le hN2]
    refine h''.trans ?_
    have hh := hNp N (by omega)
    rw [pow_one,Real.rpow_one] at hh
    exact (mul_le_of_le_one_right (by positivity : 0≤C*logScale N) hscale).trans hh
  unfold pairSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow (i : Fin N) : |∑ j∈S.filter (fun j=>i<j),P (Y i) (Y j)|≤(N:ℝ)^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _=>hp (Y i) (Y j)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,pow_two]
    have h : ((S.filter (fun j=>i<j)).card:ℝ)≤N := by exact_mod_cast (show (S.filter (fun j=>i<j)).card≤N by simpa using (S.filter (fun j=>i<j)).card_le_univ)
    exact mul_le_mul_of_nonneg_right h hn.le
  refine (Finset.sum_le_sum fun i _=>hrow i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs : (S.card:ℝ)≤N := by exact_mod_cast (show S.card≤N by simpa using S.card_le_univ)
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg (N:ℝ))).trans ?_
  rw [← pow_succ',show 2+1=3 by norm_num]
  exact pow_le_pow_right₀ hn1 (by decide : 3≤5)

set_option maxHeartbeats 500000 in
/-- IP4-7 deterministic integration: on good times use the B test, and
on the bad times use the polynomial cap. -/
theorem step_B_integral (δ σ T pad Cdata cdata γ Cdel : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ℓmax : ℝ,0≤ℓmax → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ ab : ℝ × ℝ, ab.1 ∈ Icc 0 T → ab.2 ∈ Icc ab.1 T → ab.2-ab.1 ≤ ℓmax →
      volume {u ∈ Icc ab.1 ab.2 | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))} ≤ ENNReal.ofReal (ℓmax*Real.exp (-likelihoodScale δ N)) →
      ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
        |∫ u in ab.1..ab.2, pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))| ≤
          ℓmax*(likelihoodScale δ N*(N:ℝ)^(-γ)+Real.exp (-likelihoodScale δ N)*(N:ℝ)^5) := by
  obtain ⟨Nc,hCrude⟩ := crude_B_bound δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Nm,hReg⟩ := primitiveB_measurable_clamped δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨max Nc Nm,?_⟩
  intro f hf φ hφ N hN hN2 ℓmax hℓ Z hZ ab ha hb hlen hbad S hS
  let p := likelihoodScale δ N
  let Y := particleFlow δ σ ab.1 Z
  let W := fun u : ℝ=>fun i=>φ u ab.1 (Y i)
  let F := fun u=>pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) (W u)
  let V := p*(N:ℝ)^(-γ)
  let bad := {u∈Icc ab.1 ab.2 | ¬goodB δ σ χ f φ γ Cdel Kdel u (W u)}
  have hV : 0≤V := by unfold V p likelihoodScale;positivity
  have htime (u : ℝ) (hu : u∈Icc ab.1 ab.2) : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hReg' := (hReg f hf φ hφ N (by omega) hN2).2
  have hbadm : MeasurableSet bad := by
    let D := {q : ℝ × Config N | q.1∈Icc ab.1 ab.2 ∧ ¬goodB δ σ χ f φ γ Cdel Kdel q.1 (fun i=>φ q.1 ab.1 (q.2 i))}
    have hD := badB_time_set_measurable δ σ T pad Cdata cdata χ f hf φ hφ γ Cdel Kdel ab.1 ab.2 ha hb hReg'
    exact (measurable_id.prodMk measurable_const) hD
  have hW (i : Fin N) : ContinuousOn (fun u=>W u i) (Icc ab.1 ab.2) :=
    hφ.1.joint_continuous.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun u hu=>⟨stop_padded hf (htime u hu),stop_padded hf ha,mem_univ _⟩)
  have hFc : ContinuousOn F (Icc ab.1 ab.2) := by
    unfold F pairSum
    apply continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>?_))
    refine (hReg'.comp_continuousOn (continuousOn_id.prodMk ((hW i).prodMk (hW j)))).congr ?_
    intro u hu
    change _=primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T u) (W u i) (W u j)
    rw [tpClamp_of_mem (htime u hu)]
  have hFi : IntegrableOn (fun u=>|F u|) (Icc ab.1 ab.2) volume := hFc.abs.integrableOn_Icc
  have hiC : IntegrableOn (fun _ : ℝ=>V) (Icc ab.1 ab.2) := integrableOn_const
  have hiBad : IntegrableOn (bad.indicator (fun _ : ℝ=>(N:ℝ)^5)) (Icc ab.1 ab.2) :=
    (show IntegrableOn (fun _ : ℝ=>(N:ℝ)^5) (Icc ab.1 ab.2) from integrableOn_const).indicator hbadm
  have hi : IntegrableOn (fun u=>V+bad.indicator (fun _=>(N:ℝ)^5) u) (Icc ab.1 ab.2) volume := hiC.add hiBad
  have hpt (u : ℝ) (hu : u∈Icc ab.1 ab.2) : |F u|≤V+bad.indicator (fun _=>(N:ℝ)^5) u := by
    by_cases hgood : goodB δ σ χ f φ γ Cdel Kdel u (W u)
    · rw [indicator_of_notMem (show u∉bad from fun hu'=>hu'.2 hgood),add_zero]
      exact hgood S hS
    · rw [indicator_of_mem (show u∈bad from ⟨hu,hgood⟩)]
      exact (hCrude f hf φ hφ N (by omega) hN2 u (htime u hu) (W u) S).trans (le_add_of_nonneg_left hV)
  rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc]
  change |∫ u in Icc ab.1 ab.2,F u|≤_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (μ:=volume.restrict (Icc ab.1 ab.2)) F).trans ?_
  simp only [Real.norm_eq_abs]
  refine (setIntegral_mono_on hFi hi measurableSet_Icc hpt).trans ?_
  rw [integral_add hiC hiBad,
      setIntegral_const,integral_indicator hbadm,Measure.restrict_restrict hbadm]
  have hs : bad∩Icc ab.1 ab.2=bad := inter_eq_left.mpr (fun u hu=>hu.1)
  rw [hs,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hb.1),smul_eq_mul,smul_eq_mul]
  have hbad' : volume.real bad≤ℓmax*Real.exp (-p) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal (by positivity))
  change _≤ℓmax*(V+Real.exp (-p)*(N:ℝ)^5)
  nlinarith only [mul_le_mul_of_nonneg_right hlen hV,mul_le_mul_of_nonneg_right hbad' (by positivity : 0≤(N:ℝ)^5)]

end RepulsiveChaos.RestartRest
