module

public import ChaosF.Section7.Proofs.MkrRestAux
public import ChaosF.Section7.Proofs.MkrRestore
public import ChaosF.Section7.Proofs.MkrMajorant2
public import ChaosF.Section7.Proofs.MkrFactor
public import ChaosF.Section6.Proofs.RestoreOneDensity
public import ChaosF.Section6.Proofs.RestoreJointWeight
public import ChaosF.Section6.Proofs.RestoreTonelli
public import ChaosF.Section6.Proofs.RestoreLogScale
public import ChaosF.Section6.Proofs.RestoreReferenceFine

/-! # Part F, marker block: the price of a change of class (MkrRestStep)

* `mkr_one_expectation`: the expectation over one offset of the change of the work, from a pointwise
  majorant of the change by the restored positions (`restore_one_expectation` without the guards).
* `mkr_step_proof`: the first clause of `marker_restore`.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace
open S6

theorem mkr_one_expectation {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q Q' : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    [IsProbabilityMeasure (F.pairLaw s Zh M e)]
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (a b : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ) (G : Pos → ℝ) (hGm : Measurable G) (hG : ∀ z, 0 ≤ G z) (C : ENNReal)
    (hpt : ∀ x : Pos × Pos,
      ENNReal.ofReal |F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
        F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e| ≤
      ∫⁻ t in Icc a b ∩ probeTimeSet (F:=F) s Zh (M e).1 (M e).2,
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) *
          ENNReal.ofReal (G (restorePositionExt (F:=F) s Zh M ξ Q ω e (x,t)) +
            G (restorePositionExt (F:=F) s Zh M ξ Q' ω e (x,t))))
    (hconditional : ∀ U ∈ ({Q,Q'} : Finset (Finset (Fin n))), ∀ t ∈ Icc s F.θ,
       (∫⁻ x, ENNReal.ofReal (G ((F.dz s (frozenArray Zh M ξ U ω e x) (M e).1 (M e).2 t).1))
         ∂(F.pairLaw s Zh M e)) ≤ C) :
    (∫⁻ x, ENNReal.ofReal |F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
      F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e| ∂(F.pairLaw s Zh M e)) ≤
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) *
        (2*C) * volume (probeTimeSet (F:=F) s Zh (M e).1 (M e).2) := by
  classical
  let i := (M e).1
  let j := (M e).2
  let μ := F.pairLaw s Zh M e
  let B := ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖))
  let H := probeTimeSet (F:=F) s Zh i j
  let J := Icc a b ∩ H
  let U (x : (Pos × Pos) × ℝ) := restorePositionExt (F:=F) s Zh M ξ Q ω e x
  let V (x : (Pos × Pos) × ℝ) := restorePositionExt (F:=F) s Zh M ξ Q' ω e x
  let W (x : (Pos × Pos) × ℝ) := B*ENNReal.ofReal (G (U x)+G (V x))
  let f (x : Pos × Pos) := F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
    F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e
  have hUm : Measurable U := restore_position_ext_meas s Zh M ξ Q ω e P Bs T pad Cf cf h
  have hVm : Measurable V := restore_position_ext_meas s Zh M ξ Q' ω e P Bs T pad Cf cf h
  have hGadd : Measurable (fun x : (Pos × Pos) × ℝ => ENNReal.ofReal (G (U x)+G (V x))) :=
    ((hGm.comp hUm).add (hGm.comp hVm)).ennreal_ofReal
  have hW : Measurable W := measurable_const.mul hGadd
  have hJ : MeasurableSet J := measurableSet_Icc.inter (probe_time_meas s Zh P Bs T pad Cf cf h i j)
  have hJsub : J ⊆ Icc s F.θ := fun _ ht => Icc_subset_Icc ha hb ht.1
  have hpoint (x : Pos × Pos) : ENNReal.ofReal |f x| ≤ ∫⁻ t in J, W (x,t) := by
    exact hpt x
  have htest (t : ℝ) (ht : t ∈ J) : ∫⁻ x, W (x,t) ∂μ ≤ B*(2*C) := by
    unfold W
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hUm' : Measurable (fun x : Pos × Pos => U (x,t)) :=
      hUm.comp (measurable_id.prodMk measurable_const)
    have hGm' : Measurable (fun x : Pos × Pos => ENNReal.ofReal (G (U (x,t)))) :=
      (hGm.comp hUm').ennreal_ofReal
    rw [show (fun x : Pos × Pos => ENNReal.ofReal (G (U (x,t))+G (V (x,t)))) =
      (fun x => ENNReal.ofReal (G (U (x,t)))+ENNReal.ofReal (G (V (x,t)))) from
      funext fun x => ENNReal.ofReal_add (hG _) (hG _),
      lintegral_add_left hGm', two_mul]
    exact add_le_add
      (by simpa only [U,restore_position_ext_eq s Zh M ξ Q ω e _ t P Bs T pad Cf cf h (hJsub ht)] using
        hconditional Q (by simp) t (hJsub ht))
      (by simpa only [V,restore_position_ext_eq s Zh M ξ Q' ω e _ t P Bs T pad Cf cf h (hJsub ht)] using
        hconditional Q' (by simp) t (hJsub ht))
  exact (restore_tonelli μ J hJ f W hW (B*(2*C)) hpoint htest).trans
    (mul_le_mul_of_nonneg_left (measure_mono (show J ⊆ H from inter_subset_right)) (by positivity))

theorem mkr_rest_times {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (hcase : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) : s ≤ t₁ ∧ t₂ ≤ θ := by
  cases hcase with
  | outerSuffix b₁ h1 h2 _ => exact ⟨h1, le_refl _⟩
  | outerStep b₁ h1 h2 _ => exact ⟨le_refl _, h2⟩
  | outerStart => exact ⟨le_refl _, le_refl _⟩
  | innerSuffix a₁ b₁ T' Ea _ _ h3 _ _ h6 _ _ => exact ⟨h3, h6⟩
  | innerStep a₁ b₁ Ea _ _ _ h7 _ _ => exact ⟨le_refl _, h7⟩

theorem mkr_rest_bpair_nonneg {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (e d : Fin n) : 0 ≤ bpair F s Zh M e d := by
  unfold bpair
  exact Finset.sum_nonneg fun l _ => add_nonneg (le_min zero_le_one (matching_Bw_nonneg F s Zh _ _ _))
    (le_min zero_le_one (matching_Bw_nonneg F s Zh _ _ _))

set_option maxHeartbeats 800000 in
/-- The first clause of `marker_restore`: the price of a change of class of the marked work. -/
theorem mkr_step_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
      ∀ (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
        ∫ x, |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
            Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤
          ∑ d ∈ C₂.erase e, C' * logScale N ^ 1 * (jStar N * (scRf N / scRho N) * bpair F s Zh M e d) := by
  classical
  by_cases hcf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 1, fun F N s _ h => (hcf h.env.data.C_pos).elim⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1, one_pos, 1, fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨N₁,h₁⟩ := cap_scales Cf
  obtain ⟨N₂,h₂⟩ := nc_small_scales Cf
  obtain ⟨N₃,h₃⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hpad)
  obtain ⟨_,_,N₄,h₄⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₅,h₅⟩ := probe_scales Cf 1 one_pos Bs
  obtain ⟨K,hK,N₆,h₆⟩ := restore_one_density P hP Bs T pad Cf cf
  obtain ⟨CU,C₀,hCU,hC₀,hUV⟩ := restore_uniform_fine_weight Bs
  obtain ⟨C₃,hC₃,m₃,N₇,hfac⟩ := marker_factor_proof P Bs T pad Cf cf hP A hA C m
  obtain ⟨Lφ, hφP⟩ := mkr_phi_lipschitz P hP
  obtain ⟨Lχ, hχP⟩ := mkr_chi_lipschitz P hP
  have hDm : 0 < mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) := by unfold mkrD2; positivity
  refine ⟨7168*Cf*K*(mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))*(8*(A+1)), by positivity,
    max (max N₁ N₂) (max (max N₃ N₄) (max N₅ (max N₆ N₇))), ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ C₁ C₂ hC e he ω
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
  obtain ⟨he', hρ, hR, hτ, hb₀, heρ, hrho, hs, hspace⟩ := h₁ N (by omega) F.E.β hF.env.beta
  obtain ⟨hexp, hsmall⟩ := h₂ N (by omega)
  have hτpad : scTau N ≤ pad/2 := by
    unfold scTau powScale
    push_cast
    simpa only [neg_mul] using h₃ N (by omega)
  have hPF : F.P.Ok := hF.prof.symm ▸ hP
  have hlog₁ : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL₁ : 0 ≤ logScale N := zero_le_one.trans hlog₁
  have hRY := mkr_pow_le_scales N hN1
  have hprobe := h₅ N (by omega) hF.two
  have hsmall2 : 2*Cf*scTau N ≤ scBf N/4 := hprobe.2.2.2
  have hτ2 : Cf*scTau N^2 ≤ 1/8 := by
    have h2 := hprobe.2.1
    have hg : 0 ≤ (8748*max 0 (Bs 1)+364)/gz 1 N := by unfold gz; positivity
    nlinarith
  have hφ : LipschitzWith Lφ F.P.φ := by rw [hF.prof]; exact hφP
  have hχ : LipschitzWith Lχ F.P.χ := by rw [hF.prof]; exact hχP
  have hprob := (h₄ F N s (by omega) hF).2.1
  have hst := mkr_rest_times hcase
  have ha : F.α ≤ t₁ := le_trans hF.mem.1 hst.1
  have hcandE := mkr_cand_mono s Zh A ha hst.2 (M e).1 (M e).2 (hM.cand e)
  have hfast : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ := hcandE.2.1
  have hw : 0 < ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ := (half_pos hb₀).trans_le hfast
  have hSf0 : 0 ≤ ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d :=
    Finset.sum_nonneg fun d _ => mkr_rest_bpair_nonneg s Zh M e d
  have hSum : ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d ≤
      ∑ d ∈ C₂.erase e, bpair F s Zh M e d :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).1)
      (fun d _ _ => mkr_rest_bpair_nonneg s Zh M e d)
  obtain ⟨G, hGm, hG0, hGmass, hGpt⟩ := mkr_majorant s Zh M hM.matching ξ C₁ C₂ hC e t₁ t₂ hst.1 hst.2
    P Bs T pad Cf cf hF hPF hexp hsmall hs hspace hrho he' heρ hb₀ hfast hR hτ CU C₀ hCU hC₀ hUV
    Lφ Lχ hφ hχ hRY.1 hRY.2.1 hRY.2.2
  have : IsProbabilityMeasure (F.pairLaw s Zh M e) := by
    unfold Pred.pairLaw
    exact @MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (hprob _) (hprob _)
  have hsub : ∀ t ∈ Icc t₁ t₂ ∩ probeTimeSet (F:=F) s Zh (M e).1 (M e).2, t ∈ Icc s F.θ :=
    fun t ht => ⟨le_trans hst.1 ht.1.1, le_trans ht.1.2 hst.2⟩
  have hcond : ∀ U ∈ ({C₁, C₂} : Finset (Finset (Fin n))), ∀ t ∈ Icc s F.θ,
      (∫⁻ x, ENNReal.ofReal (G ((F.dz s (frozenArray Zh M ξ U ω e x) (M e).1 (M e).2 t).1))
        ∂(F.pairLaw s Zh M e)) ≤
        ENNReal.ofReal (K*(2/scRf N)^3 * (logScale N * (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * scRf N *
          ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d))) := by
    intro U _ t ht
    have ha0 : (0:ℝ) ≤ K*(2/scRf N)^3 := by positivity
    calc _ ≤ ENNReal.ofReal (K*(2/scRf N)^3) * ∫⁻ y, ENNReal.ofReal (G y) :=
          h₆ F N s (by omega) hF Zh n M hM.matching e inferInstance ξ U ω t ht
            (fun z => ENNReal.ofReal (G z)) hGm.ennreal_ofReal
      _ ≤ ENNReal.ofReal (K*(2/scRf N)^3) * ENNReal.ofReal (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N *
          scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d) :=
          mul_le_mul_of_nonneg_left hGmass bot_le
      _ = _ := by
          rw [← ENNReal.ofReal_mul ha0]
          congr 1
          ring
  have hpt : ∀ x : Pos × Pos,
      ENNReal.ofReal |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
        F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ≤
      ∫⁻ t in Icc t₁ t₂ ∩ probeTimeSet (F:=F) s Zh (M e).1 (M e).2,
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) *
          ENNReal.ofReal (G (restorePositionExt (F:=F) s Zh M ξ C₁ ω e (x,t)) +
            G (restorePositionExt (F:=F) s Zh M ξ C₂ ω e (x,t))) := by
    intro x
    refine (hGpt ω x).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_Icc.inter
      (probe_time_meas s Zh P Bs T pad Cf cf hF (M e).1 (M e).2))).mpr (ae_of_all _ fun t ht => ?_))
    simp only [restore_position_ext_eq s Zh M ξ C₁ ω e x t P Bs T pad Cf cf hF (hsub t ht),
      restore_position_ext_eq s Zh M ξ C₂ ω e x t P Bs T pad Cf cf hF (hsub t ht)]
  have hone := mkr_one_expectation s Zh M ξ C₁ C₂ ω e P Bs T pad Cf cf hF t₁ t₂ hst.1 hst.2 G hGm hG0
    _ hpt hcond
  have hN0 : 0 < N := by have := hF.two; omega
  have hmk : ∀ x : Pos × Pos, |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
      Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ≤
      |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
        F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| := by
    intro x
    have hf1 := hfac F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ C₁ e
      (Function.update ω e x)
    have hf2 := hfac F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ C₂ e
      (Function.update ω e x)
    rw [mkr_xmk_eq_mul s Zh E₁ E₂ (Icc t₁ t₂) M ξ C₁ _ e hf1.1,
      mkr_xmk_eq_mul s Zh E₁ E₂ (Icc t₁ t₂) M ξ C₂ _ e hf2.1]
    apply mkr_abs_xmk_le
    obtain ⟨hE1, hE2⟩ := mkr_case_unit hP hN0 hcase
    have m1 := mkr_mark_mem s (shift Zh (glue M ξ (Function.update ω e x))) hPF E₁ hE1 (M e).1 (M e).2
    have m2 := mkr_mark_mem s (shift Zh (glue M ξ (Function.update ω e x))) hPF E₂ hE2 (M e).1 (M e).2
    exact abs_le.mpr ⟨by linarith [m1.1, m1.2, m2.1, m2.2], by linarith [m1.1, m1.2, m2.1, m2.2]⟩
  have hvol := probe_time_bound s Zh P Bs T pad Cf cf hF (M e).1 (M e).2 hsmall2 hfast
  have hW' : (charge N*scRho N/scRf N^2)*(min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ /
      ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) ≤
      2*F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2 :=
    candidate_weight_ratio s Zh P Bs T pad Cf cf A hF hτpad hs (M e).1 (M e).2 hcandE
  have hpa := restore_price_algebra (charge N) Cf K (logScale N) (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))
    (scRf N) (scRho N) ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ (F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2)
    (∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d)
    hcf.le hK.le hL₁ hDm.le hSf0 hR hρ hw hW'
  have hJw := coarse_Jw_cap s Zh P Bs T pad Cf cf (A+1) hF hτpad hτ2 (by linarith) (M e).1 (M e).2
  have hc4 : 0 ≤ charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) :=
    mul_nonneg (by unfold charge; positivity) (mul_nonneg (mul_nonneg (by norm_num) hcf.le) (le_min zero_le_one hw.le))
  have hQ0 : 0 ≤ (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖))*
      (2*(K*(2/scRf N)^3*(logScale N*(mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*scRf N*
        ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d))))*(56*scRf N/‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) :=
    mul_nonneg (mul_nonneg hc4 (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hK.le (by positivity))
      (mul_nonneg hL₁ (mul_nonneg (mul_nonneg hDm.le hR.le) hSf0)))))
      (div_nonneg (mul_nonneg (by norm_num) hR.le) hw.le)
  have key : ∀ c b d : ℝ, 0 ≤ c → 0 ≤ b → 0 ≤ d →
      ENNReal.ofReal c * (2 * ENNReal.ofReal b) * ENNReal.ofReal d = ENNReal.ofReal (c*(2*b)*d) := by
    intro c b d hc hb hd
    rw [ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg (by norm_num) hb)), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hQ : ∫⁻ x, ENNReal.ofReal |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
      F.Xval s Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤
      ENNReal.ofReal ((charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖))*
      (2*(K*(2/scRf N)^3*(logScale N*(mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*scRf N*
        ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d))))*(56*scRf N/‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) := by
    refine hone.trans ?_
    rw [← key _ _ _ hc4 (mul_nonneg (mul_nonneg hK.le (by positivity))
      (mul_nonneg hL₁ (mul_nonneg (mul_nonneg hDm.le hR.le) hSf0)))
      (div_nonneg (mul_nonneg (by norm_num) hR.le) hw.le)]
    gcongr
  have hint := mkr_integral_le_of_lintegral (F.pairLaw s Zh M e)
    (fun x => |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e -
      Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₂ (Function.update ω e x) e|) (fun x => abs_nonneg _) _ hQ0
    ((lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hmk x))).trans hQ)
  refine hint.trans ?_
  have hX0 : 0 ≤ (scRf N/scRho N) * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d :=
    mul_nonneg (div_nonneg hR.le hρ.le) hSf0
  have step2 : F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2 * (scRf N/scRho N) *
      ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d ≤
      (8*(A+1)*jStar N) * (scRf N/scRho N) * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d := by
    have := mul_le_mul_of_nonneg_right hJw hX0
    linarith
  have hpos : 0 ≤ 7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*logScale N :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcf.le) hK.le) hDm.le) hL₁
  have hC'0 : 0 ≤ 7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcf.le) hK.le) hDm.le) (by linarith)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hJ0 : 0 ≤ jStar N * (scRf N/scRho N) := by
    unfold jStar
    exact mul_nonneg (div_nonneg (mul_nonneg hq hρ.le) (sq_nonneg _)) (div_nonneg hR.le hρ.le)
  calc _ ≤ (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))*logScale N*
        (F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2 * (scRf N/scRho N) *
          ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d) := hpa
    _ ≤ (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))*logScale N*
        ((8*(A+1)*jStar N) * (scRf N/scRho N) *
          ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d) :=
        mul_le_mul_of_nonneg_left step2 hpos
    _ = (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)))*logScale N ^ 1 *
        (jStar N * (scRf N/scRho N)) * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d := by
        ring
    _ ≤ (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)))*logScale N ^ 1 *
        (jStar N * (scRf N/scRho N)) * ∑ d ∈ C₂.erase e, bpair F s Zh M e d :=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg (mul_nonneg hC'0 (by rw [pow_one]; exact hL₁)) hJ0)
    _ = ∑ d ∈ C₂.erase e, (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)))*logScale N ^ 1 *
        (jStar N * (scRf N/scRho N) * bpair F s Zh M e d) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring

end ChaosF.S7
