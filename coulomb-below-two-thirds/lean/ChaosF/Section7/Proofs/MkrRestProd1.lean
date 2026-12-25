module

public import ChaosF.Section7.Proofs.MkrRestStep
public import ChaosF.Section6.Proofs.RestoreProductTonelli
public import ChaosF.Section6.Proofs.RestoreProductChoices
public import ChaosF.Section6.Proofs.RestoreFixedTimeLaw
public import ChaosF.Section6.Proofs.RestoreArrayPosition
public import ChaosF.Section6.Proofs.RestoreVolumeDensity
public import ChaosF.Section7.Proofs.MkrRestore

/-! # Part F, marker block: the product of the changes of class (MkrRestProd1)

* `mkr_product_moment`: `restore_product_moment` as a lower integral (no measurability of the
  integrands is needed, the marked integrands need not be measurable).
* `mkr_xmk_abs_le`: `|Xmk C₁ - Xmk C₂| ≤ |Xval C₁ - Xval C₂|` at one array.
* `mkr_product_proof`: the second clause of `marker_restore`.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace
open S6

theorem mkr_product_moment {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (f : ι → Ω → ℝ) (hf₀ : ∀ i x, 0 ≤ f i x)
    (G : ι → Bool → Ω × ℝ → ℝ≥0∞) (hG : ∀ i b, Measurable (G i b))
    (B : ι → ℝ≥0∞) (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hf : ∀ x i, ENNReal.ofReal (f i x) ≤ ∫⁻ t in J i, (G i false (x,t)+G i true (x,t)))
    (hB : ∀ (t : ι → ℝ), (∀ i, t i ∈ J i) → ∀ b : ι → Bool,
      (∫⁻ x, ∏ i, G i (b i) (x,t i) ∂μ) ≤ ∏ i, B i)
    (htime : ∀ i, (2*B i)*volume (J i) ≤ ENNReal.ofReal (D i)) :
    (∫⁻ x, ∏ i, ENNReal.ofReal (f i x) ∂μ) ≤ ∏ i, ENNReal.ofReal (D i) := by
  classical
  refine (restore_product_tonelli μ J hJ (fun i x => ENNReal.ofReal (f i x))
    (fun i z => G i false z + G i true z) (fun i => (hG i false).add (hG i true))
    (fun i => 2*B i) hf ?_).trans (Finset.prod_le_prod fun i _ => htime i)
  intro t ht
  exact restore_product_choices μ (fun i b x => G i b (x,t i))
    (fun i b => (hG i b).comp (measurable_id.prodMk measurable_const)) B (hB t ht)

/-- The change of the marked work at one array: the common marks of the classes, `|m| ≤ 1`. -/
theorem mkr_xmk_abs_le {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (E₁ E₂ : ℝ → ℝ)
    (J : Set ℝ) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (hPF : F.P.Ok) (hE1 : ∀ t, E₁ t ∈ Icc (0:ℝ) 1)
    (hE2 : ∀ t, E₂ t ∈ Icc (0:ℝ) 1)
    (h1 : ∀ E ∈ ({E₁, E₂} : Set (ℝ → ℝ)),
      F.mark s (shift Zh (freeze M C₁ e (glue M ξ ω))) E (M e).1 (M e).2 =
        F.mark s (shift Zh (glue M ξ ω)) E (M e).1 (M e).2)
    (h2 : ∀ E ∈ ({E₁, E₂} : Set (ℝ → ℝ)),
      F.mark s (shift Zh (freeze M C₂ e (glue M ξ ω))) E (M e).1 (M e).2 =
        F.mark s (shift Zh (glue M ξ ω)) E (M e).1 (M e).2) :
    |Xmk F s E₁ E₂ Zh J M ξ C₁ ω e - Xmk F s E₁ E₂ Zh J M ξ C₂ ω e| ≤
      |F.Xval s Zh J M ξ C₁ ω e - F.Xval s Zh J M ξ C₂ ω e| := by
  rw [mkr_xmk_eq_mul s Zh E₁ E₂ J M ξ C₁ ω e h1, mkr_xmk_eq_mul s Zh E₁ E₂ J M ξ C₂ ω e h2]
  apply mkr_abs_xmk_le
  have m1 := mkr_mark_mem s (shift Zh (glue M ξ ω)) hPF E₁ hE1 (M e).1 (M e).2
  have m2 := mkr_mark_mem s (shift Zh (glue M ξ ω)) hPF E₂ hE2 (M e).1 (M e).2
  exact abs_le.mpr ⟨by linarith [m1.1, m1.2, m2.1, m2.2], by linarith [m1.1, m1.2, m2.1, m2.2]⟩

set_option maxHeartbeats 800000 in
/-- The second clause of `marker_restore`: the product of the changes of class of the marked work. -/
theorem mkr_product_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
      ∀ (ξ : Fin N → Pos) (κ : Fin n → ℕ) (S₁ : Finset (Fin n)),
        ∫ ω, ∏ e ∈ S₁, |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} ω e -
            Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Finset.univ.filter fun d => κ d = κ e) ω e|
          ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e,
            C' * logScale N ^ 1 * (jStar N * (scRf N / scRho N) * bpair F s Zh M e d) := by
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
  obtain ⟨K,hK,N₆,h₆⟩ := restore_fixed_time_law P hP Bs T pad Cf cf
  obtain ⟨CU,C₀,hCU,hC₀,hUV⟩ := restore_uniform_fine_weight Bs
  obtain ⟨C₃,hC₃,m₃,N₇,hfac⟩ := marker_factor_proof P Bs T pad Cf cf hP A hA C m
  obtain ⟨Lφ, hφP⟩ := mkr_phi_lipschitz P hP
  obtain ⟨Lχ, hχP⟩ := mkr_chi_lipschitz P hP
  have hDm : 0 < mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) := by unfold mkrD2; positivity
  refine ⟨7168*Cf*K*(mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))*(8*(A+1)), by positivity,
    max (max N₁ N₂) (max (max N₃ N₄) (max N₅ (max N₆ N₇))), ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ κ S₁
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
  have hN0 : 0 < N := by have := hF.two; omega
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
  have hunit := mkr_case_unit hP hN0 hcase
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hI : ∀ e : Fin n, IsProbabilityMeasure (F.pairLaw s Zh M e) := fun e => by
    unfold Pred.pairLaw
    exact @MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (hprob _) (hprob _)
  haveI : ∀ e : Fin n, IsProbabilityMeasure (F.pairLaw s Zh M e) := hI
  haveI : IsProbabilityMeasure (Measure.pi (F.pairLaw s Zh M)) := by infer_instance
  let p : Fin n → Prop := fun e => e ∈ S₁
  let ι := {e : Fin n // p e}
  letI : Fintype ι := Subtype.fintype p
  let R := scRf N
  let ρ := scRho N
  let Q (e : ι) (v : Bool) : Finset (Fin n) :=
    if v then Finset.univ.filter fun d => κ d = κ e.1 else {e.1}
  have hQ (e : ι) : Q e false ⊆ Q e true := by simp [Q]
  let wt (e : ι) := ‖(F.rel s Zh (M e.1).1 (M e.1).2 F.α).2‖
  have hcand (e : ι) : F.Cand s Zh A (Icc F.α F.θ) (M e.1).1 (M e.1).2 :=
    mkr_cand_mono s Zh A ha hst.2 (M e.1).1 (M e.1).2 (hM.cand e.1)
  have hfast (e : ι) : scBf N/2 ≤ wt e := (hcand e).2.1
  have hw (e : ι) : 0 < wt e := (half_pos hb₀).trans_le (hfast e)
  let Sg (e : ι) := ∑ d ∈ (Q e true).erase e.1, bpair F s Zh M e.1 d
  have hSg0 (e : ι) : 0 ≤ Sg e := Finset.sum_nonneg fun d _ => mkr_rest_bpair_nonneg s Zh M e.1 d
  have hSub (e : ι) : ∑ d ∈ ((Q e true).erase e.1).filter (fun d => d ∉ Q e false), bpair F s Zh M e.1 d ≤
      Sg e := Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.mp hd).1)
        (fun d _ _ => mkr_rest_bpair_nonneg s Zh M e.1 d)
  choose G hGm hG₀ hGmass hGpt using fun e : ι => mkr_majorant s Zh M hM.matching ξ (Q e false) (Q e true)
    (hQ e) e.1 t₁ t₂ hst.1 hst.2 P Bs T pad Cf cf hF hPF hexp hsmall hs hspace hrho he' heρ hb₀
    (hfast e) hR hτ CU C₀ hCU hC₀ hUV Lφ Lχ hφ hχ hRY.1 hRY.2.1 hRY.2.2
  have hmass (e : ι) : (∫⁻ x, ENNReal.ofReal (G e x)) ≤
      ENNReal.ofReal (logScale N * (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * scRf N * Sg e)) := by
    refine (hGmass e).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_left (hSub e) (mul_nonneg (mul_nonneg hDm.le hR.le) hL₁)
    linarith
  let B (e : ι) := charge N*(4*Cf*min 1 (wt e))
  let M' (e : ι) := logScale N * (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * scRf N * Sg e)
  let E (e : ι) := K*(2/scRf N)^3 * M' e
  let Jt (e : ι) := Icc t₁ t₂ ∩ probeTimeSet (F:=F) s Zh (M e.1).1 (M e.1).2
  let U' (e : ι) (v : Bool) (x : (Fin n → Pos × Pos) × ℝ) :=
    ENNReal.ofReal (B e) * ENNReal.ofReal (G e (restoreArrayPosition (F:=F) s Zh M ξ (Q e v) e.1 x))
  let P' (e : ι) := ∑ d ∈ (Q e true).erase e.1, 7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)) *
    logScale N ^ 1 * (jStar N * (scRf N / scRho N) * bpair F s Zh M e.1 d)
  have hB₀ (e : ι) : 0 ≤ B e := mul_nonneg hq (mul_nonneg (mul_nonneg (by norm_num) hcf.le) (le_min zero_le_one (hw e).le))
  have hM₀ (e : ι) : 0 ≤ M' e := mul_nonneg hL₁ (mul_nonneg (mul_nonneg hDm.le hR.le) (hSg0 e))
  have hE₀ (e : ι) : 0 ≤ E e := mul_nonneg (mul_nonneg hK.le (by positivity)) (hM₀ e)
  have hJt (e : ι) : MeasurableSet (Jt e) :=
    measurableSet_Icc.inter (probe_time_meas s Zh P Bs T pad Cf cf hF (M e.1).1 (M e.1).2)
  have htSub (e : ι) {t : ℝ} (ht : t ∈ Jt e) : t ∈ Icc s F.θ := ⟨le_trans hst.1 ht.1.1, le_trans ht.1.2 hst.2⟩
  have hUm (e : ι) (v : Bool) : Measurable (U' e v) :=
    measurable_const.mul ((hGm e).comp
      (restore_array_position_meas s Zh M ξ (Q e v) e.1 P Bs T pad Cf cf hF)).ennreal_ofReal
  have hpoint (ω : Fin n → Pos × Pos) (e : ι) :
      ENNReal.ofReal |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e false) ω e.1 -
        Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e true) ω e.1| ≤
        ∫⁻ t in Jt e, (U' e false (ω,t) + U' e true (ω,t)) := by
    have hω : Function.update ω e.1 (ω e.1) = ω := Function.update_eq_self e.1 ω
    have hmk := mkr_xmk_abs_le (F:=F) s Zh E₁ E₂ (Icc t₁ t₂) M ξ (Q e false) (Q e true) ω e.1 hPF
      hunit.1 hunit.2
      (hfac F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ (Q e false) e.1 ω).1
      (hfac F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ (Q e true) e.1 ω).1
    have hh := hGpt e ω (ω e.1)
    rw [hω] at hh
    refine (ENNReal.ofReal_le_ofReal hmk).trans (hh.trans_eq ?_)
    change ENNReal.ofReal (B e) * _ = _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_restrict_iff' (hJt e)).mpr (ae_of_all _ fun t ht => ?_))
    simp only [U', restore_array_position_eq s Zh M ξ _ e.1 ω t P Bs T pad Cf cf hF (htSub e ht),
      frozenArray, hω, ENNReal.ofReal_add (hG₀ e _) (hG₀ e _), mul_add]
  have htests (t : ι → ℝ) (ht : ∀ e, t e ∈ Jt e) (v : ι → Bool) :
      (∫⁻ ω, ∏ e, U' e (v e) (ω, t e) ∂(Measure.pi (F.pairLaw s Zh M))) ≤
        ∏ e, ENNReal.ofReal (B e) * ENNReal.ofReal (E e) := by
    let A' (e : ι) (x : Pos) := ENNReal.ofReal (B e) * ENNReal.ofReal (G e x)
    have hA (e : ι) : Measurable (A' e) := measurable_const.mul (hGm e).ennreal_ofReal
    have hh := h₆ F N s (by omega) hF Zh n M hM.matching ξ p (fun e => Q e (v e)) t
      (fun e => htSub e (ht e)) A' hA
    have hEq : (∫⁻ ω, ∏ e, U' e (v e) (ω, t e) ∂(Measure.pi (F.pairLaw s Zh M))) =
        ∫⁻ ω, ∏ e, A' e ((F.dz s (shift Zh (freeze M (Q e (v e)) e.1 (glue M ξ ω)))
          (M e.1).1 (M e.1).2 (t e)).1) ∂(Measure.pi (F.pairLaw s Zh M)) := by
      apply lintegral_congr
      intro ω
      apply Finset.prod_congr rfl
      intro e _
      simp only [U', A', restore_array_position_eq s Zh M ξ _ e.1 ω _ P Bs T pad Cf cf hF (htSub e (ht e))]
    rw [hEq]
    refine hh.trans (Finset.prod_le_prod fun e _ => ?_)
    have hE : ENNReal.ofReal (E e) = ENNReal.ofReal (K*(2/scRf N)^3) * ENNReal.ofReal (M' e) :=
      ENNReal.ofReal_mul (by positivity)
    unfold A'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass e) bot_le) bot_le).trans
      (le_of_eq ?_)
    rw [hE]
    ring
  have hscalar (e : ι) : B e * (2 * E e) * (56 * scRf N / wt e) ≤ P' e := by
    have hW := candidate_weight_ratio s Zh P Bs T pad Cf cf A hF hτpad hs (M e.1).1 (M e.1).2 (hcand e)
    have hW' : (charge N*scRho N/scRf N^2)*(min 1 (wt e)/wt e) ≤
        2*F.Jw s Zh (A+1) (F.hor N) (M e.1).1 (M e.1).2 := hW
    have hJw := coarse_Jw_cap s Zh P Bs T pad Cf cf (A+1) hF hτpad hτ2 (by linarith) (M e.1).1 (M e.1).2
    have hp := restore_price_algebra (charge N) Cf K (logScale N) (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))
      (scRf N) (scRho N) (wt e) (F.Jw s Zh (A+1) (F.hor N) (M e.1).1 (M e.1).2) (Sg e)
      hcf.le hK.le hL₁ hDm.le (hSg0 e) hR hρ (hw e) hW'
    refine (le_of_eq ?_).trans (hp.trans ?_)
    · simp only [B, E, M', wt]
    · have hX : 0 ≤ (scRf N/scRho N) := div_nonneg hR.le hρ.le
      have hpos : 0 ≤ 7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*logScale N := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcf.le) hK.le) hDm.le) hL₁
      have hJ0 : 0 ≤ jStar N * (scRf N/scRho N) := by
        unfold jStar
        exact mul_nonneg (div_nonneg (mul_nonneg hq hρ.le) (sq_nonneg _)) hX
      calc _ ≤ (7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ))*logScale N *
            ((8*(A+1)*jStar N) * (scRf N/scRho N) * Sg e) := by
            apply mul_le_mul_of_nonneg_left _ hpos
            have := mul_le_mul_of_nonneg_right hJw (mul_nonneg hX (hSg0 e))
            linarith
        _ = ∑ d ∈ (Q e true).erase e.1, 7168*Cf*K*mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ)*(8*(A+1)) *
            logScale N ^ 1 * (jStar N * (scRf N / scRho N) * bpair F s Zh M e.1 d) := by
            simp only [Sg, pow_one, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
  have hBE (e : ι) : 0 ≤ B e * (2 * E e) := mul_nonneg (hB₀ e) (mul_nonneg (by norm_num) (hE₀ e))
  have hP' (e : ι) : 0 ≤ P' e :=
    (mul_nonneg (hBE e) (div_nonneg (mul_nonneg (by norm_num) hR.le) (hw e).le)).trans (hscalar e)
  have hprice (e : ι) : (2*(ENNReal.ofReal (B e)*ENNReal.ofReal (E e)))*volume (Jt e) ≤
      ENNReal.ofReal (P' e) := by
    have hvisit := probe_time_bound s Zh P Bs T pad Cf cf hF (M e.1).1 (M e.1).2 hsmall2 (hfast e)
    have hv := (measure_mono (show Jt e ⊆ probeTimeSet (F:=F) s Zh (M e.1).1 (M e.1).2 from
      inter_subset_right)).trans hvisit
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    refine (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal (hscalar e))
    rw [ENNReal.ofReal_mul (hBE e), ENNReal.ofReal_mul (hB₀ e),
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    simp only [wt]
    ring
  have hlin := mkr_product_moment (Measure.pi (F.pairLaw s Zh M)) Jt hJt
    (fun e ω => |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e false) ω e.1 -
      Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e true) ω e.1|)
    (fun e ω => abs_nonneg _) U' hUm (fun e => ENNReal.ofReal (B e) * ENNReal.ofReal (E e)) P' hP'
    (fun ω e => hpoint ω e) htests hprice
  have hfin := mkr_integral_le_of_lintegral (Measure.pi (F.pairLaw s Zh M))
    (fun ω => ∏ e : ι, |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e false) ω e.1 -
      Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ (Q e true) ω e.1|)
    (fun ω => Finset.prod_nonneg fun e _ => abs_nonneg _) (∏ e : ι, P' e)
    (Finset.prod_nonneg fun e _ => hP' e) (by
      simp_rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => abs_nonneg _)]
      rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => hP' e)]
      exact hlin)
  simp_rw [Finset.prod_subtype S₁ (p := p) (fun _ => Iff.rfl)]
  exact hfin

end ChaosF.S7
