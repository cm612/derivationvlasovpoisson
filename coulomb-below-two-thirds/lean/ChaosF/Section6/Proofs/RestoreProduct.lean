module
public import ChaosF.Section6.Proofs.RestoreStep
public import ChaosF.Section6.Proofs.RestoreProductMoment
public import ChaosF.Section6.Proofs.RestoreArrayPosition

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem restore_product_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ (ξ : Fin N → Pos) (κ : Fin n → ℕ) (S₁ : Finset (Fin n)),
        ∫ ω, ∏ e ∈ S₁, |F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e - F.Xval s Zh (Icc t₁ t₂) M ξ (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
          ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, C' * logScale N * F.price s A Zh M e d := by
  classical
  by_cases hcf : 0 < Cf
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hcf h.env.data.C_pos).elim⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,1,fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨N₁,h₁⟩ := cap_scales Cf
  obtain ⟨N₂,h₂⟩ := nc_small_scales Cf
  obtain ⟨N₃,h₃⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hpad)
  obtain ⟨_,_,N₄,h₄⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨N₅,h₅⟩ := probe_scales Cf 1 one_pos Bs
  obtain ⟨K,hK,N₆,h₆⟩ := restore_fixed_time_law P hP Bs T pad Cf cf
  obtain ⟨N₇,h₇⟩ := restore_guarded_integrands P hP Bs T pad Cf cf A hA C m
  obtain ⟨U,V,hU,hV,hUV⟩ := restore_uniform_fine_weight Bs
  let D := 3000*max 0 (Bs 1)+728
  let L := (Real.log 2)⁻¹+2
  let J := 16*Real.pi*(2+max 0 (Bs 0)) + 8*U*(256*Real.pi*L+16*Real.pi)+V
  have hD : 0 < D := by unfold D; positivity
  have hJ : 0 < J := by unfold J L; positivity
  refine ⟨7168*Cf*K*(J*D),by positivity,
    max (max N₁ N₂) (max (max N₃ N₄) (max N₅ (max N₆ N₇))),?_⟩
  intro F N s hN hF Zh S hS n M hM a b ha hab hb ξ κ S₁
  obtain ⟨he,hρ,hR,hτ,hb₀,heρ,hrho,hs,hspace⟩ := h₁ N (by omega) F.E.β hF.env.beta
  obtain ⟨hexp,hsmall⟩ := h₂ N (by omega)
  have hτpad : scTau N ≤ pad/2 := by
    unfold scTau powScale
    push_cast
    simpa only [neg_mul] using h₃ N (by omega)
  have hPF : F.P.Ok := hF.prof.symm ▸ hP
  let p : Fin n → Prop := fun e => e ∈ S₁
  let ι := {e : Fin n // p e}
  letI : Fintype ι := Subtype.fintype p
  let R := scRf N
  let ρ := scRho N
  let i (e : ι) := (M e).1
  let j (e : ι) := (M e).2
  let Q (e : ι) (v : Bool) : Finset (Fin n) :=
    if v then Finset.univ.filter fun d => κ d = κ e else {e.1}
  have hQ (e : ι) : Q e false ⊆ Q e true := by
    simp [Q]
  let w (e : ι) := ‖(F.rel s Zh (i e) (j e) F.α).2‖
  let BW (e : ι) := ∑ d ∈ (Q e true).erase e, restorePairRow (F:=F) s Zh M e d
  let δ (e : ι) := D*R*BW e
  let μ := Measure.pi (F.pairLaw s Zh M)
  let Jt (e : ι) := Icc a b ∩ probeTimeSet (F:=F) s Zh (i e) (j e)
  let X (e : ι) (ω : Fin n → Pos × Pos) :=
    |F.Xval s Zh (Icc a b) M ξ (Q e false) ω e - F.Xval s Zh (Icc a b) M ξ (Q e true) ω e|
  have hfast (e : ι) : scBf N/2 ≤ w e := (hM.cand e).2.1
  have hw (e : ι) : 0 < w e := (half_pos hb₀).trans_le (hfast e)
  have hBW (e : ι) : 0 ≤ BW e := by
    unfold BW
    apply Finset.sum_nonneg
    intro d _
    unfold restorePairRow
    exact add_nonneg (add_nonneg (add_nonneg (matching_Bw_nonneg ..) (matching_Bw_nonneg ..))
      (matching_Bw_nonneg ..)) (matching_Bw_nonneg ..)
  have hδ (e : ι) : 0 ≤ δ e := mul_nonneg (mul_nonneg hD.le hR.le) (hBW e)
  have hprob := (h₄ F N s (by omega) hF).2.1
  haveI : ∀ e, IsProbabilityMeasure (F.pairLaw s Zh M e) := fun e => by
    unfold Pred.pairLaw
    exact @MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (hprob _) (hprob _)
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  choose G hGm hG₀ hGp hGi using fun e : ι =>
    hUV F.E F.Kt N hF.env.cut he heρ hF.ok.smoothed (δ e) (hδ e)
  have hlog := restore_log_scale N hF.two F.E.β hF.env.beta
  have hlog₁ : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL₁ : 0 ≤ logScale N := zero_le_one.trans hlog₁
  have hmass (e : ι) : (∫⁻ x, ENNReal.ofReal (G e x)) ≤ ENNReal.ofReal (J*logScale N*δ e) := by
    refine (hGi e).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold J
    have hlog' : Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ L*logScale N := hlog
    have hA₀ : 0 ≤ 16*Real.pi*(2+max 0 (Bs 0)) := by positivity
    have hB₀ : 0 ≤ 8*U := by positivity
    have hδ₁ : δ e ≤ logScale N*δ e :=
      by simpa using mul_le_mul_of_nonneg_right hlog₁ (hδ e)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 256*Real.pi by positivity)) hB₀) (hδ e)
    nlinarith only [hh,mul_le_mul_of_nonneg_left hδ₁ hA₀,
      mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ 8*U*(16*Real.pi) by positivity),
      mul_le_mul_of_nonneg_left hδ₁ hV.le]
  let B (e : ι) := charge N*(4*Cf*min 1 (w e))
  let E (e : ι) := K*(2/R)^3*(J*logScale N*δ e)
  let U' (e : ι) (v : Bool) (x : (Fin n → Pos × Pos) × ℝ) :=
    ENNReal.ofReal (B e)*ENNReal.ofReal
      (G e (restoreArrayPosition (F:=F) s Zh M ξ (Q e v) e x))
  let P' (e : ι) := ∑ d ∈ (Q e true).erase e,
    (7168*Cf*K*(J*D))*logScale N*F.price s A Zh M e d
  have hB₀ (e : ι) : 0 ≤ B e := by unfold B charge; positivity
  have hE₀ (e : ι) : 0 ≤ E e := by
    have hde := hδ e
    unfold E
    positivity
  have hJt (e : ι) : MeasurableSet (Jt e) :=
    measurableSet_Icc.inter (probe_time_meas s Zh P Bs T pad Cf cf hF (i e) (j e))
  have htSub (e : ι) : Jt e ⊆ Icc s F.θ := fun _ ht => Icc_subset_Icc ha hb ht.1
  have hXm (e : ι) : Measurable (X e) := by
    have hm := (xval_measurable_proof P hP Bs T pad Cf cf F N s hF a b ha hab hb).2 Zh ξ n M
    exact ((hm (Q e false) e).sub (hm (Q e true) e)).abs
  have hUm (e : ι) (v : Bool) : Measurable (U' e v) :=
    measurable_const.mul ((hGm e).comp
      (restore_array_position_meas s Zh M ξ (Q e v) e P Bs T pad Cf cf hF)).ennreal_ofReal
  have hpoint (ω : Fin n → Pos × Pos) (e : ι) :
      ENNReal.ofReal (X e ω) ≤ ∫⁻ t in Jt e, (U' e false (ω,t)+U' e true (ω,t)) := by
    have hω : Function.update ω e (ω e) = ω := Function.update_eq_self e.1 ω
    have hg := h₇ (by omega : N₇ ≤ N) hF Zh S hS M hM (Icc a b) ξ
      (Q e false) (Q e true) (hQ e) e ω
    have hg' : let Z₁ := frozenArray Zh M ξ (Q e false) ω e (ω e)
      let Z₂ := frozenArray Zh M ξ (Q e true) ω e (ω e)
      F.mult s Z₁ (i e) (j e) = 1 ∧ F.mult s Z₂ (i e) (j e) = 1 ∧
        F.coef s Z₁ (i e) (j e) = F.coef s Z₂ (i e) (j e) := by
      simpa only [frozenArray,hω] using ⟨hg.1.1,hg.1.2,hg.2.1⟩
    have hh := restore_work_integral s Zh M ξ (Q e false) (Q e true) ω e (ω e)
      P Bs T pad Cf cf hF a b ha hb (G e) (hG₀ e) hg'
      (fun t ht => restore_pair_gate s Zh M hM.matching ξ (Q e false) (Q e true) (hQ e)
        ω e (ω e) P Bs T pad Cf cf hF hPF hexp hsmall hs hspace hrho he heρ hb₀
        (hfast e) t (Icc_subset_Icc ha hb ht) (G e) (hG₀ e) (hGp e) hR hτ)
    rw [hω] at hh
    refine hh.trans_eq ?_
    change ENNReal.ofReal (B e) * _ = _
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_restrict_iff' (hJt e)).mpr (ae_of_all _ fun t ht => ?_))
    simp only [U',restore_array_position_eq s Zh M ξ _ e ω t P Bs T pad Cf cf hF (htSub e ht),
      frozenArray,hω,ENNReal.ofReal_add (hG₀ e _) (hG₀ e _),mul_add]
  have htests (t : ι → ℝ) (ht : ∀ e, t e ∈ Jt e) (v : ι → Bool) :
      (∫⁻ ω, ∏ e, U' e (v e) (ω,t e) ∂μ) ≤
        ∏ e, ENNReal.ofReal (B e)*ENNReal.ofReal (E e) := by
    let A' (e : ι) (x : Pos) := ENNReal.ofReal (B e)*ENNReal.ofReal (G e x)
    have hA (e : ι) : Measurable (A' e) := measurable_const.mul (hGm e).ennreal_ofReal
    have hh := h₆ F N s (by omega) hF Zh n M hM.matching ξ p
      (fun e => Q e (v e)) t (fun e => htSub e (ht e)) A' hA
    have hEq : (∫⁻ ω, ∏ e, U' e (v e) (ω,t e) ∂μ) =
        ∫⁻ ω, ∏ e, A' e ((F.dz s (shift Zh (freeze M (Q e (v e)) e (glue M ξ ω)))
          (i e) (j e) (t e)).1) ∂μ := by
      apply lintegral_congr
      intro ω
      apply Finset.prod_congr rfl
      intro e _
      simp only [U',A',restore_array_position_eq s Zh M ξ _ e ω _ P Bs T pad Cf cf hF (htSub e (ht e)),i,j]
    rw [hEq]
    refine hh.trans (Finset.prod_le_prod fun e _ => ?_)
    unfold A'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hr (e : ι) : (0:ℝ) ≤ K*(2/R)^3 := by positivity
    have hE : ENNReal.ofReal (E e) =
        ENNReal.ofReal (K*(2/R)^3)*ENNReal.ofReal (J*logScale N*δ e) := by
      unfold E
      rw [ENNReal.ofReal_mul (hr e)]
    rw [hE,←mul_assoc, mul_comm (ENNReal.ofReal (K*(2/R)^3)) (ENNReal.ofReal (B e)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass e) (by positivity)) (by positivity)
  have hscalar (e : ι) : B e*(2*E e)*(56*R/w e) ≤ P' e := by
    let W := F.Jw s Zh (A+1) (F.hor N) (i e) (j e)
    have hW := candidate_weight_ratio s Zh P Bs T pad Cf cf A hF hτpad hs (i e) (j e) (hM.cand e)
    have hW' : (charge N*ρ/R^2)*(min 1 (w e)/w e) ≤ 2*W := hW
    have hp := restore_price_algebra (charge N) Cf K (J*logScale N) D R ρ (w e) W (BW e)
      hcf.le hK.le (mul_nonneg hJ.le hL₁) hD.le (hBW e) hR hρ (hw e) hW'
    refine (le_of_eq ?_).trans (hp.trans_eq ?_)
    · unfold B E δ
      ring
    · calc
        _ = ((7168*Cf*K*(J*D))*logScale N*(W*(R/ρ)))*BW e := by ring
        _ = _ := by
          unfold BW P'
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          change _ = (7168*Cf*K*(J*D))*logScale N*(W*(R/ρ)*restorePairRow (F:=F) s Zh M e d)
          ring
  have hBE (e : ι) : 0 ≤ B e*(2*E e) :=
    mul_nonneg (hB₀ e) (mul_nonneg (by norm_num) (hE₀ e))
  have hP' (e : ι) : 0 ≤ P' e := by
    have hw₀ := hw e
    exact (mul_nonneg (hBE e) (show 0 ≤ 56*R/w e by positivity)).trans (hscalar e)
  have hprice (e : ι) : (2*(ENNReal.ofReal (B e)*ENNReal.ofReal (E e)))*volume (Jt e) ≤ ENNReal.ofReal (P' e) := by
    have hvisit := probe_time_bound s Zh P Bs T pad Cf cf hF (i e) (j e)
      (h₅ N (by omega) hF.two).2.2.2 (hfast e)
    have hv := (measure_mono (show Jt e ⊆ probeTimeSet (F:=F) s Zh (i e) (j e) from inter_subset_right)).trans hvisit
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    refine (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal (hscalar e))
    rw [ENNReal.ofReal_mul (hBE e),
      ENNReal.ofReal_mul (hB₀ e), ENNReal.ofReal_mul (show 0 ≤ (2:ℝ) by norm_num)]
    norm_num [w,R] <;> ring
  have h := restore_product_moment μ Jt hJt X hXm (fun _ _ => abs_nonneg _) U' hUm
    (fun e => ENNReal.ofReal (B e)*ENNReal.ofReal (E e)) P' hP' hpoint htests hprice
  simp_rw [Finset.prod_subtype S₁ (p := p) (fun _ => Iff.rfl)]
  exact h

end ChaosF.S6
