module

public import ChaosF.Section7.Proofs.MkrMeanCond
public import ChaosF.Section7.Proofs.MkrMeanTime
public import ChaosF.Section6.Proofs.CoarseJcap

/-! The conditional mean of the signed marker variable. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)

/-- The facts on the two profiles and the times used for the mean. -/
theorem mkr_case_window {F : Pred} {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (P : Prof) (hP : P.Ok) (hs : s ∈ Icc F.α F.θ)
    {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ} (hc : MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    (∀ u, E₁ u ∈ Icc (0:ℝ) 1) ∧ (∀ u, E₂ u ∈ Icc (0:ℝ) 1) ∧
    (∀ u, E₁ u ≠ 0 → |u - s| ≤ 4 * h') ∧ (∀ u, E₂ u ≠ 0 → |u - s| ≤ 4 * h') ∧
    s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ F.θ ∧ 0 ≤ h' := by
  have hpos : ∀ a : ℤ, 0 < powScale a N := fun a => mkr_pow_pos a N hN
  have hH : 0 < hMark N := mul_pos (hpos _) (hpos _)
  have hsch : sch1 N ≤ hMark N := by
    refine le_mul_of_one_le_left (hpos (-219583)).le ?_
    unfold powScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num [eta])
  have hout : ∀ b u, outMark P N b u ∈ Icc (0:ℝ) 1 := fun b u => ⟨(hP.φm.2.1 _).1, (hP.φm.2.1 _).2⟩
  have houtw : ∀ b u, outMark P N b u ≠ 0 → |u - b| ≤ 2 * hMark N := by
    intro b u hu
    by_contra hcon
    refine hu (hP.φm.2.2.2 _ ?_)
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    exact (not_le.mp hcon).le
  have hin : ∀ a b u, inMark a b u ∈ Icc (0:ℝ) 1 := by
    intro a b u
    unfold inMark
    split_ifs <;> simp
  have hinw : ∀ a b u, inMark a b u ≠ 0 → a ≤ u ∧ u ≤ b := by
    intro a b u hu
    unfold inMark at hu
    split_ifs at hu with h
    · exact h
    · exact (hu rfl).elim
  have hz : ∀ u : ℝ, (fun _ : ℝ => (0:ℝ)) u ∈ Icc (0:ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hout0 : ∀ u, outMark P N s u ≠ 0 → |u - s| ≤ 4 * hMark N := fun u hu =>
    (houtw s u hu).trans (by linarith only [hH])
  have hH0 : 0 < scH N := hpos _
  have hinl : ∀ a, s - a ≤ scH N → ∀ u, inMark a s u ≠ 0 → |u - s| ≤ 4 * scH N := by
    intro a ha u hu
    have h1 := hinw _ _ _ hu
    rw [abs_le]
    exact ⟨by linarith only [h1.1, ha, hH0], by linarith only [h1.2, hH0]⟩
  have hinr : ∀ b, b - s ≤ scH N → ∀ u, inMark s b u ≠ 0 → |u - s| ≤ 4 * scH N := by
    intro b hb u hu
    have h1 := hinw _ _ _ hu
    rw [abs_le]
    exact ⟨by linarith only [h1.1, hH0], by linarith only [h1.2, hb, hH0]⟩
  cases hc with
  | outerSuffix b₁ h1 h2 h3 =>
    refine ⟨hout _, hout _, hout0, fun u hu => ?_, h1, h2, le_rfl, hH.le⟩
    have h4 := houtw _ _ hu
    have h5 := abs_sub_le u t₁ s
    rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ t₁ - s)] at h5
    linarith only [h4, h5, h3, hsch, hH]
  | outerStep b₁ h1 h2 h3 =>
    exact ⟨hout _, hz, hout0, fun u hu => (hu rfl).elim, le_rfl, h1, h2, hH.le⟩
  | outerStart => exact ⟨hout _, hz, hout0, fun u hu => (hu rfl).elim, le_rfl, hs.2, le_rfl, hH.le⟩
  | innerSuffix a₁ b₁ T' _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hE : (∀ u, E₁ u ∈ Icc (0:ℝ) 1) ∧ ∀ u, E₁ u ≠ 0 → |u - s| ≤ 4 * scH N := by
      rcases h8 with rfl | rfl
      · exact ⟨hin _ _, hinl _ h2⟩
      · exact ⟨hz, fun u hu => (hu rfl).elim⟩
    exact ⟨hE.1, hin _ _, hE.2, hinr _ h4, h3, h5, h6, hH0.le⟩
  | innerStep a₁ b₁ _ h1 h2 h3 h4 h5 h6 =>
    have hE : (∀ u, E₁ u ∈ Icc (0:ℝ) 1) ∧ ∀ u, E₁ u ≠ 0 → |u - s| ≤ 4 * scH N := by
      rcases h6 with rfl | rfl
      · exact ⟨hin _ _, hinl _ h2⟩
      · exact ⟨hz, fun u hu => (hu rfl).elim⟩
    exact ⟨hE.1, hz, hE.2, fun u hu => (hu rfl).elim, le_rfl, h3, h4, hH0.le⟩

theorem marker_mean_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
          |∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw s Zh M e)| ≤ C' * logScale N ^ m' * (jStar N * (gz 16 N * (scRho N / scRf N) ^ 8 + scRf N / scBf N + h' ^ 2)) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 1, 1, fun F N s _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1, one_pos, 1, 1, fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨K, hK, m', Nk, hcond⟩ := mkr_cond P hP Bs T pad Cf cf A hA C m hCf.le hpad
  obtain ⟨D, hD, Nd, hDens⟩ := offset_density_proof P hP Bs T pad Cf cf
  set c₀ := min (pad / 2) (1 / (8 * (Cf + 1))) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  obtain ⟨Ns, hsc⟩ := mkr_scales Cf 0 c₀ hCf.le le_rfl hc₀0
  obtain ⟨Nc, hcap⟩ := cap_scales Cf
  have hA1 : 0 < A + 1 := by linarith only [hA]
  refine ⟨256 * K * (A + 1), mul_pos (mul_pos (by norm_num) hK) hA1, m', max Nk (max Nd (max Ns Nc)), ?_⟩
  intro F N s hN h E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hmm ξ Q e heQ om
  simp only [max_le_iff] at hN
  obtain ⟨hNk, hNd, hNs, hNc⟩ := hN
  have hN2 : 2 ≤ N := h.two
  obtain ⟨hs, hτ, _, _, _, _, hτc, _, hb1⟩ := hsc N hNs hN2
  obtain ⟨he, hρ, hr, _, hbf, heρ, _, _, _⟩ := hcap N hNc F.E.β h.env.beta
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hE₁, hE₂, hw₁, hw₂, h1, h2, h3, hh'⟩ := mkr_case_window (F := F) hN1 P hP h.mem hcase
  have hPF : F.P.Ok := h.prof.symm ▸ hP
  have hτpad : scTau N ≤ pad / 2 := hτc.trans (min_le_left _ _)
  have hCfτ : Cf * scTau N ^ 2 ≤ 1 / 8 := by
    have h4 : scTau N ≤ 1 / (8 * (Cf + 1)) := hτc.trans (min_le_right _ _)
    have h5 := (le_div_iff₀ (by positivity : (0:ℝ) < 8 * (Cf + 1))).mp h4
    have h6 : scTau N ^ 2 ≤ scTau N := by
      rw [pow_two]
      exact mul_le_of_le_one_right hτ.le hs.τ1
    have h7 := mul_le_mul_of_nonneg_left h6 hCf.le
    linarith only [h5, h7, hτ]
  set i := (M e).1 with hid
  set j := (M e).2 with hjd
  have hi := (hmm.mem e).1
  have hj := (hmm.mem e).2
  have hcand := hmm.cand e
  have hij : i ≠ j := hcand.1
  have hfast := hcand.2.1
  have hswin : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith only [h.env.data.pad_pos, h.ok.start, h.mem.1], by linarith only [h.env.data.pad_pos, h.ok.stop, h.mem.2]⟩
  have hwindow : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun u hu' =>
    ⟨by linarith only [h.env.data.pad_pos, h.ok.start, hu'.1], by linarith only [h.env.data.pad_pos, h.ok.stop, hu'.2]⟩
  have hDens' := hDens F N s hNd h
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hDens'.2.1 _
  haveI : IsProbabilityMeasure (F.offLaw N s (Zh j)) := hDens'.2.1 _
  set X : Pos × Pos → Config N := frozenArray Zh M ξ Q om e with hXd
  have hXm : Measurable X := frozen_array_measurable Zh M ξ Q om e
  set W : (ℝ → ℝ) → Pos × Pos → ℝ := fun E x => F.mult s (X x) i j * F.mark s (X x) E i j with hWd
  have hWm : ∀ E : ℝ → ℝ, (∀ u, E u ∈ Icc (0:ℝ) 1) → Measurable (W E) := fun E hE =>
    ((xv_mult_meas s i j P Bs T pad Cf cf h hPF).comp hXm).mul
      ((marker_measurable F h.env hPF hswin hwindow E hE i j).comp hXm)
  have hW01 : ∀ E : ℝ → ℝ, (∀ u, E u ∈ Icc (0:ℝ) 1) → ∀ x, 0 ≤ W E x ∧ W E x ≤ 1 := fun E hE x =>
    mul_unit_bounds (mkr_mult_mem_aux (F := F) s (X x) hPF i j) (mkr_mark_mem_aux (F := F) s (X x) hPF E hE i j)
  set V : Pos × Pos → ℝ := fun x => W E₁ x - W E₂ x with hVd
  have hVm : Measurable V := (hWm E₁ hE₁).sub (hWm E₂ hE₂)
  have hV : ∀ x, |V x| ≤ 1 := fun x => by
    have a := hW01 E₁ hE₁ x
    have b := hW01 E₂ hE₂ x
    rw [abs_le]
    exact ⟨by simp only [hVd]; linarith only [a.1, b.2], by simp only [hVd]; linarith only [a.2, b.1]⟩
  set Er := (scRho N / scRf N) ^ 8 + scRf N + scRf N / scBf N + (4 * h') ^ 2 with hEr
  set Bc := K * logScale N ^ m' * scRho N * scRf N ^ (-(3:ℝ)) * Er with hBc
  have hlog : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    refine Real.log_nonneg ?_
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith only [this]
  have hρR : 0 ≤ (scRho N / scRf N) ^ 8 := pow_nonneg (div_nonneg hρ.le hr.le) _
  have hRb : 0 ≤ scRf N / scBf N := div_nonneg hr.le hbf.le
  have hEr0 : 0 ≤ Er := add_nonneg (add_nonneg (add_nonneg hρR hr.le) hRb) (sq_nonneg _)
  have hBc0 : 0 ≤ Bc := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK.le (pow_nonneg hlog _)) hρ.le)
    (Real.rpow_nonneg hr.le _)) hEr0
  have hcondW : ∀ t ∈ Icc t₁ t₂, ∀ y,
      |∫ x, V (x,y) * frozenMeanIntegrand (F := F) s Zh M ξ Q om e ((x,y),t) ∂(F.offLaw N s (Zh i))| ≤
        (2 * Bc) * (if ‖(F.rel s Zh i j t).1‖ ≤ (A+1) * scRf N then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0) := by
    intro t ht y
    have htt : t ∈ Icc s F.θ := ⟨h1.trans ht.1, ht.2.trans h3⟩
    have htT : t ∈ Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans htt.1), htt.2.trans h.ok.stop⟩
    set G := fun x => frozenMeanIntegrand (F := F) s Zh M ξ Q om e ((x,y),t) with hG
    have hGm : Measurable G := (frozen_mean_integrand_meas s Zh M ξ Q om e P Bs T pad Cf cf h hPF he).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    set cap := (2 + max 0 (Bs 0)) * (F.E.ε N ^ 2)⁻¹ * (2 * Cf) with hcapd
    have hGb : ∀ x, ‖G x‖ ≤ cap := by
      intro x
      simp only [hG]
      rw [frozen_mean_integrand_eq s Zh M ξ Q om e (x,y) t P Bs T pad Cf cf h htt]
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · refine (frozen_fine_norm F Bs h.env.cut h.ok.smoothed he heρ _).trans ?_
        split_ifs
        · refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos he _) ?_) (by positivity)
          exact pow_le_pow_left₀ he.le (le_max_left _ _) _
        · rw [mul_zero]; positivity
      · exact frozen_coef_uniform s (frozenArray Zh M ξ Q om e (x,y)) P Bs T pad Cf cf h hPF i j t htt
    have hint : ∀ E : ℝ → ℝ, (∀ u, E u ∈ Icc (0:ℝ) 1) →
        Integrable (fun x => W E (x,y) * G x) (F.offLaw N s (Zh i)) := by
      intro E hE
      refine (integrable_const cap).mono' (((hWm E hE).comp (measurable_id.prodMk measurable_const)).mul
        hGm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hW01 E hE (x,y)).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW01 E hE (x,y)).2).trans (hGb x)
    have hb : ∀ E : ℝ → ℝ, (∀ u, E u ∈ Icc (0:ℝ) 1) → (∀ u, E u ≠ 0 → |u - s| ≤ 4 * h') →
        |∫ x, W E (x,y) * G x ∂(F.offLaw N s (Zh i))| ≤
          (if ‖(F.rel s Zh i j t).1‖ ≤ (A+1) * scRf N then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0) * Bc :=
      fun E hE hw => hcond F N s hNk h Zh S hS n M hmm.matching e hi hj hij hfast ξ Q om y t htt E hE (4 * h')
        (mul_nonneg (by norm_num) hh') (fun u _ => hw u)
    have he2 : (fun x => V (x,y) * G x) = fun x => W E₁ (x,y) * G x - W E₂ (x,y) * G x := by
      funext x; simp only [hVd]; ring
    change |∫ x, V (x,y) * G x ∂(F.offLaw N s (Zh i))| ≤ _
    rw [he2, integral_sub (hint E₁ hE₁) (hint E₂ hE₂)]
    refine (abs_sub _ _).trans ((add_le_add (hb E₁ hE₁ hw₁) (hb E₂ hE₂ hw₂)).trans_eq (by ring))
  have htime := mkr_time_finish (F := F) s t₁ t₂ Zh M ξ Q om e P T pad Cf cf h hPF h1 h2 h3 hτpad he heρ hr
    V hVm hV (A+1) (2 * Bc) (mul_nonneg (by norm_num) hBc0) hcondW
  have hXmk : (fun x => Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ Q (Function.update om e x) e) =
      fun x => charge N * ∫ t in Icc t₁ t₂, V x * frozenMeanIntegrand (F := F) s Zh M ξ Q om e (x,t) := by
    funext x
    change (F.mark s (X x) E₁ i j - F.mark s (X x) E₂ i j) *
      (F.mult s (X x) i j * F.work s (X x) (Icc t₁ t₂) i j) = _
    have hwork : F.work s (X x) (Icc t₁ t₂) i j =
        charge N * ∫ t in Icc t₁ t₂, frozenMeanIntegrand (F := F) s Zh M ξ Q om e (x,t) := by
      unfold Pred.work Pred.workAt
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      exact (frozen_mean_integrand_eq s Zh M ξ Q om e x t P Bs T pad Cf cf h
        ⟨h1.trans ht.1, ht.2.trans h3⟩).symm
    rw [hwork, integral_const_mul]
    simp only [hVd, hWd]
    ring
  rw [hXmk]
  refine htime.trans ?_
  have hJw := coarse_Jw_cap (F := F) s Zh P Bs T pad Cf cf (A+1) h hτpad hCfτ hA1 i j
  have hjs : 0 ≤ jStar N := by
    unfold jStar charge
    exact div_nonneg (mul_nonneg (by positivity) hρ.le) (sq_nonneg _)
  have hJw0 : 0 ≤ F.Jw s Zh (A+1) (F.hor N) i j := by
    unfold Pred.Jw
    refine mul_nonneg (div_nonneg (mul_nonneg (by unfold charge; positivity) hρ.le) (pow_nonneg hr.le _)) ?_
    refine setIntegral_nonneg measurableSet_Icc fun u _ => ?_
    split_ifs
    · exact le_min zero_le_one (norm_nonneg _)
    · exact le_rfl
  have hcoef : 2 * Bc * scRf N ^ 3 / scRho N = 2 * K * logScale N ^ m' * Er := by
    have h4 : scRf N ^ (-(3:ℝ)) = (scRf N ^ 3)⁻¹ := by
      rw [Real.rpow_neg hr.le]; norm_num <;> rfl
    rw [hBc, h4]
    field_simp
  rw [hcoef]
  set G16 := gz 16 N * (scRho N / scRf N) ^ 8 + scRf N / scBf N + h' ^ 2 with hG16
  have hgz : 1 ≤ gz 16 N := by
    unfold gz
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num [eta])
  have hErG : Er ≤ 16 * G16 := by
    have a1 : (scRho N / scRf N) ^ 8 ≤ gz 16 N * (scRho N / scRf N) ^ 8 := le_mul_of_one_le_left hρR hgz
    have a2 : scRf N ≤ scRf N / scBf N := (le_div_iff₀ hbf).mpr (mul_le_of_le_one_right hr.le hb1)
    have a3 : (4 * h') ^ 2 = 16 * h' ^ 2 := by ring
    have a4 : 0 ≤ gz 16 N * (scRho N / scRf N) ^ 8 := mul_nonneg (zero_le_one.trans hgz) hρR
    rw [hEr, hG16, a3]
    linarith only [a1, a2, a4, hRb, sq_nonneg h']
  have hG0 : 0 ≤ G16 := by linarith only [hErG, hEr0]
  have hc0 : 0 ≤ 2 * K * logScale N ^ m' := mul_nonneg (mul_nonneg (by norm_num) hK.le) (pow_nonneg hlog _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hErG hc0) hJw hJw0
    (mul_nonneg hc0 (mul_nonneg (by norm_num) hG0))).trans_eq ?_
  ring

end ChaosF.S7
