module

public import ChaosF.Section6.Proofs.CandWeight

@[expose] public section

namespace ChaosF.S6

open Set MeasureTheory
open ChaosF.Proofs

set_option backward.isDefEq.respectTransparency false in
/-- Retain the ratio of the saturated score scale to relative speed, rather
than paying the worst allowed speed through two logarithmic powers. -/
theorem candidate_weight_ratio {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hτpad : scTau N ≤ pad/2) (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2)
    (i j : Fin N) (hCand : F.Cand s Zh A (Icc F.α F.θ) i j) :
    let w := ‖(F.rel s Zh i j F.α).2‖
    jStar N*(min 1 w/w) ≤ 2 * F.Jw s Zh (A+1) (F.hor N) i j := by
  dsimp only
  have hcf := h.env.data.C_pos
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  let w := ‖(F.rel s Zh i j F.α).2‖
  have hwlo : scBf N/2 ≤ w := hCand.2.1
  have hw : 0 < w := (half_pos hb).trans_le hwlo
  let δ := scRf N/(2*w)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδτ : 2*δ ≤ scTau N := by
    unfold δ
    have hh : 2*(scRf N/scTau N) ≤ w := by nlinarith [show 0 ≤ 2*Cf*scTau N by positivity]
    have hh' := (div_le_iff₀ hτ).mp (show scRf N/scTau N ≤ w/2 by linarith)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*w)).mpr
    nlinarith
  let H := F.hor N
  have hsH : s ∈ H := ⟨h.mem.1,by linarith [h.mem.2,h.ok.length]⟩
  have hαH : F.α ∈ H := ⟨le_rfl,by linarith [hτ.le]⟩
  have hwin (u : ℝ) (hu : u ∈ H) : u ∈ paddedWindow F.E.T pad := by
    change u ∈ Icc F.α (F.α+scTau N) at hu
    exact ⟨by linarith [h.ok.start,hu.1],by linarith [h.ok.stop,h.ok.order,hu.2]⟩
  have hlen (t u : ℝ) (ht : t ∈ H) (hu : u ∈ H) : |t-u| ≤ scTau N := abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩
  have hrelv (t : ℝ) (ht : t ∈ H) : ‖(F.rel s Zh i j t).2‖ ≤ 2*w := by
    have hi := cw_velocity_drift s Zh P Bs T pad Cf cf h hτpad i t ht F.α hαH
    have hj := cw_velocity_drift s Zh P Bs T pad Cf cf h hτpad j t ht F.α hαH
    have hh : ‖(F.rel s Zh i j t).2-(F.rel s Zh i j F.α).2‖ ≤ 2*Cf*scTau N := by
      change ‖((F.path s Zh i t).2-(F.path s Zh j t).2)-((F.path s Zh i F.α).2-(F.path s Zh j F.α).2)‖ ≤ _
      rw [show ((F.path s Zh i t).2-(F.path s Zh j t).2)-((F.path s Zh i F.α).2-(F.path s Zh j F.α).2) =
        ((F.path s Zh i t).2-(F.path s Zh i F.α).2)-((F.path s Zh j t).2-(F.path s Zh j F.α).2) by abel]
      exact (norm_sub_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (hlen t F.α ht hαH) hcf.le])
    have hh' := norm_add_le ((F.rel s Zh i j t).2-(F.rel s Zh i j F.α).2) (F.rel s Zh i j F.α).2
    rw [sub_add_cancel] at hh'
    linarith [show 0 ≤ 2*(scRf N/scTau N) by positivity]
  have hs' := hwin s hsH
  have hreld (t : ℝ) (ht : t ∈ H) : HasDerivAt (fun u => (F.rel s Zh i j u).1) (F.rel s Zh i j t).2 t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs' t (hwin t ht) _)).sub
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs' t (hwin t ht) _))
  obtain ⟨t₀,ht₀,hvisit⟩ := hCand.2.2
  have ht₀H : t₀ ∈ H := ⟨ht₀.1,by linarith [ht₀.2,h.ok.length]⟩
  have hclose (u : ℝ) (hu : u ∈ H) (huδ : |u-t₀| ≤ δ) : ‖(F.rel s Zh i j u).1‖ ≤ (A+1)*scRf N := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => (F.rel s Zh i j u).1) (f' := fun u => (F.rel s Zh i j u).2)
      (s := H) (fun r hr => (hreld r hr).hasDerivWithinAt) hrelv (convex_Icc _ _) ht₀H hu
    rw [Real.norm_eq_abs] at hh
    have hbnd := hh.trans (mul_le_mul_of_nonneg_left huδ (by positivity : 0 ≤ 2*w))
    have he : 2*w*δ=scRf N := by unfold δ; field_simp
    rw [he] at hbnd
    have hh' := norm_add_le ((F.rel s Zh i j u).1-(F.rel s Zh i j t₀).1) (F.rel s Zh i j t₀).1
    rw [sub_add_cancel] at hh'
    linarith
  have hJ : ∃ a b : ℝ, a ≤ b ∧ b-a=δ ∧ Icc a b⊆H ∧ ∀ u ∈ Icc a b, |u-t₀| ≤ δ := by
    by_cases hf : t₀+δ ≤ F.α+scTau N
    · refine ⟨t₀,t₀+δ,by linarith,by ring,Icc_subset_Icc ht₀.1 hf,?_⟩
      intro u hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2]
    · have hl : F.α ≤ t₀-δ := by linarith
      refine ⟨t₀-δ,t₀,by linarith,by ring,Icc_subset_Icc hl ht₀H.2,?_⟩
      intro u hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
      linarith [hu.1]
  obtain ⟨a,b,hab,hδab,hsub,hvis⟩ := hJ
  let k := fun u : ℝ => max F.α (min (F.α+scTau N) u)
  have hk : Continuous k := by unfold k; fun_prop
  have hkH (u : ℝ) : k u ∈ H := ⟨le_max_left _ _,max_le (by linarith [hτ.le]) (min_le_left _ _)⟩
  have hkc (u : ℝ) (hu : u ∈ H) : k u=u := by unfold k; rw [min_eq_right hu.2,max_eq_right hu.1]
  have hpath (l : Fin N) : Continuous (fun u => F.path s Zh l (k u)) := h.env.flow.joint_continuous.comp_continuous
    (hk.prodMk (continuous_const.prodMk continuous_const)) (fun u => ⟨hwin _ (hkH u),hs',mem_univ _⟩)
  let g := fun u => if ‖(F.rel s Zh i j (k u)).1‖ ≤ (A+1)*scRf N then min 1 w else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_le (((hpath i).sub (hpath j)).fst.norm.measurable) measurable_const) measurable_const measurable_const
  have hg0 (u : ℝ) : 0 ≤ g u := by unfold g; split_ifs; exact le_min zero_le_one hw.le; exact le_rfl
  have hgB (u : ℝ) : ‖g u‖ ≤ 1 := by rw [Real.norm_of_nonneg (hg0 u)]; unfold g; split_ifs; exact min_le_left _ _; norm_num
  have hgi : IntegrableOn g H := (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono' hg.aestronglyMeasurable (ae_of_all _ hgB)
  have hlow : δ*min 1 w ≤ ∫ u in H,g u := by
    have heq : EqOn g (fun _ => min 1 w) (Icc a b) := by
      intro u hu
      change g u=min 1 w
      unfold g
      rw [hkc u (hsub hu),if_pos (hclose u (hsub hu) (hvis u hu))]
    calc
      _ = ∫ u in Icc a b, min 1 w := by rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const]; simp [smul_eq_mul,hδab]
      _ = ∫ u in Icc a b, g u := (setIntegral_congr_fun measurableSet_Icc heq).symm
      _  ≤  _ := setIntegral_mono_set hgi (ae_of_all _ hg0) (ae_of_all _ fun _ hu => hsub hu)
  have hraw : F.Jw s Zh (A+1) H i j  ≥  charge N*scRho N/scRf N^3*(δ*min 1 w) := by
    unfold Pred.Jw
    have heq : EqOn g (fun u => if ‖(F.rel s Zh i j u).1‖ ≤ (A+1)*scRf N then min 1 w else 0) H := by
      intro u hu
      change g u=_
      unfold g
      rw [hkc u hu]
    change charge N*scRho N/scRf N^3*(δ*min 1 w) ≤ charge N*scRho N/scRf N^3 *
      (∫ u in H, if ‖(F.rel s Zh i j u).1‖ ≤ (A+1)*scRf N then min 1 w else 0)
    rw [←setIntegral_congr_fun (s := H) (show MeasurableSet H from measurableSet_Icc) heq]
    exact mul_le_mul_of_nonneg_left hlow (by unfold charge; positivity)
  change jStar N*(min 1 w/w) ≤ _
  calc
    _ = 2 * (charge N*scRho N/scRf N^3*(δ*min 1 w)) := by
      unfold δ jStar
      field_simp [hR.ne',hw.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hraw (by norm_num)

end ChaosF.S6
