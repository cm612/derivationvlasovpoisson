module

public import ChaosF.Section3.Proofs.WbBumpA

/-! # Part F: the calculus of the transported bumps (prefix `wb_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

attribute [local irreducible] wb_val in
set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 3 in
/-- The bumps. -/
theorem wb_bump : wb_bumpStmt := by
  intro K B hK hB
  set C₁ := 8 * K ^ 2 + K with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set Cb := 4 * C₁ * B + 4 * K ^ 2 * B + C₁ + 1 with hCb
  have hCb0 : 0 < Cb := by positivity
  refine ⟨Cb, hCb0, fun w hw ℓ V U tf spatial hℓ hU hUV htf htfs n c t ht hpack => ?_⟩
  have hV : 0 < V := hU.trans_le hUV
  have h2ℓ : (0:ℝ) < 2 * ℓ := by linarith
  have hC1B : C₁ * B ≤ Cb / 2 := by
    have h1 : 0 ≤ 4 * K ^ 2 * B := by positivity
    have h2 : 0 ≤ C₁ * B := mul_nonneg hC₁0 hB
    rw [hCb]; linarith
  have h4C1B : 4 * C₁ * B ≤ Cb := by
    have h1 : 0 ≤ 4 * K ^ 2 * B := by positivity
    rw [hCb]; linarith
  have h4KB : 4 * K ^ 2 * B ≤ Cb := by
    have h2 : 0 ≤ 4 * C₁ * B := by positivity
    rw [hCb]; linarith
  have hC1le : C₁ ≤ Cb := by
    have h1 : 0 ≤ 4 * K ^ 2 * B := by positivity
    have h2 : 0 ≤ 4 * C₁ * B := by positivity
    rw [hCb]; linarith
  have hval0 : ∀ α u z, 0 ≤ wb_val wb_beta ℓ V c spatial α u z := by
    intro α u z
    unfold wb_val
    refine mul_nonneg ?_ (Real.exp_pos _).le
    split_ifs
    exacts [(Real.exp_pos _).le, zero_le_one]
  have hsub : ∀ (S : Finset (Fin n)) u z, ∑ α ∈ S, wb_val wb_beta ℓ V c spatial α u z ≤ B := fun S u z =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun α _ _ => hval0 α u z)).trans (hpack u z)
  set g := bumps w ℓ V c t spatial with hg
  have hgz : ∀ u, g u = fun z => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u z := fun u => by
    funext z; exact wb_bumps_eq w ℓ V c t spatial u z
  have hsv : ∀ α u x, ContDiff ℝ (⊤ : ℕ∞) (fun v => wb_val w ℓ V c spatial α u (x, v)) :=
    fun α u x => wb_val_smooth_v ℓ V c spatial hw α u x
  -- the velocity derivatives of the sum
  have hiter : ∀ j ≤ 3, ∀ u ∈ Icc 0 tf, ∀ x v, ‖iteratedFDeriv ℝ j (fun v => g u (x, v)) v‖ ≤ C₁ * B / V ^ j := by
    intro j hj u hu x v
    have e : (fun v => g u (x, v)) = fun v => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u (x, v) := by
      rw [hgz]
    rw [e, iteratedFDeriv_sum (𝕜 := ℝ) (i := j) (u := Finset.univ.filter (fun α => u < t α))
      (f := fun α (v : Pos) => wb_val w ℓ V c spatial α u (x, v)) (fun α _ => contDiff_infty.1 (hsv α u x) j), Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun α _ => wb_val_deriv ℓ V c spatial hw hK hℓ hV α u hu.1 (fun hs => hu.2.trans (htfs hs)) j hj x v)).trans ?_
    rw [← mul_sum, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsub _ _ _) hC₁0) (by positivity)
  have hHg : ∀ u x v, ‖Hg g u x v‖ = ‖iteratedFDeriv ℝ 2 (fun v => g u (x, v)) v‖ := by
    intro u x v
    show ‖fderiv ℝ (fderiv ℝ (fun v => g u (x, v))) v‖ = _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  -- the Hessian of one summand
  set H : Fin n → ℝ → Pos → Pos → (Pos →L[ℝ] Pos →L[ℝ] ℝ) := fun α u x v =>
    fderiv ℝ (fun v => fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) v) v with hH
  have hHgsum : ∀ u x v, Hg g u x v = ∑ α ∈ Finset.univ.filter (fun α => u < t α), H α u x v := by
    intro u x v
    have hd1 : ∀ α v, DifferentiableAt ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) v :=
      fun α v => ((hsv α u x).differentiable (by simp)) v
    have hd2 : ∀ α, Differentiable ℝ (fun v => fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) v) := fun α =>
      (contDiff_infty_iff_fderiv.1 (hsv α u x)).2.differentiable (by simp)
    have e1 : (fun v => Ag g u x v) = fun v => ∑ α ∈ Finset.univ.filter (fun α => u < t α),
        fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) v := by
      funext v
      have e2 : (fun v => g u (x, v)) = fun v => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u (x, v) := by
        funext v'; rw [hgz]
      show fderiv ℝ (fun v => g u (x, v)) v = _
      rw [e2]
      exact fderiv_fun_sum (fun α _ => hd1 α v)
    unfold Hg
    rw [e1, fderiv_fun_sum (fun α _ => hd2 α v)]
  have hHnorm : ∀ α, ∀ u ∈ Icc 0 tf, ∀ x v, ‖H α u x v‖ ≤ C₁ / V ^ 2 * wb_val wb_beta ℓ V c spatial α u (x, v) := by
    intro α u hu x v
    have h := wb_val_deriv ℓ V c spatial hw hK hℓ hV α u hu.1 (fun hs => hu.2.trans (htfs hs)) 2 (by norm_num) x v
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    exact h
  have hHcont : ∀ α x v, Continuous (fun u => H α u x v) := by
    intro α x v
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => wb_val w ℓ V c spatial α p.1 (x, p.2)) :=
      (wb_val_smooth ℓ V c spatial hw α).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => fderiv ℝ (fun v => wb_val w ℓ V c spatial α p.1 (x, v)) p.2) :=
      ContDiff.fderiv (f := fun (p : ℝ × Pos) v => wb_val w ℓ V c spatial α p.1 (x, v)) (g := Prod.snd) (n := (⊤ : ℕ∞))
        (h0.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by exact_mod_cast le_rfl)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => fderiv ℝ (fun y => fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) y) v) :=
      ContDiff.fderiv (f := fun u y => fderiv ℝ (fun v => wb_val w ℓ V c spatial α u (x, v)) y) (g := fun _ => v) (n := (⊤ : ℕ∞))
        h1 contDiff_const (by exact_mod_cast le_rfl)
    exact h2.continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Work.Test`
    refine ⟨fun u => ?_, fun τ hτ => ?_, fun i _ a b _ hab _ hJ => ?_⟩
    · show ContDiff ℝ (⊤ : ℕ∞) (g u)
      rw [hgz]
      exact ContDiff.sum (fun α _ => wb_val_smooth_z ℓ V c spatial hw α u)
    · obtain ⟨α, _, rfl⟩ := mem_image.1 hτ
      exact ht α
    · set F : ℝ × Phase → ℝ := fun p => ∑ α ∈ Finset.univ.filter (fun α => b ≤ t α), wb_val w ℓ V c spatial α p.1 p.2 with hF
      have hFs : ContDiff ℝ (⊤ : ℕ∞) F := ContDiff.sum (fun α _ => wb_val_smooth ℓ V c spatial hw α)
      refine ⟨_, (wb_iter_cont hFs i).contDiffOn, fun u hu z => ?_⟩
      have hfil : Finset.univ.filter (fun α => u < t α) = Finset.univ.filter (fun α => b ≤ t α) := by
        refine filter_congr (fun α _ => ⟨fun h => ?_, fun h => hu.2.trans_le h⟩)
        by_contra hb
        exact Set.disjoint_left.1 hJ ⟨hu.1.trans h, not_le.1 hb⟩ (mem_coe.2 (mem_image_of_mem t (mem_univ α)))
      have e : g u = fun z => F (u, z) := by rw [hgz, hfil]
      show _ = iteratedFDeriv ℝ i (g u) z
      rw [e]
  · intro u hu x v
    rw [hHg]
    have h2 := hiter 2 (by norm_num) u hu x v
    have h3 := hiter 3 le_rfl u hu x v
    have h4 : U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ C₁ * B / V ^ 2 := by
      refine (mul_le_mul hUV h3 (norm_nonneg _) hV.le).trans (le_of_eq ?_)
      field_simp
    have h5 : C₁ * B / V ^ 2 ≤ Cb / 2 / V ^ 2 := div_le_div_of_nonneg_right hC1B (sq_nonneg _)
    have e : Cb / 2 / V ^ 2 + Cb / 2 / V ^ 2 = Cb / V ^ 2 := by ring
    linarith
  · -- the mixed derivative
    intro u hu v x x'
    by_cases hs : spatial
    swap
    · rw [ite_eq_right hs, zero_mul]
      have e : ∀ y : Pos, (fun v => g u (y, v)) = fun v => g u (x, v) := by
        intro y; funext v
        simp only [hgz, wb_val, ite_eq_right hs]
      unfold Ag
      rw [e x', sub_self, norm_zero]
    rw [ite_eq_left hs]
    set G : Phase → ℝ := fun p => g u (x + (2 * ℓ) • p.1, v + V • p.2) with hG
    have hsh : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => wb_val w ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2)) := by
      intro α
      have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => ((x + (2 * ℓ) • p.1, v + V • p.2) : Phase)) :=
        (contDiff_const.add (contDiff_fst.const_smul (2 * ℓ))).prodMk (contDiff_const.add (contDiff_snd.const_smul V))
      exact ContDiff.comp (g := fun z : Phase => wb_val w ℓ V c spatial α u z) (wb_val_smooth_z ℓ V c spatial hw α u) hm
    have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
      have e : G = fun p : Phase => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2) := by
        funext p; simp only [hG, hgz]
      rw [e]
      exact ContDiff.sum (fun α _ => hsh α)
    have hG2 : ∀ p, ‖fderiv ℝ (fderiv ℝ G) p‖ ≤ 4 * C₁ * B := by
      intro p
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      have e : G = fun p : Phase => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val w ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2) := by
        funext p; simp only [hG, hgz]
      rw [e, iteratedFDeriv_sum (𝕜 := ℝ) (i := 2) (u := Finset.univ.filter (fun α => u < t α))
        (f := fun α (p : Phase) => wb_val w ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2))
        (fun α _ => contDiff_infty.1 (hsh α) 2), Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun α _ => wb_val_joint ℓ V c spatial hw hK hℓ hV hs α u hu.1 (hu.2.trans (htfs hs)) x v p)).trans ?_
      rw [← mul_sum, ← hC₁]
      have := mul_le_mul_of_nonneg_left (hsub (Finset.univ.filter (fun α => u < t α)) u (x + (2 * ℓ) • p.1, v + V • p.2))
        (by positivity : (0:ℝ) ≤ C₁ * 2 ^ 2)
      linarith
    have hGd : Differentiable ℝ (fderiv ℝ G) := (contDiff_infty_iff_fderiv.1 hGs).2.differentiable (by simp)
    set e₂ : Pos →L[ℝ] Phase := V⁻¹ • ContinuousLinearMap.inr ℝ Pos Pos with he₂
    have he₂n : ‖e₂‖ ≤ V⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hV.le) (fun y => ?_)
      have : e₂ y = V⁻¹ • ((0 : Pos), y) := rfl
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hV.le)]
      exact mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (inv_nonneg.2 hV.le)
    have hAg : ∀ s : Pos, Ag g u (x + (2 * ℓ) • s) v = (fderiv ℝ G (s, 0)).comp e₂ := by
      intro s
      have e : (fun v' => g u (x + (2 * ℓ) • s, v')) = fun v' => G ((s, -(V⁻¹ • v)) + e₂ v') := by
        funext v'
        have h1 : (s, -(V⁻¹ • v)) + e₂ v' = (s, V⁻¹ • (v' - v)) := by
          have : e₂ v' = ((0 : Pos), V⁻¹ • v') := by
            show V⁻¹ • ((0 : Pos), v') = _
            rw [Prod.smul_mk, smul_zero]
          rw [this, Prod.mk_add_mk, add_zero, neg_add_eq_sub, ← smul_sub]
        rw [h1, hG]
        simp only [smul_inv_smul₀ hV.ne', add_sub_cancel]
      have hpt : (s, -(V⁻¹ • v)) + e₂ v = (s, (0 : Pos)) := by
        have : e₂ v = ((0 : Pos), V⁻¹ • v) := by
          show V⁻¹ • ((0 : Pos), v) = _
          rw [Prod.smul_mk, smul_zero]
        rw [this, Prod.mk_add_mk, add_zero, neg_add_cancel]
      have h2 : HasFDerivAt (fun v' => (s, -(V⁻¹ • v)) + e₂ v') e₂ v := e₂.hasFDerivAt.const_add _
      have h3 := ((hGs.differentiable (by simp)) ((s, -(V⁻¹ • v)) + e₂ v)).hasFDerivAt.comp v h2
      rw [hpt] at h3
      unfold Ag
      rw [e]
      exact h3.fderiv
    set s : Pos := (2 * ℓ)⁻¹ • (x' - x) with hs'
    have hx' : x + (2 * ℓ) • s = x' := by rw [hs', smul_inv_smul₀ h2ℓ.ne', add_sub_cancel]
    have hx0 : x + (2 * ℓ) • (0 : Pos) = x := by rw [smul_zero, add_zero]
    have h1 := hAg s
    have h0 := hAg 0
    rw [hx'] at h1
    rw [hx0] at h0
    rw [h1, h0, ← ContinuousLinearMap.sub_comp, norm_sub_rev]
    have hmv : ‖fderiv ℝ G (s, 0) - fderiv ℝ G (0, 0)‖ ≤ 4 * C₁ * B * ‖((s, 0) : Phase) - (0, 0)‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun p _ => hGd p) (fun p _ => hG2 p) convex_univ (mem_univ _) (mem_univ _)
    have hsn : ‖((s, 0) : Phase) - (0, 0)‖ = ‖x - x'‖ / (2 * ℓ) := by
      rw [Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), hs', norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 h2ℓ.le), norm_sub_rev, inv_mul_eq_div]
    rw [hsn] at hmv
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul ((norm_sub_rev _ _).trans_le hmv) he₂n (norm_nonneg _) (by positivity)).trans ?_
    have e : 4 * C₁ * B * (‖x - x'‖ / (2 * ℓ)) * V⁻¹ = (4 * C₁ * B) / (2 * ℓ * V) * ‖x - x'‖ := by
      field_simp
    rw [e]
    rw [norm_sub_rev x' x]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4C1B (by positivity)) (norm_nonneg (x - x'))
  · -- the free derivative
    intro u hu hJ x v
    have hfil : ∀ᶠ h in 𝓝 (0:ℝ), Finset.univ.filter (fun α => u + h < t α) = Finset.univ.filter (fun α => u < t α) := by
      have h1 : ∀ α, ∀ᶠ h in 𝓝 (0:ℝ), (u + h < t α ↔ u < t α) := by
        intro α
        have hne : u ≠ t α := fun h => hJ (h ▸ mem_image_of_mem t (mem_univ α))
        have hc : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
          simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 (u + 0)))
        rcases lt_or_gt_of_ne hne with h | h
        · filter_upwards [hc.eventually_lt_const h] with k hk
          exact iff_of_true hk h
        · filter_upwards [hc.eventually_const_lt h] with k hk
          exact iff_of_false (not_lt.2 hk.le) (not_lt.2 h.le)
      filter_upwards [eventually_all.2 h1] with h hh
      exact filter_congr (fun α _ => hh α)
    have hev : (fun h : ℝ => Hg g (u + h) (x + h • v) v) =ᶠ[𝓝 0]
        fun h => ∑ α ∈ Finset.univ.filter (fun α => u < t α), H α (u + h) (x + h • v) v := by
      filter_upwards [hfil] with h hh
      rw [hHgsum, hh]
    unfold DHg
    rw [hev.deriv_eq]
    by_cases hs : spatial
    swap
    · rw [ite_eq_right hs]
      have e : (fun h => ∑ α ∈ Finset.univ.filter (fun α => u < t α), H α (u + h) (x + h • v) v) =
          fun _ => ∑ α ∈ Finset.univ.filter (fun α => u < t α), H α u x v := by
        funext h
        refine sum_congr rfl (fun α _ => ?_)
        simp only [hH, wb_val, ite_eq_right hs]
      rw [e, deriv_const]
      exact ContinuousLinearMap.opNorm_zero.le
    rw [ite_eq_left hs]
    set d : ℝ := V⁻¹ with hd
    have hd0 : 0 ≤ d := inv_nonneg.2 hV.le
    set p₀ : ℝ := -((2 * ℓ)⁻¹ * u) with hp₀
    set p₁ : ℝ := -(2 * ℓ)⁻¹ with hp₁
    set q₁ : Fin n → Pos := fun α => (2 * ℓ)⁻¹ • (x - u • v - (c α).1) with hq₁
    set q₂ : Fin n → Pos := fun α => d • (v - (c α).2) with hq₂
    set T₀ : Fin n → (Pos →L[ℝ] Pos →L[ℝ] ℝ) := fun α => (d * d) • (w (q₁ α) • fderiv ℝ (fderiv ℝ w) (q₂ α)) with hT₀
    set T₁ : Fin n → (Pos →L[ℝ] Pos →L[ℝ] ℝ) := fun α => d • ((fderiv ℝ w (q₁ α)).smulRight (fderiv ℝ w (q₂ α)) +
      (fderiv ℝ w (q₂ α)).smulRight (fderiv ℝ w (q₁ α))) with hT₁
    set T₂ : Fin n → (Pos →L[ℝ] Pos →L[ℝ] ℝ) := fun α => w (q₂ α) • fderiv ℝ (fderiv ℝ w) (q₁ α) with hT₂
    have hHf : ∀ α h, H α (u + h) (x + h • v) v =
        T₀ α + (p₀ + h * p₁) • T₁ α + ((p₀ + h * p₁) * (p₀ + h * p₁)) • T₂ α := by
      intro α h
      have e : (fun v' => wb_val w ℓ V c spatial α (u + h) (x + h • v, v')) = fun v' =>
          w ((2 * ℓ)⁻¹ • (x + h • v - (c α).1) + (p₀ + h * p₁) • v') * w (-(d • (c α).2) + d • v') := by
        funext v'
        have e1 : (2 * ℓ)⁻¹ • (x + h • v - (u + h) • v' - (c α).1) =
            (2 * ℓ)⁻¹ • (x + h • v - (c α).1) + (p₀ + h * p₁) • v' := by
          rw [hp₀, hp₁]; module
        have e2 : d • (v' - (c α).2) = -(d • (c α).2) + d • v' := by module
        unfold wb_val
        rw [ite_eq_left hs]
        simp only [← hd, e1, e2]
      have f1 : (2 * ℓ)⁻¹ • (x + h • v - (c α).1) + (p₀ + h * p₁) • v = q₁ α := by rw [hq₁, hp₀, hp₁]; module
      have f2 : -(d • (c α).2) + d • v = q₂ α := by rw [hq₂]; module
      have := wb_hess_prod hw ((2 * ℓ)⁻¹ • (x + h • v - (c α).1)) (-(d • (c α).2)) v (p₀ + h * p₁) d
      rw [f1, f2] at this
      simp only [hH]
      rw [e, this, hT₀, hT₁, hT₂]
      simp only [smul_smul]
    have hder : ∀ α, HasDerivAt (fun h => H α (u + h) (x + h • v) v) (p₁ • T₁ α + (2 * p₀ * p₁) • T₂ α) 0 := by
      intro α
      have hp : HasDerivAt (fun h : ℝ => p₀ + h * p₁) p₁ 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const p₁).const_add p₀
      have h1 := ((hp.smul_const (T₁ α)).const_add (T₀ α)).add ((hp.mul hp).smul_const (T₂ α))
      have e1 : (fun h => H α (u + h) (x + h • v) v) = fun h =>
          T₀ α + (p₀ + h * p₁) • T₁ α + ((p₀ + h * p₁) * (p₀ + h * p₁)) • T₂ α := funext (hHf α)
      rw [e1]
      refine h1.congr_deriv ?_
      congr 2
      ring
    rw [(HasDerivAt.fun_sum (fun α _ => hder α)).deriv]
    have hw0 : ∀ q, ‖w q‖ ≤ K * wb_beta q := fun q => by
      have := hw.bound 0 (by norm_num) q
      rwa [norm_iteratedFDeriv_zero] at this
    have hw1 : ∀ q, ‖fderiv ℝ w q‖ ≤ K * wb_beta q := fun q => by
      have := hw.bound 1 (by norm_num) q
      rwa [norm_iteratedFDeriv_one] at this
    have hw2 : ∀ q, ‖fderiv ℝ (fderiv ℝ w) q‖ ≤ K * wb_beta q := fun q => by
      have := hw.bound 2 (by norm_num) q
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    have hβ : ∀ q, 0 ≤ wb_beta q := fun q => (Real.exp_pos _).le
    have hp₀d : |p₀| ≤ d := by
      rw [hp₀, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hu.1.le), hd]
      calc (2 * ℓ)⁻¹ * u ≤ (2 * ℓ)⁻¹ * (2 * ℓ / V) := mul_le_mul_of_nonneg_left (hu.2.le.trans (htfs hs)) (by positivity)
        _ = V⁻¹ := by field_simp
    have hp₁n : |p₁| = (2 * ℓ)⁻¹ := by rw [hp₁, abs_neg, abs_of_nonneg (by positivity)]
    have hα : ∀ α, ‖p₁ • T₁ α + (2 * p₀ * p₁) • T₂ α‖ ≤
        4 * K ^ 2 / (2 * ℓ * V) * wb_val wb_beta ℓ V c spatial α u (x, v) := by
      intro α
      have hval : wb_val wb_beta ℓ V c spatial α u (x, v) = wb_beta (q₁ α) * wb_beta (q₂ α) := by
        unfold wb_val; rw [ite_eq_left hs]
      set Y := K ^ 2 * (wb_beta (q₁ α) * wb_beta (q₂ α)) with hY
      have hY0 : 0 ≤ Y := mul_nonneg (sq_nonneg _) (mul_nonneg (hβ _) (hβ _))
      have hsr : ∀ a b : Pos, ‖(fderiv ℝ w a).smulRight (fderiv ℝ w b)‖ ≤ (K * wb_beta a) * (K * wb_beta b) := by
        intro a b
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hw1 a) (hw1 b) (norm_nonneg _) (mul_nonneg hK (hβ _))
      have h1 : ‖T₁ α‖ ≤ d * (2 * Y) := by
        rw [hT₁]
        simp only
        rw [norm_smul, Real.norm_of_nonneg hd0]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hd0
        refine (add_le_add (hsr _ _) (hsr _ _)).trans (le_of_eq ?_)
        rw [hY]; ring
      have h2 : ‖T₂ α‖ ≤ Y := by
        rw [hT₂]
        simp only
        rw [norm_smul]
        refine (mul_le_mul (hw0 _) (hw2 _) (norm_nonneg _) (mul_nonneg hK (hβ _))).trans (le_of_eq ?_)
        rw [hY]; ring
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul p₁ (T₁ α), norm_smul (2 * p₀ * p₁) (T₂ α), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, hp₁n, hval]
      have h3 : (2 * ℓ)⁻¹ * ‖T₁ α‖ ≤ (2 * ℓ)⁻¹ * (d * (2 * Y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 2 * |p₀| * (2 * ℓ)⁻¹ * ‖T₂ α‖ ≤ 2 * d * (2 * ℓ)⁻¹ * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₀d zero_le_two) (by positivity)) h2 (norm_nonneg _)
          (by positivity)
      have e : 4 * K ^ 2 / (2 * ℓ * V) * (wb_beta (q₁ α) * wb_beta (q₂ α)) =
          (2 * ℓ)⁻¹ * (d * (2 * Y)) + 2 * d * (2 * ℓ)⁻¹ * Y := by
        rw [hY, hd]; field_simp; ring
      rw [e]
      exact add_le_add h3 h4
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun α _ => hα α)).trans ?_)
    rw [← mul_sum, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hsub _ _ _) (by positivity)).trans h4KB) (by positivity)
  · -- the jumps
    intro τ hτ x v
    have hτI : τ ∈ Icc 0 tf := by
      obtain ⟨α, _, rfl⟩ := mem_image.1 hτ
      exact ht α
    have hlim : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 τ → ∀ S : Finset (Fin n),
        (∀ᶠ u in l, Finset.univ.filter (fun α => u < t α) = S) → limUnder l (fun u => Hg g u x v) = ∑ α ∈ S, H α τ x v := by
      intro l _ hl S hS
      refine Tendsto.limUnder_eq ?_
      have h1 : Tendsto (fun u => ∑ α ∈ S, H α u x v) l (𝓝 (∑ α ∈ S, H α τ x v)) :=
        tendsto_finsetSum _ (fun α _ => ((hHcont α x v).tendsto τ).mono_left hl)
      refine h1.congr' ?_
      filter_upwards [hS] with u hu
      rw [hHgsum, hu]
    have hR : ∀ᶠ u in 𝓝[>] τ, Finset.univ.filter (fun α => u < t α) = Finset.univ.filter (fun α => τ < t α) := by
      have h1 : ∀ α, ∀ᶠ u in 𝓝[>] τ, (u < t α ↔ τ < t α) := by
        intro α
        by_cases h : τ < t α
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with u hu
          exact iff_of_true hu h
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact iff_of_false (fun h' => h (lt_trans hu h')) h
      filter_upwards [eventually_all.2 h1] with u hu
      exact filter_congr (fun α _ => hu α)
    have hL : ∀ᶠ u in 𝓝[<] τ, Finset.univ.filter (fun α => u < t α) = Finset.univ.filter (fun α => τ ≤ t α) := by
      have h1 : ∀ α, ∀ᶠ u in 𝓝[<] τ, (u < t α ↔ τ ≤ t α) := by
        intro α
        by_cases h : τ ≤ t α
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact iff_of_true (lt_of_lt_of_le hu h) h
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 h))] with u hu
          exact iff_of_false (not_lt.2 (le_of_lt hu)) h
      filter_upwards [eventually_all.2 h1] with u hu
      exact filter_congr (fun α _ => hu α)
    unfold Work.jump
    rw [hlim _ nhdsWithin_le_nhds _ hR, hlim _ nhdsWithin_le_nhds _ hL]
    have hsplit : ∑ α ∈ Finset.univ.filter (fun α => τ ≤ t α), H α τ x v =
        ∑ α ∈ Finset.univ.filter (fun α => τ < t α), H α τ x v + ∑ α ∈ Finset.univ.filter (fun α => t α = τ), H α τ x v := by
      rw [← sum_union]
      · refine sum_congr (Finset.ext (fun α => ?_)) (fun _ _ => rfl)
        simp only [Finset.mem_union, mem_filter, Finset.mem_univ, true_and]
        rw [le_iff_lt_or_eq, eq_comm]
      · refine disjoint_filter.2 (fun α _ h e => ?_)
        exact absurd e (ne_of_gt h)
    rw [hsplit, sub_add_cancel_left, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun α _ => hHnorm α τ hτI x v)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1le (sq_nonneg _)) (sum_nonneg (fun α _ => hval0 α τ _))
  · intro α u hu x v
    have h := wb_val_deriv ℓ V c spatial hw hK hℓ hV α u hu.1 (fun hs => hu.2.trans (htfs hs)) 1 (by norm_num) x v
    rw [norm_iteratedFDeriv_one, pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1le hV.le) (hval0 _ _ _))

end ChaosF.Proofs
