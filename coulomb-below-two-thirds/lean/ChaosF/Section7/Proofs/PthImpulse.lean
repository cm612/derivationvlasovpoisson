module

public import ChaosF.Section6.Proofs.GuardGamma
public import ChaosF.Section7.Proofs.PthRows

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

private noncomputable def pthRowFn (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)
    (i k : Fin N) (u : ℝ) : ℝ :=
  ((scRf N ^ 2 + ‖(F.rel s Z i k u).1‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ +
    F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 /
      (scRf N * (scRf N ^ 2 + ‖(F.rel s Z i k u).1‖ ^ 2))

private theorem pth_psi_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (i k : Fin N) :
    ContinuousOn (fun u => F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2) (Icc F.α F.θ) := by
  let x := fun u => (F.rel s Z i k u).1
  let v := (F.rel s Z i k F.α).2
  have hx : ContinuousOn x (Icc F.α F.θ) := (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst
  have hf := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYf N))
  have hv := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYv N))
  change ContinuousOn (fun u => F.P.φ (‖x u‖ / scYf N) +
    (1 - F.P.φ (‖x u‖ / scYf N)) * F.P.φ (‖x u‖ / scYv N) * F.P.φ (‖v‖ / scUv N)) _
  exact hf.add (((continuousOn_const.sub hf).mul hv).mul continuousOn_const)

private theorem pth_row_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (i k : Fin N) :
    ContinuousOn (pthRowFn F s Z i k) (Icc F.α F.θ) := by
  let d := fun u => scRf N ^ 2 + ‖(F.rel s Z i k u).1‖ ^ 2
  have hd (u : ℝ) : 0 < d u := by dsimp [d]; positivity
  have hc : ContinuousOn d (Icc F.α F.θ) :=
    continuousOn_const.add ((guard_rel_cont s Z P Bs T pad Cf cf h i k).fst.norm.pow 2)
  have hr : ContinuousOn (fun u => (d u) ^ (3 / 2 : ℝ)) (Icc F.α F.θ) :=
    hc.rpow_const fun u _ => Or.inl (hd u).ne'
  exact (hr.inv₀ fun u _ => (Real.rpow_pos_of_pos (hd u) _).ne').add
    ((pth_psi_cont s Z P Bs T pad Cf cf h hP i k).div (continuousOn_const.mul hc)
      fun u _ => mul_ne_zero hR.ne' (hd u).ne')

private theorem pth_row_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (i k : Fin N) (u : ℝ) :
    0 ≤ pthRowFn F s Z i k u := by
  unfold pthRowFn
  exact add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity))

private theorem pth_row_integral {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (horder : F.α ≤ F.θ) (i k : Fin N) :
    F.Lrow s Z i k = charge N * scTau N * ∫ u in Icc F.α F.θ, pthRowFn F s Z i k u := by
  unfold Pred.Lrow pthRowFn
  rw [intervalIntegral.integral_of_le horder, ← integral_Icc_eq_integral_Ioc]

/-- The reciprocal-cube contribution to the multiplier row bounds the derivative guard. -/
theorem pth_beta_le {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (hτ : 0 < scTau N) (i j : Fin N) :
    F.beta s Z i j ≤ ∑ k ∈ (Finset.univ.erase i).erase j, F.Lrow s Z i k := by
  unfold Pred.beta
  apply Finset.sum_le_sum
  intro k _
  rw [pth_row_integral s Z h.ok.order, intervalIntegral.integral_of_le h.mem.2,
    ← integral_Icc_eq_integral_Ioc]
  apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
  have hsub : Icc s F.θ ⊆ Icc F.α F.θ := Icc_subset_Icc h.mem.1 le_rfl
  have hi : IntegrableOn (pthRowFn F s Z i k) (Icc F.α F.θ) volume :=
    (pth_row_cont s Z P Bs T pad Cf cf h hP hR i k).integrableOn_Icc
  calc
    _ ≤ ∫ u in Icc s F.θ, pthRowFn F s Z i k u := by
      apply setIntegral_mono_on ((guard_B_int s Z P Bs T pad Cf cf h i k hR).mono_set hsub)
        (hi.mono_set hsub) measurableSet_Icc
      intro u _
      let r := ‖(F.rel s Z i k u).1‖
      have hr : 0 ≤ r := norm_nonneg _
      have he : scRf N ^ 2 + r ^ 2 ≤ (scRf N + r) ^ 2 := by
        nlinarith only [mul_nonneg hR.le hr]
      have hp := Real.rpow_le_rpow (by positivity : 0 ≤ scRf N ^ 2 + r ^ 2) he
        (by norm_num : 0 ≤ (3 / 2 : ℝ))
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ scRf N + r)] at hp
      norm_num at hp
      unfold pthRowFn
      exact (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hp).trans
        (le_add_of_nonneg_right (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity)))
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ (pth_row_nonneg s Z hP hR i k))
      (ae_of_all _ fun _ hu => hsub hu)

/-- The near impulse is bounded by the part of the multiplier row weighted by `Psi`. -/
theorem pth_near_impulse {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (hτ : 0 < scTau N) (i j : Fin N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    scTau N * ‖∫ u in s..t, charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
      F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1‖ ≤
      max 0 (Bs 0) * scRf N * ∑ k ∈ (Finset.univ.erase i).erase j, F.Lrow s Z i k := by
  let U := (Finset.univ.erase i).erase j
  let M := max 0 (Bs 0) * scRf N
  let m := fun u => (charge N * M) * ∑ k ∈ U, pthRowFn F s Z i k u
  have hM : 0 ≤ M := mul_nonneg (le_max_left _ _) hR.le
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hi (k : Fin N) : IntegrableOn (pthRowFn F s Z i k) (Icc F.α F.θ) volume :=
    (pth_row_cont s Z P Bs T pad Cf cf h hP hR i k).integrableOn_Icc
  have hm : IntegrableOn m (Icc F.α F.θ) :=
    (integrable_finsetSum U fun k _ => hi k).const_mul _
  have hmn (u : ℝ) : 0 ≤ m u :=
    mul_nonneg (mul_nonneg hq hM) (Finset.sum_nonneg fun k _ => pth_row_nonneg s Z hP hR i k u)
  have hpt (u : ℝ) (k : Fin N) :
      ‖F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1‖ ≤
        M * pthRowFn F s Z i k u := by
    let x := (F.rel s Z i k u).1
    let ψ := F.Psi N x (F.rel s Z i k F.α).2
    have hψ : 0 ≤ ψ := (guard_psi_bounds F N hP _ _).1
    have hd : scRf N ^ 2 + ‖x‖ ^ 2 ≤ (scRf N + ‖x‖) ^ 2 := by
      nlinarith only [mul_nonneg hR.le (norm_nonneg x)]
    have hK := (guard_KR_norm h.ok.trunc hR x).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) (by positivity) hd)
    change ‖ψ • F.KR x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hψ]
    calc
      _ ≤ ψ * (max 0 (Bs 0) / (scRf N ^ 2 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left hK hψ
      _ = M * (ψ / (scRf N * (scRf N ^ 2 + ‖x‖ ^ 2))) := by
        unfold M
        have hd₀ : 0 < scRf N ^ 2 + ‖x‖ ^ 2 := by positivity
        field_simp [hR.ne', hd₀.ne'] <;> ring
      _ ≤ M * pthRowFn F s Z i k u := by
        apply mul_le_mul_of_nonneg_left _ hM
        unfold pthRowFn
        exact le_add_of_nonneg_left (by positivity)
  have hb := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2
    (fun u => charge N • ∑ k ∈ U,
      F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1)
    m hm hmn (fun u _ => by
      rw [norm_smul, Real.norm_of_nonneg hq]
      refine (mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hpt u k)) hq).trans_eq ?_
      dsimp [m]
      rw [← Finset.mul_sum, ← mul_assoc])
  refine (mul_le_mul_of_nonneg_left hb hτ.le).trans_eq ?_
  dsimp [m]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [pth_row_integral s Z h.ok.order, ← Finset.mul_sum]
  ring

/-- The complementary coarse impulse and the near row control the displacement guard. -/
theorem pth_gamma_le {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    {A Λ : ℝ} {S : Finset (Fin N)} (hS : F.Coarse s Z A Λ S)
    {i : Fin N} (hi : i ∈ S) (j : Fin N) :
    F.gam s Z i j ≤ 2 * (gz (-3) N + max 0 (Bs 0) *
      ∑ k ∈ (Finset.univ.erase i).erase j, F.Lrow s Z i k) := by
  let U := (Finset.univ.erase i).erase j
  let ψ := fun k u => F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2
  let near := fun u => charge N • ∑ k ∈ U, ψ k u • F.KR (F.rel s Z i k u).1
  let far := fun u => charge N • ∑ k ∈ U, (1 - ψ k u) • F.KR (F.rel s Z i k u).1 -
    E F.E.f u (F.path s Z i u).1
  let B := gz (-3) N + max 0 (Bs 0) * ∑ k ∈ U, F.Lrow s Z i k
  have hN : 0 < N := by have := h.two; omega
  have hB : 0 ≤ B := add_nonneg (guard_gz_pos N hN (-3)).le
    (mul_nonneg (le_max_left _ _) (Finset.sum_nonneg fun k _ => pth_Lrow_nonneg s Z hP h.ok.order hR hτ i k))
  apply guard_gamma_from_impulse s Z P Bs T pad Cf cf h i j B hB hR hτ
  intro t ht
  have hsub : uIcc s t ⊆ Icc F.α F.θ := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc h.mem.1 ht.2
  have hsub' : uIcc s t ⊆ Ioo (-pad / 2) (F.E.T + pad / 2) := by
    intro u hu
    have hu' := hsub hu
    exact ⟨by linarith [h.ok.start, hu'.1, h.env.data.pad_pos],
      by linarith [h.ok.stop, hu'.2, h.env.data.pad_pos]⟩
  have hA : IntervalIntegrable (F.acc s Z i j) volume s t :=
    ((cap_acc_cont s Z P Bs T pad Cf cf h i j).mono hsub').intervalIntegrable
  have hn : IntervalIntegrable near volume s t := by
    have hc : ContinuousOn near (Icc F.α F.θ) := by
      exact (show ContinuousOn (fun _ : ℝ => charge N) (Icc F.α F.θ) from continuousOn_const).smul
        (continuousOn_finsetSum _ fun k _ => (pth_psi_cont s Z P Bs T pad Cf cf h hP i k).smul
          (h.ok.trunc.smooth.continuous.comp_continuousOn (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst))
    exact (hc.mono hsub).intervalIntegrable
  have hsplit (u : ℝ) : F.acc s Z i j u = far u + near u := by
    unfold Pred.acc far near
    rw [sub_add_eq_add_sub, ← smul_add, ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [← add_smul, sub_add_cancel]
    simp
  have hf : IntervalIntegrable far volume s t := by
    have he : far = fun u => F.acc s Z i j u - near u := funext fun u => by
      rw [hsplit u, add_sub_cancel_right]
    rw [he]
    exact hA.sub hn
  have heq : (∫ u in s..t, F.acc s Z i j u) = (∫ u in s..t, far u) + (∫ u in s..t, near u) := by
    rw [← intervalIntegral.integral_add hf hn]
    apply intervalIntegral.integral_congr
    intro u _
    exact hsplit u
  have hf' : scTau N * ‖∫ u in s..t, far u‖ ≤ scRf N * gz (-3) N :=
    hS.disp i hi j s h.mem t ⟨h.mem.1.trans ht.1, ht.2⟩ ht.1
  have hn' := pth_near_impulse s Z P Bs T pad Cf cf h hP hR hτ i j t ht
  change scTau N * ‖∫ u in s..t, near u‖ ≤ _ at hn'
  change scTau N * ‖∫ u in s..t, F.acc s Z i j u‖ ≤ _
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hτ.le).trans ?_
  dsimp [B]
  nlinarith only [hf', hn']

#print axioms pth_beta_le
#print axioms pth_near_impulse
#print axioms pth_gamma_le

end ChaosF.Proofs
