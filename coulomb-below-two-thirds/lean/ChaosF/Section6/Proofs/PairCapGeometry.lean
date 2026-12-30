module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped Topology
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem cap_acc_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ContinuousOn (F.acc s Z i j) (Ioo (-pad/2) (F.E.T+pad/2)) := by
  let I := Ioo (-pad/2) (F.E.T+pad/2)
  have hp := h.env.data.pad_pos
  have hT := h.env.data.T_pos
  have hs : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ I) : t ∈ paddedWindow F.E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hpath (k : Fin N) : ContinuousOn (F.path s Z k) I := fun t ht =>
    (h.env.flow.deriv s hs t (hwin _ ht) (Z k)).continuousAt.continuousWithinAt
  let K := fun t : ℝ => max (-pad/2) (min (F.E.T+pad/2) t)
  have hK : Continuous K := by unfold K; fun_prop
  have hKw (t : ℝ) : K t ∈ paddedWindow F.E.T pad := by
    constructor
    · exact (by linarith : -pad < -pad/2).trans_le (le_max_left _ _)
    · exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith : F.E.T+pad/2 < F.E.T+pad))
  have hfield := dns_reference_clamped_field h.env.data K hK hKw
  have hEc : ContinuousOn (fun t => E F.E.f t (F.path s Z i t).1) I := by
    apply (hfield.comp_continuousOn (continuousOn_id.prodMk (hpath i).fst)).congr
    intro t ht
    change E F.E.f t (F.path s Z i t).1 = E F.E.f (K t) (F.path s Z i t).1
    have he : K t = t := by unfold K; rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
    rw [he]
  unfold Pred.acc
  exact ((show ContinuousOn (fun _ : ℝ => charge N) I from continuousOn_const).smul
    (continuousOn_finsetSum _ fun k _ => h.ok.trunc.smooth.continuous.comp_continuousOn (((hpath i).sub (hpath k)).fst))).sub hEc

/-- The displayed predictor's velocity component really is the derivative of its position component. -/
theorem cap_corr_deriv {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Ioo (-pad/2) (F.E.T+pad/2), HasDerivAt (fun u => (F.corr s Z i j u).1) (F.corr s Z i j t).2 t ∧
      HasDerivAt (fun u => (F.corr s Z i j u).2) (F.acc s Z i j t) t := by
  let I := Ioo (-pad/2) (F.E.T+pad/2)
  have hA : ContinuousOn (F.acc s Z i j) I := cap_acc_cont s Z P Bs T pad Cf cf h i j
  have hB : ContinuousOn (fun u => u • F.acc s Z i j u) I := continuousOn_id.smul hA
  have hp := h.env.data.pad_pos
  have hs : s ∈ I := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hsub (t : ℝ) (ht : t ∈ I) : uIcc s t ⊆ I := by
    intro u hu
    change min s t ≤ u ∧ u ≤ max s t at hu
    exact ⟨(lt_min hs.1 ht.1).trans_le hu.1,hu.2.trans_lt (max_lt hs.2 ht.2)⟩
  have ha (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun u => ∫ v in s..u, F.acc s Z i j v) (F.acc s Z i j t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hA.mono (hsub t ht)).intervalIntegrable)
      (hA.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hA.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hb (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun u => ∫ v in s..u, v • F.acc s Z i j v) (t • F.acc s Z i j t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hB.mono (hsub t ht)).intervalIntegrable)
      (hB.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hB.continuousAt (isOpen_Ioo.mem_nhds ht))
  have heq (t : ℝ) (ht : t ∈ I) : (F.corr s Z i j t).1 =
      t • (∫ v in s..t, F.acc s Z i j v) - ∫ v in s..t, v • F.acc s Z i j v := by
    change (∫ v in s..t, (t-v) • F.acc s Z i j v) = _
    simp_rw [sub_smul]
    have htA : IntervalIntegrable (fun u => t • F.acc s Z i j u) volume s t :=
      (((show ContinuousOn (fun _ : ℝ => t) I from continuousOn_const).smul hA).mono (hsub t ht)).intervalIntegrable
    rw [intervalIntegral.integral_sub htA ((hB.mono (hsub t ht)).intervalIntegrable),intervalIntegral.integral_smul]
  intro t ht
  refine ⟨?_,ha t ht⟩
  have hD := ((hasDerivAt_id t).smul (ha t ht)).sub (hb t ht)
  have hD' : HasDerivAt (fun u => u • (∫ v in s..u, F.acc s Z i j v) - ∫ v in s..u, v • F.acc s Z i j v) (F.corr s Z i j t).2 t := by
    change HasDerivAt (fun u => u • (∫ v in s..u, F.acc s Z i j v) - ∫ v in s..u, v • F.acc s Z i j v) _ t at hD
    simpa [Pred.corr, id_def,add_comm] using hD
  apply hD'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact heq u hu

theorem cap_pred_deriv {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Icc s F.θ, HasDerivAt (fun u => (F.pred s Z i j u).1) (F.pred s Z i j t).2 t := by
  have hp := h.env.data.pad_pos
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  intro t ht
  have ht' : t ∈ Ioo (-pad/2) (F.E.T+pad/2) := ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩
  have ht'' : t ∈ paddedWindow F.E.T pad := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hp' := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs t ht'' (Z i))
  change HasDerivAt (fun u => (F.path s Z i u).1 + (F.den s Z i j)⁻¹ • (F.corr s Z i j u).1)
    ((F.path s Z i t).2 + (F.den s Z i j)⁻¹ • (F.corr s Z i j t).2) t
  exact hp'.add ((cap_corr_deriv s Z P Bs T pad Cf cf h i j t ht').1.const_smul (F.den s Z i j)⁻¹)

theorem cap_corr_guard {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Icc s F.θ,
      ‖(F.pred s Z i j t).1 - (F.path s Z i t).1‖ ≤ scRf N ∧
      ‖(F.pred s Z i j t).2 - (F.path s Z i t).2‖ ≤ scRf N / scTau N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)
  have hn0 : 0 < (N : ℝ) := by linarith
  have hR : 0 < scRf N := by unfold scRf powScale; positivity
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hz : 1 ≤ gz 1 N := Real.one_le_rpow hn (by unfold eta; positivity)
  have hb : 0 ≤ F.beta s Z i j := by
    unfold Pred.beta
    apply Finset.sum_nonneg
    intro k hk
    apply mul_nonneg (by unfold charge; positivity)
    apply intervalIntegral.integral_nonneg h.mem.2
    intro u hu
    positivity
  let v := fun t => ‖(F.corr s Z i j t).1‖ + scTau N * ‖(F.corr s Z i j t).2‖
  have hcont : ContinuousOn v (Icc s F.θ) := by
    have hp := h.env.data.pad_pos
    have h₁ : ContinuousOn (fun t => (F.corr s Z i j t).1) (Icc s F.θ) := by
      intro t ht
      exact ((cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩).1.continuousAt).continuousWithinAt
    have h₂ : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := by
      intro t ht
      exact ((cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩).2.continuousAt).continuousWithinAt
    exact h₁.norm.add ((show ContinuousOn (fun _ : ℝ => scTau N) (Icc s F.θ) from continuousOn_const).mul h₂.norm)
  have hvb := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hg (t : ℝ) (ht : t ∈ Icc s F.θ) : v t ≤ scRf N * F.gam s Z i j := by
    unfold Pred.gam
    rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    exact le_csSup hvb ⟨t,ht,rfl⟩
  have hg0 : 0 ≤ F.gam s Z i j := by
    have hv : 0 ≤ v s := by unfold v; positivity
    exact nonneg_of_mul_nonneg_right (hv.trans (hg s ⟨le_rfl,h.mem.2⟩)) hR
  have hden : 0 < F.den s Z i j := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgd : F.gam s Z i j ≤ F.den s Z i j := by
    calc
      _ ≤ F.beta s Z i j + F.gam s Z i j := by linarith
      _ ≤ gz 1 N * (F.beta s Z i j + F.gam s Z i j) := le_mul_of_one_le_left (add_nonneg hb hg0) hz
      _ ≤ _ := le_max_right _ _
  intro t ht
  have hv := (hg t ht).trans (mul_le_mul_of_nonneg_left hgd hR.le)
  have hpos : ‖(F.corr s Z i j t).1‖ ≤ scRf N * F.den s Z i j := by
    unfold v at hv
    linarith [show 0 ≤ scTau N * ‖(F.corr s Z i j t).2‖ by positivity]
  have hvel : scTau N * ‖(F.corr s Z i j t).2‖ ≤ scRf N * F.den s Z i j := by
    unfold v at hv
    linarith [norm_nonneg (F.corr s Z i j t).1]
  constructor
  · change ‖(F.path s Z i t).1 + (F.den s Z i j)⁻¹ • (F.corr s Z i j t).1 - (F.path s Z i t).1‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hden.le),←div_eq_inv_mul]
    exact (div_le_iff₀ hden).mpr hpos
  · change ‖(F.path s Z i t).2 + (F.den s Z i j)⁻¹ • (F.corr s Z i j t).2 - (F.path s Z i t).2‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hden.le),←div_eq_inv_mul,div_le_div_iff₀ hden hτ]
    nlinarith only [hvel]
end ChaosF.Proofs
