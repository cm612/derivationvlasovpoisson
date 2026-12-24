module
public import ChaosF.Section6.Proofs.FrozenShellMean
public import ChaosF.Section6.Proofs.ProbeProduct

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The speed-weighted occupation product bound supplies the mixed first
moment of all fast-pair shell majorants, not only their one-pair means. -/
theorem initial_shell_product {N n : ℕ} (F : Pred) (s a b : ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ha : s ≤ a) (hb : b ≤ F.θ) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (z : Fin n → ℝ) (hz : ∀ e, 0 < z e)
    (hw : ∀ e, 0 < ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (S : Finset (Fin n))
    (hprobe : ∫⁻ ω, ∏ e ∈ S, ENNReal.ofReal (‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ / z e) *
        volume {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ z e}
        ∂(Measure.pi (F.pairLaw s Zh M)) ≤ ∏ e ∈ S, ENNReal.ofReal (D*(z e/scRf N)^2)) :
    ∫⁻ ω, ∏ e ∈ S, ENNReal.ofReal (frozenShell F s a b (z e)
      ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ K (M e).1 (M e).2 (shift Zh (glue M ξ ω)))
      ∂(Measure.pi (F.pairLaw s Zh M)) ≤
        ∏ e ∈ S, ENNReal.ofReal (K*D*charge N/(scRf N)^2*z e) := by
  let w := fun e => ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖
  let W := fun e (ω : Fin n → Pos × Pos) => ENNReal.ofReal (w e/z e) *
    volume {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ z e}
  let B := fun e => ENNReal.ofReal (K*charge N/z e)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hs (e : Fin n) (ω : Fin n → Pos × Pos) :
      ENNReal.ofReal (frozenShell F s a b (z e) (w e) K (M e).1 (M e).2 (shift Zh (glue M ξ ω))) ≤ B e * W e ω := by
    let Z := shift Zh (glue M ξ ω)
    let V := frozenVisit F s a b (z e) (M e).1 (M e).2 Z
    have hVfin : volume V ≠ ∞ := ne_of_lt ((measure_mono (show V ⊆ Icc a b from fun _ ht => ht.1)).trans_lt measure_Icc_lt_top)
    have hVsub : V ⊆ {t ∈ Icc s F.θ | ‖(F.dz s Z (M e).1 (M e).2 t).1‖ ≤ z e} :=
      fun _ ht => ⟨⟨ha.trans ht.1.1,ht.1.2.trans hb⟩,ht.2⟩
    unfold frozenShell
    split_ifs
    · have hcoeff : K*charge N*min 1 (w e)/(z e)^2 ≤ (K*charge N/z e)*(w e/z e) := by
        calc
          _ ≤ K*charge N*w e/(z e)^2 := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (w e)) (mul_nonneg hK hq)) (sq_nonneg _)
          _ = _ := by ring
      calc
        _ ≤ ENNReal.ofReal (((K*charge N/z e)*(w e/z e))*volume.real V) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg)
        _ = B e * (ENNReal.ofReal (w e/z e)*volume V) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg hK hq) (hz e).le) (div_nonneg (hw e).le (hz e).le)),
            ENNReal.ofReal_mul (div_nonneg (mul_nonneg hK hq) (hz e).le)]
          change _ * ENNReal.ofReal (volume V).toReal = _
          rw [ENNReal.ofReal_toReal hVfin]
          simp [B,mul_assoc,w]
        _ ≤ _ := by unfold W; gcongr
    · simp
  calc
    _ ≤ ∫⁻ ω, ∏ e ∈ S, B e * W e ω ∂(Measure.pi (F.pairLaw s Zh M)) :=
      lintegral_mono fun ω => Finset.prod_le_prod' fun e _ => hs e ω
    _ = (∏ e ∈ S, B e) * ∫⁻ ω, ∏ e ∈ S, W e ω ∂(Measure.pi (F.pairLaw s Zh M)) := by
      simp_rw [Finset.prod_mul_distrib]
      rw [lintegral_const_mul' _ _ (by
        exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top))]
    _ ≤ (∏ e ∈ S, B e)*(∏ e ∈ S, ENNReal.ofReal (D*(z e/scRf N)^2)) := by gcongr
    _ = _ := by
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e he
      unfold B
      rw [←ENNReal.ofReal_mul (div_nonneg (mul_nonneg hK hq) (hz e).le)]
      congr 1
      field_simp [(hz e).ne',hR.ne']
end ChaosF.Proofs
