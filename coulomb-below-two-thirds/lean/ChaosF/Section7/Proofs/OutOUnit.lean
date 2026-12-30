module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtCost
public import ChaosF.Section7.Proofs.ArrExtFibre
public import ChaosF.Section7.Proofs.ArrExtRow
public import ChaosF.Section7.Proofs.ArrExtTube
public import ChaosF.Section7.Proofs.ArrProbeCoarseMeas

/-! # The fixed-colour price for the constant-displacement term -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset S6 S7
open scoped ENNReal

private lemma out_o_unit_one_mark (μ : Measure Phase) [IsProbabilityMeasure μ]
    (E : Set (Fin 2 → Phase)) (hE : MeasurableSet E) (T : Phase → ℝ≥0∞)
    (hT : Measurable T) (H D : ℝ≥0∞) (hH : (∫⁻ x, T x ∂μ) ≤ H)
    (hD : ∀ x : Phase, μ {y : Phase | ![x,y] ∈ E} ≤ D) :
    (∫⁻ w in E, T (w 0) ∂Measure.pi (fun _ : Fin 2 => μ)) ≤ D*H := by
  have hh := arr_ext_fibre μ E hE (fun _ _ => 0) D measurable_const
    (fun x _ => ⟨hD x, by simp⟩) T (fun _ => 1) hT measurable_const 0 0
  have hh' : (∫⁻ w in E, T (w 0) ∂Measure.pi (fun _ : Fin 2 => μ)) ≤
      D * (∫⁻ x, T x ∂μ) := by
    simpa only [mul_zero, zero_mul, add_zero, mul_one] using hh
  exact hh'.trans (mul_le_mul_of_nonneg_left hH bot_le)

private lemma out_o_unit_sum_meas {N : ℕ} (T : Phase → Phase → ℝ)
    (hT : Measurable (Function.uncurry T)) (K : Finset (Fin N)) :
    Measurable (fun p : Config N × (Fin 2 → Phase) => ∑ k ∈ K, T (p.2 0) (p.1 k)) := by
  have h₀ : Measurable (fun p : Config N × (Fin 2 → Phase) => p.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have h₁ (k : Fin N) : Measurable (fun p : Config N × (Fin 2 → Phase) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  exact Finset.measurable_sum _ fun k _ => hT.comp (h₀.prodMk (h₁ k))

private lemma out_o_unit_mark_meas (T : Phase → Phase → ℝ)
    (hT : Measurable (Function.uncurry T)) (z : Phase) :
    Measurable (fun w : Fin 2 → Phase => ENNReal.ofReal (T (w 0) z)) := by
  let p (w : Fin 2 → Phase) : Phase × Phase := (w 0, z)
  have hp : Measurable p := (measurable_pi_apply 0).prodMk measurable_const
  exact (hT.comp hp).ennreal_ofReal

theorem out_o_unit_price (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
        ∀ K : Finset (Fin N), arr_ExtPrice F L b K (fun Z w => ∑ k ∈ K, arr_rep_tw F L b (w 0) (Z k))
          ((N : ℝ)^2*(C*logScale N^11*(scTau N^3*scRf N^2))) := by
  classical
  obtain ⟨C, hC, nc, htube⟩ := arr_ext_tube P hP Bs T pad Cf cf
  obtain ⟨M, hM, nm, hrow⟩ := arr_ext_row P Bs T pad Cf cf
  obtain ⟨np, hprobe⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C*M, mul_pos hC hM, nc+nm+np, ?_⟩
  intro F N L b hN h ho K
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  let E := arr_ext_E F L b
  let U := arr_rep_tw F L b
  let H := M*logScale N^2*charge N*scTau N^2
  let D := C*logScale N^9*scTau N*scRf N^2
  have hlog := st_logScale_one h.two
  have hlog₀ : 0 ≤ logScale N := zero_le_one.trans hlog
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hcard : (K.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ K).trans_eq (Fintype.card_fin N)
  have hp := (hprobe F N s (by omega) h).1
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad := by
    have hpad := h.env.data.pad_pos
    exact ⟨by linarith [ht.1,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s (hwin s h.mem)).1
  have hflow := (coarse_reference_transport h.env.data h.env.flow (hwin s h.mem)
    (hwin F.α ⟨le_rfl,h.ok.order⟩)).1
  have hspeed : MeasurableSet {w : Fin 2 → Phase | arr_rep_speed F L b (n:=0) (8*logScale N^2) w} :=
    measurableSet_le (((hflow.comp (continuous_apply 0)).sub
      (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
  have hE : MeasurableSet E := arr_probe_coarse_meas s P Bs T pad Cf cf h hp L.I.b L.T' _ hspeed
  have hU : Measurable (Function.uncurry U) := arr_ext_tw_meas (coarseBC_meas s P Bs T pad Cf cf h hp).1
  have hUD (x : Phase) : μ {y : Phase | ![x,y] ∈ E} ≤ ENNReal.ofReal D :=
    (htube F N L b (by omega) h ho x 0).1
  have hu (z : Phase) : (∫⁻ w in E, ENNReal.ofReal (U (w 0) z) ∂Measure.pi (fun _ : Fin 2 => μ)) ≤
      ENNReal.ofReal D * ENNReal.ofReal H := by
    have hUz : Measurable (U z) := hU.of_uncurry_left
    have hh := out_o_unit_one_mark μ E hE (fun x => ENNReal.ofReal (U z x)) (hUz.ennreal_ofReal)
      (ENNReal.ofReal H) (ENNReal.ofReal D) (hrow F N L b (by omega) h ho z 0).1 hUD
    have he (w : Fin 2 → Phase) : U z (w 0) = U (w 0) z := arr_ext_tw_symm F L b z (w 0)
    simp_rw [he] at hh
    exact hh
  refine ⟨by positivity, out_o_unit_sum_meas U hU K, ?_, ?_, ?_⟩
  · intro X Y hXY
    funext w
    exact sum_congr rfl fun k hk => congrArg (U (w 0)) (hXY k hk)
  · intro X w ξ
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · intro X
    let f (k : Fin N) (w : Fin 2 → Phase) := ENNReal.ofReal (U (w 0) (X k))
    have hf (k : Fin N) : Measurable (f k) :=
      out_o_unit_mark_meas U hU (X k)
    have he (w : Fin 2 → Phase) : ENNReal.ofReal (∑ k ∈ K, U (w 0) (X k)) = ∑ k ∈ K, f k w :=
      ENNReal.ofReal_sum_of_nonneg (fun k _ => arr_ext_tw_nn F L b (w 0) (X k))
    change (N : ℝ≥0∞)^2 * (∫⁻ w in E, ENNReal.ofReal (∑ k ∈ K, U (w 0) (X k))
      ∂Measure.pi (fun _ : Fin 2 => μ)) ≤ _
    simp_rw [he]
    rw [lintegral_finsetSum K (f := f) (fun k _ => hf k)]
    have hi : (∑ k ∈ K, ∫⁻ w in E, f k w ∂Measure.pi (fun _ : Fin 2 => μ)) ≤
        ENNReal.ofReal (C*M*logScale N^11*(scTau N^3*scRf N^2)) := by
      calc
        _ ≤ ∑ _k ∈ K, ENNReal.ofReal D * ENNReal.ofReal H := sum_le_sum fun k _ => hu (X k)
        _ = ENNReal.ofReal ((K.card : ℝ)*(D*H)) := by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hD,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((N : ℝ)*(D*H)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (mul_nonneg hD hH))
        _ = _ := by
          congr 1
          have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from (by decide : 0 < 2).trans_le h.two)
          unfold D H charge
          field_simp [hn₀.ne'] <;> ring
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left hi bot_le

end ChaosF.Proofs
