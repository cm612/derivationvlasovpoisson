module

public import ChaosF.Section6.Proofs.FrozenVisit
public import ChaosF.Section6.Proofs.FrozenSingleton
public import ChaosF.Section6.Proofs.FrozenOffsets
public import ChaosF.Section6.Proofs.ProbeProduct

@[expose] public section

namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

noncomputable def frozenArray {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos) : Config N :=
  shift Zh (freeze M C e (glue M ξ (Function.update ω e x)))

theorem frozen_array_measurable {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) :
    Measurable (frozenArray Zh M ξ C ω e) := by
  have hu : Measurable (fun x => Function.update ω e x) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = e
    · subst j
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hj]
      exact measurable_const
  exact (measurable_frozen_shift M Zh ξ C e).comp hu

theorem frozen_array_unit {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos) :
    ∀ l, ‖freeze M C e (glue M ξ (Function.update ω e x)) l‖ ≤ 1 := by
  intro l
  unfold freeze
  split_ifs
  · simp
  · exact probe_glue_unit M ξ _ _

set_option maxHeartbeats 1200000 in
theorem frozen_probe_duration (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N),
      IsMatching M → ∀ e : Fin n,
      F.Cand s Zh A (Icc F.α F.θ) (M e).1 (M e).2 →
      IsProbabilityMeasure (F.pairLaw s Zh M e) →
      ∀ (ξ : Fin N → Pos) (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (a b z : ℝ),
        s ≤ a → b ≤ F.θ → z ∈ Icc (F.E.ε N) (scRho N) →
        (∫ x, volume.real (frozenVisit F s a b z (M e).1 (M e).2 (frozenArray Zh M ξ Q ω e x))
            ∂(F.pairLaw s Zh M e)) ≤
          C * z^3 / (scRf N^2 * ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) := by
  obtain ⟨C,hC,N₀,hprobe⟩ := probe_product_proof P hP Bs T pad Cf cf A 1 hA one_pos
  refine ⟨C,hC,N₀,?_⟩
  intro F N s hN hF Zh n M hM e hCand hμ ξ Q ω a b z ha hb hz
  let μ := F.pairLaw s Zh M e
  letI : IsProbabilityMeasure μ := hμ
  let M₁ : Fin 1 → Fin N × Fin N := fun _ => M e
  let ξ₀ := freeze M Q e (glue M ξ ω)
  let i := (M e).1
  let j := (M e).2
  let w := ‖(F.rel s Zh i j F.α).2‖
  have hM₁ : IsMatching M₁ := isMatching_singleton M hM e
  have hzw : ∀ k : Fin 1, scBf N/2 ≤ ‖(F.rel s Zh (M₁ k).1 (M₁ k).2 F.α).2‖ :=
    fun _ => hCand.2.1
  have hz' : ∀ _ : Fin 1, z ∈ Icc (F.E.ε N) (scRho N) := fun _ => hz
  have hp := hprobe F N s hN hF Zh 1 M₁ hM₁ hzw (fun _ => z) hz' ξ₀ {0}
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := hF.two; omega)
  have hw : 0 < w := (half_pos (Real.rpow_pos_of_pos hn _)).trans_le hCand.2.1
  have hz₀ : 0 < z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hvisit : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh i j t).1‖ ≤ A*scRf N := hCand.2.2
  let V (x : Pos × Pos) := volume (frozenVisit F s s F.θ z i j (frozenArray Zh M ξ Q ω e x))
  have hVm : Measurable V := (frozen_visit_measure_measurable F s s F.θ z i j P Bs T pad Cf cf hF le_rfl le_rfl).comp
    (frozen_array_measurable Zh M ξ Q ω e)
  have hVfin (x : Pos × Pos) : V x ≠ ⊤ := frozen_visit_finite F s s F.θ z i j _
  have hprod : (∫⁻ w₁ : Fin 1 → Pos × Pos, ENNReal.ofReal (w/z)*V (w₁ 0) ∂(Measure.pi fun _ : Fin 1 => μ)) ≤
      ENNReal.ofReal (C*(z/scRf N)^2) := by
    simp only [Finset.prod_singleton,M₁,i,j,one_mul,if_pos hvisit] at hp
    convert hp using 1
    apply lintegral_congr
    intro w₁
    have hω : (fun _ : Fin 1 => w₁ 0) = w₁ := by
      funext k
      rw [Subsingleton.elim k (0:Fin 1)]
    have hzEq : frozenArray Zh M ξ Q ω e (w₁ 0) = shift Zh (glue M₁ ξ₀ w₁) := by
      unfold frozenArray
      rw [frozen_as_singleton M hM,hω]
    simp only [V,frozenVisit,hzEq,w,i,j,M₁]
  have heval := measurePreserving_eval (fun _ : Fin 1 => μ) (0:Fin 1)
  have hmeas : Measurable (fun x : Pos × Pos => ENNReal.ofReal (w/z)*V x) := measurable_const.mul hVm
  rw [heval.lintegral_comp hmeas] at hprod
  have hpos : 0 ≤ w/z := by positivity
  have hreal : ∫⁻ x, ENNReal.ofReal ((w/z)*(V x).toReal) ∂μ ≤
      ENNReal.ofReal (C*(z/scRf N)^2) := by
    refine le_trans (le_of_eq ?_) hprod
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul hpos,ENNReal.ofReal_toReal (hVfin x)]
  have hVle (x : Pos × Pos) : (V x).toReal ≤ (volume (Icc s F.θ)).toReal :=
    ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono (fun _ ht => ht.1))
  have hVI : Integrable (fun x => (V x).toReal) μ := by
    refine Integrable.mono' (integrable_const ((volume (Icc s F.θ)).toReal))
      hVm.ennreal_toReal.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hVle x
  have hIR := integral_eq_lintegral_of_nonneg_ae
    (ae_of_all μ (fun x => mul_nonneg hpos (show 0 ≤ (V x).toReal from ENNReal.toReal_nonneg)))
    (hVI.const_mul (w/z)).aestronglyMeasurable
  have he : (w/z)*(∫ x, (V x).toReal ∂μ) ≤ C*(z/scRf N)^2 := by
    rw [←integral_const_mul,hIR]
    exact (ENNReal.toReal_mono (by simp) hreal).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hV' (x : Pos × Pos) : volume.real (frozenVisit F s a b z i j (frozenArray Zh M ξ Q ω e x)) ≤ (V x).toReal :=
    ENNReal.toReal_mono (hVfin x) (measure_mono (fun _ ht => ⟨⟨ha.trans ht.1.1,ht.1.2.trans hb⟩,ht.2⟩))
  have hV'm : Measurable (fun x => volume.real (frozenVisit F s a b z i j (frozenArray Zh M ξ Q ω e x))) :=
    ((frozen_visit_measure_measurable F s a b z i j P Bs T pad Cf cf hF ha hb).comp
      (frozen_array_measurable Zh M ξ Q ω e)).ennreal_toReal
  have hV'I : Integrable (fun x => volume.real (frozenVisit F s a b z i j (frozenArray Zh M ξ Q ω e x))) μ := by
    refine hVI.mono' hV'm.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    change ‖(volume (frozenVisit F s a b z i j (frozenArray Zh M ξ Q ω e x))).toReal‖ ≤ _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hV' x
  refine (integral_mono hV'I hVI hV').trans ?_
  have hwz : 0 < w/z := div_pos hw hz₀
  calc
    _ ≤ (C*(z/scRf N)^2)/(w/z) := (le_div_iff₀ hwz).mpr (by simpa only [mul_comm] using he)
    _ = _ := by
      change C * (z / scRf N)^2 / (w/z) = C*z^3/(scRf N^2*w)
      field_simp [hw.ne',hz₀.ne',hR.ne']
      <;> ring

end ChaosF.S6
