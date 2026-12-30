module

public import RieszChaos.ProofsB.VarSup.ProcessMaximal
public import RieszChaos.ProofsB.VarSup.ProcessCorrectedPath
public import RieszChaos.ProofsB.VarSup.ProcessEndpoint

/-! # Uniform comparison with the initial quadratic statistic (TeX 605–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

variable {χ : ℝ → ℝ} {R : ℝ}

theorem varSup_process_fixed_bound (P : VarSupExperiment hf)
    {φ : Fin m → ProcessTest f T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {n : ℕ} (hn : 0 < n) {C : ConfigObservable n}
    (hC : SmoothSymmetricCorrection T (P.S n) C) (M : ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : η ≤ ε / 4)
    (hc : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, |C s z| ≤ η)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
      (∫⁻ z, e z ∂productLaw f s n) ≤ ENNReal.ofReal (5 * η) ∧
        ∀ z, ∀ t ∈ Icc s T, ENNReal.ofReal |varSupProcessError D (P.S n) C s t z| ≤ e z) :
    initialProductLaw (f 0) n {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧
      ε < |varSupQuadPath (varSupRegQuadratic hα hf hχ hR D) z t - (X n z t).2|} ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (5 * η)) /
        ENNReal.ofReal (ε / 2) := by
  let A := varSupCorrectedSweep hα hf hχ hR D (P.hS n) hn hC
  have hEnd := fun {z : Config n} (hz : IsCollisionFree z) =>
    varSup_process_endpoint hα hf hχ hR D (P.hS n) hC hz
  refine le_trans ?_ (varSup_process_maximal P hx A M (half_pos hε)
    (fun _ hz => (hEnd hz).1) (K := ENNReal.ofReal (5 * η)) ?_)
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
    have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
    have hfree : ∀ᵐ z ∂initialProductLaw (f 0) n, IsCollisionFree z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      exact fun z hz => Classical.byContradiction fun h =>
        hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
    apply measure_mono_ae
    filter_upwards [hfree] with z hz
    rintro ⟨t,ht,hbad⟩
    refine ⟨t,ht,?_⟩
    change ε / 2 < |varSupProcessF D (P.S n) C t t z - varSupProcessF D (P.S n) C t 0 z|
    have heq := (hEnd hz).2.2 t
    dsimp only at heq
    rw [heq]
    rw [(hx n z).1 hz t] at hbad
    simp only [processLambdaAt] at hbad
    by_contra! h
    apply hbad.not_ge
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h,abs_le.mp (hc 0 ⟨le_rfl,hf.hT.le⟩ z),
      abs_le.mp (hc t t.2 (P.S n t z))]
  intro s hs
  obtain ⟨e,hb',he⟩ := hb s ⟨hs.1.le,hs.2.le⟩
  exact ⟨e,hb',fun z _ t ht => he _ t ⟨ht.le,t.2.2⟩⟩

end RieszChaos.ProofsB
