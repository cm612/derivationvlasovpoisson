module

public import RieszChaos.ProofsB.VarSup.ProcessStopped

/-! # Reduction of the process theorem to stopped particle estimates (TeX 605–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- The prescribed empirical and likelihood processes converge jointly,
with a uniform residual, provided the three stopped estimates hold.
Only the particle estimates are inputs. The CLT, tightness of the
adjoint samples and the removal of the stop are proved here. -/
theorem varSup_process (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {ψ : ∀ i, AdjointRepresentative P.D (φ i)}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    {Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hy : VarSupProcessValues P φ Y)
    (hy' : letI := P.W.mΩ; Measurable Y)
    (he : VarSupStoppedField P ψ X) (hl : VarSupStoppedLog f X) (hp : VarSupStoppedPoint P X) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
      isProbabilityMeasure_initialProductLaw_of_base hf n
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (f 0) n) P.W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => initialProductLaw (f 0) n
        {z | ∃ t ∈ processTimeInterval T, ∃ i,
          ε < |processFieldAt P.D (P.S n) t ((φ i).toFun t) z -
            pulledBackEmpiricalField (backwardCharacteristic P.D.Φ) 0 ((ψ i).ψ t) z|})
        atTop (𝓝 0) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
    isProbabilityMeasure_initialProductLaw_of_base hf n
  obtain ⟨hc,hb⟩ := varSup_process_remove hf.hT (l := Prod.snd) (by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Prod.dist_eq,NNReal.coe_one,one_mul,le_max_iff]
    exact Or.inr le_rfl)
    (varSup_process_stopped_modulus P he hl) (varSup_process_stopped_grid P he hp hy)
    (fun n => (varSup_process_measurable P hx n).aemeasurable) hy'.aemeasurable
  refine ⟨hc,?_⟩
  intro ε hε
  apply (varSup_process_residual P he hb hε).congr'
  filter_upwards with n
  apply measure_congr
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  have hfree : ∀ᵐ z ∂initialProductLaw (f 0) n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
      (hf.schwartz.contDiff 0 h0).continuous.measurable)
    exact fun z hz => Classical.byContradiction fun h => hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
  filter_upwards [hfree] with z hz
  constructor
  · rintro ⟨t,i,hi⟩
    refine ⟨t,t.2,i,?_⟩
    rw [(hx n z).1 hz t] at hi
    rwa [varSup_process_initial P (ψ i) z t]
  · rintro ⟨t,ht,i,hi⟩
    refine ⟨⟨t,ht⟩,i,?_⟩
    rw [(hx n z).1 hz]
    rwa [varSup_process_initial P (ψ i) z ⟨t,ht⟩] at hi

end RieszChaos.ProofsB
