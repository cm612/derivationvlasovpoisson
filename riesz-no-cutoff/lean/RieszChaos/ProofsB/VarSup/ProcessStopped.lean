module

public import RieszChaos.ProofsB.VarSup.ProcessGridLimit
public import RieszChaos.ProofsB.VarSup.ProcessGridSample
public import RieszChaos.ProofsB.VarSup.ProcessAdjointModulus
public import RieszChaos.ProofsB.VarSup.ProcessSample
public import RieszChaos.ProofsB.VarSup.ProcessRemove

/-! # Joint process convergence from three stopped bounds (TeX 605–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

variable (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
  {ψ : ∀ i, AdjointRepresentative P.D (φ i)}
  {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
  {Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}

/-- A single finite spectral cutoff works simultaneously for the particle
and Gaussian grids. In particular their coordinates use the same noise. -/
theorem varSup_process_stopped_grid (he : VarSupStoppedField P ψ X)
    (hp : VarSupStoppedPoint P X) (hy : VarSupProcessValues P φ Y) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
      isProbabilityMeasure_initialProductLaw_of_base hf n
    VarSupStoppedGrid Prod.snd (fun n => initialProductLaw (f 0) n) P.W.μ X Y := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
    isProbabilityMeasure_initialProductLaw_of_base hf n
  intro M hM d g ε hε δ hδ
  obtain ⟨k,hk,hl⟩ := ((varSup_process_grid_sample P he hp hM g hε hδ).and
    (varSup_process_grid_limit P hy g hε hδ)).exists
  exact ⟨_,_,varSup_process_joint P g (fun i j => adjointTestClass P.D (φ j) (g i))
    (fun i j => varSup_adjoint_centred P.D (φ j) (g i)) k,hl,hk⟩

/-- Only the likelihood coordinate needs a separate time estimate. -/
theorem varSup_process_stopped_modulus (he : VarSupStoppedField P ψ X)
    (hl : VarSupStoppedLog f X) :
    VarSupStoppedModulus Prod.snd (fun n => initialProductLaw (f 0) n) X := by
  intro M hM ε hε δ hδ
  have hd := ENNReal.half_pos hδ.ne'
  have ha := ENNReal.half_pos hd.ne'
  have hc : 0 < ε / 3 := by positivity
  obtain ⟨q,hq,hg⟩ := varSup_process_adjoint_modulus P ψ hc ha
  obtain ⟨r,hr,hm⟩ := hl M hM ε hε _ hd
  refine ⟨min r q,lt_min hr hq,?_⟩
  filter_upwards [hm,he M hM _ hc _ ha] with n hn ho
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hn ((measure_union_le _ _).trans (add_le_add ho (hg n)))).trans ?_))
  · rintro z ⟨s,t,hst,ht,hdist,hbad⟩
    by_contra hb
    have hlog : |(X n z t).2 - (X n z s).2| ≤ ε :=
      le_of_not_gt fun h => hb (Or.inl ⟨s,t,hst,ht,(lt_min_iff.mp hdist).1,h⟩)
    apply hbad.not_ge
    rw [Prod.dist_eq,max_le_iff,dist_comm (X n z s).2,Real.dist_eq]
    refine ⟨(dist_pi_le_iff hε.le).mpr ?_,hlog⟩
    intro i
    have h₁ (u) (hu : VarSupPrefix Prod.snd M (X n z) u) :
        |(X n z u).1 i - varSupAdjointSample (ψ i) z u| ≤ ε / 3 :=
      le_of_not_gt fun h => hb (Or.inr (Or.inl ⟨u,hu,i,h⟩))
    have h₂ : |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s| ≤ ε / 3 :=
      le_of_not_gt fun h => hb (Or.inr (Or.inr ⟨s,t,hst,(lt_min_iff.mp hdist).2,i,h⟩))
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [abs_le.mp (h₁ _ ht),
      abs_le.mp (h₁ s (varSup_prefix_mono ht hst)),abs_le.mp h₂]
  · rw [ENNReal.add_halves,ENNReal.add_halves]

end RieszChaos.ProofsB
