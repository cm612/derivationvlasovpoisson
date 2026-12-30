module

public import RieszChaos.ProofsB.VarSup.ProcessData
public import RieszChaos.ProofsB.VarSup.ProcessMoment
public import RieszChaos.ProofsB.VarSup.ProcessJoint

/-! # Stopped estimates for the two coordinates of the process (TeX 605–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- The empirical error on the prefix, relative to the initial adjoint sample. -/
def VarSupStoppedField (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧ ∃ i,
        ε < |(X n z t).1 i - varSupAdjointSample (ψ i) z t|} ≤ δ

/-- Only the scalar likelihood needs a stopped time modulus. -/
def VarSupStoppedLog (f : ℝ → Phase → ℝ)
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ∃ s t, s ≤ t ∧ VarSupPrefix Prod.snd M (X n z) t ∧ dist s t < r ∧
        ε < |(X n z t).2 - (X n z s).2|} ≤ δ

/-- Fixed-time approximation by the initial spectral polynomial, tested only
if the path is still in the prefix. The sample limit is taken first. -/
def VarSupStoppedPoint (P : VarSupExperiment hf)
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ t : processTimeInterval T, ∀ ε : ℝ, 0 < ε →
    ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ k in atTop, ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | VarSupPrefix Prod.snd M (X n z) t ∧
        ε < |varSupProcPolynomial P t k (fun x => varSupProcSum x z) - (X n z t).2|} ≤ δ

/-- The joint limit is identified at each fixed time on the given probability space. -/
def VarSupProcessValues (P : VarSupExperiment hf) (φ : Fin m → ProcessTest f T)
    (Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  letI := P.W.mΩ
  ∀ t : processTimeInterval T, ∀ᵐ z ∂P.W.μ,
    Y z t = ((fun i => P.W.W (adjointTestClass P.D (φ i) t) z), P.logL t z)

theorem varSup_process_residual
    (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {ψ : ∀ i, AdjointRepresentative P.D (φ i)}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (he : VarSupStoppedField P ψ X)
    (hb : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      initialProductLaw (f 0) n {z | ∃ t, M ≤ (X n z t).2} ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => initialProductLaw (f 0) n {z | ∃ t i,
      ε < |(X n z t).1 i - varSupAdjointSample (ψ i) z t|}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨M,hM,hstop⟩ := hb _ hd
  filter_upwards [hstop,he M hM ε hε _ hd] with n hn he'
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hn he').trans (le_of_eq (ENNReal.add_halves _))))
  rintro z ⟨t,i,hi⟩
  by_cases h : VarSupPrefix Prod.snd M (X n z) t
  · exact Or.inr ⟨t,h,i,hi⟩
  unfold VarSupPrefix at h
  push Not at h
  obtain ⟨u,_,hu⟩ := h
  exact Or.inl ⟨u,hu⟩

end RieszChaos.ProofsB
