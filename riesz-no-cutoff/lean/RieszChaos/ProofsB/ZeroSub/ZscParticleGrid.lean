module

public import RieszChaos.ProofsB.ZeroSub.ZscConclusion

/-! # Reduction of particle grids to fixed-time likelihood comparisons -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- The scalar comparison remaining at one fixed grid time. -/
def ZscStoppedPointPolynomial (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) : Prop :=
  ∀ {m : ℕ} (φ : Fin m → ProcessTest f T) (M : ℝ), 0 < M →
    ∀ (t : processTimeInterval T) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | VarSupPrefix Prod.snd M (zsc_sample hf H S hS D φ n z) t ∧
        ε < |zsc_polynomial D rs t k (fun x => varSupProcSum x z) -
          (zsc_sample hf H S hS D φ n z t).2|} ≤ δ

theorem zsc_particle_grid_of_point (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (he : ZsbStoppedField D F S) (hp : ZscStoppedPointPolynomial hf H S hS D rs) :
    ZscStoppedGridPolynomial hf H S hS D rs := by
  classical
  intro m φ M hM d g ε hε δ hδ
  let ψ (i : Fin m) : AdjointRepresentative D (φ i) :=
    Classical.choice (I1.exists_adjointRepresentative_flat_I1 hα1 hαmax hf D (φ i))
  have : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  let μ (n : ℕ) := initialProductLaw (F n 0) n
  let μ₀ (n : ℕ) := initialProductLaw (f 0) n
  let _ : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let _ : ∀ n, IsProbabilityMeasure (μ₀ n) :=
    fun _ => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  let X := zsc_sample hf H S hS D φ
  let η : ℝ≥0∞ := δ / 2 / ((d : ℝ≥0∞) + 1)
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hη : 0 < η := ENNReal.div_pos hhalf.ne' (by simp)
  have htotal : (d : ℝ≥0∞) * η ≤ δ / 2 := by
    calc
      _ ≤ ((d : ℝ≥0∞) + 1) * η := by gcongr; exact le_self_add
      _ = _ := by
        rw [mul_comm]
        exact ENNReal.div_mul_cancel (by positivity) (by simp)
  let E (n : ℕ) : Set (Config n) :=
    {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧ ∃ j,
      ε < |(X n z t).1 j - varSupAdjointSample (ψ j) z t|}
  let Elog (n k : ℕ) (i : Fin d) : Set (Config n) :=
    {z | VarSupPrefix Prod.snd M (X n z) (g i) ∧
      ε < |zsc_polynomial D rs (g i) k (fun x => varSupProcSum x z) - (X n z (g i)).2|}
  have hE : ∀ᶠ n in atTop, μ n (E n) ≤ δ / 2 / 2 :=
    zsc_field_approx hf H S hS D φ ψ he hM hε (ENNReal.half_pos hhalf.ne')
  have hD : ∀ᶠ k in atTop, ∀ i : Fin d, ∀ᶠ n in atTop, μ n (Elog n k i) ≤ η :=
    eventually_all.mpr fun i => hp φ M hM (g i) ε hε η hη
  have hae (n : ℕ) : ∀ᵐ z ∂μ₀ n, ∀ (i : Fin d) (j : Fin m),
      varSupAdjointSample (ψ j) z (g i) = varSupProcSum (adjointTestClass D (φ j) (g i)) z := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have hcoord : ∀ᵐ z ∂μ₀ n, ∀ l : Fin n,
        (ψ j).ψ (g i) (z l) = adjointTestClass D (φ j) (g i) (z l) := by
      refine ae_all_iff.mpr fun l => ?_
      exact (measurePreserving_eval (fun _ : Fin n => vlasovMeasure f 0) l).quasiMeasurePreserving.ae
        ((ψ j).ae_eq (g i) (g i).2)
    filter_upwards [hcoord] with z hz
    unfold varSupAdjointSample varSupProcSum
    exact congrArg (fun r : ℝ => (Real.sqrt n)⁻¹ * r) (Finset.sum_congr rfl fun l _ => hz l)
  let Bad (n : ℕ) : Set (Config n) := {z | ¬ ∀ (i : Fin d) (j : Fin m),
    varSupAdjointSample (ψ j) z (g i) = varSupProcSum (adjointTestClass D (φ j) (g i)) z}
  have hBad₀ (n : ℕ) : μ₀ n (Bad n) = 0 := ae_iff.mp (hae n)
  have htv : Tendsto (fun n => tvDistPaper (μ n) (μ₀ n)) atTop (𝓝 0) :=
    (zsb_initial_tv H).congr fun _ => tvDistPaper_comm _ _
  have hBad : Tendsto (fun n => μ n (Bad n)) atTop (𝓝 0) :=
    zsb_outer_transfer htv Bad (tendsto_const_nhds.congr (fun n => (hBad₀ n).symm))
  filter_upwards [hD] with k hk
  filter_upwards [hE, eventually_all.mpr hk,
    hBad.eventually_lt_const (ENNReal.half_pos hhalf.ne')] with n hn hn' hbad
  have hUnion : μ n (⋃ i, Elog n k i) ≤ δ / 2 := by
    refine (measure_iUnion_le (Elog n k)).trans (le_trans ?_ htotal)
    rw [tsum_fintype]
    exact (Finset.sum_le_sum (fun i _ => hn' i)).trans_eq (by simp [nsmul_eq_mul])
  have hfld : μ n (E n ∪ Bad n) ≤ δ / 2 :=
    (measure_union_le _ _).trans ((add_le_add hn hbad.le).trans_eq (ENNReal.add_halves _))
  refine (measure_mono ?_).trans ((measure_union_le (E n ∪ Bad n) (⋃ i, Elog n k i)).trans
    ((add_le_add hfld hUnion).trans_eq (ENNReal.add_halves δ)))
  rintro z ⟨i, hi, hd⟩
  by_cases hz' : z ∈ Bad n
  · exact Or.inl (Or.inr hz')
  have hz : ∀ (i : Fin d) (j : Fin m),
      varSupAdjointSample (ψ j) z (g i) =
        varSupProcSum (adjointTestClass D (φ j) (g i)) z := not_not.mp hz' 
  by_cases hscalar : ε < |zsc_polynomial D rs (g i) k (fun x => varSupProcSum x z) -
      (X n z (g i)).2|
  · exact Or.inr (mem_iUnion.mpr ⟨i, hi, hscalar⟩)
  · refine Or.inl (Or.inl ⟨g i, hi, ?_⟩)
    by_contra! hfield
    apply (not_lt_of_ge ?_) hd
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff hε.le).mpr fun j => ?_) ?_
    · rw [Real.dist_eq]
      change |varSupProcSum (adjointTestClass D (φ j) (g i)) z - (X n z (g i)).1 j| ≤ ε
      rw [abs_sub_comm, ← hz i j]
      exact hfield j
    · simpa only [Real.dist_eq] using le_of_not_gt hscalar

#print axioms zsc_particle_grid_of_point

end RieszChaos.ProofsB
