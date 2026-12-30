module

public import RieszChaos.ProofsB.VarSup.ProcessCriteria

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

/-- The stopped grid observations are approximated in probability by the
finite polynomials and initial adjoint samples. -/
theorem varSup_process_grid_sample {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {m : ℕ} {φ : Fin m → ProcessTest f T}
    {ψ : ∀ j, AdjointRepresentative P.D (φ j)}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (he : VarSupStoppedField P ψ X) (hp : VarSupStoppedPoint P X)
    {M : ℝ} (hM : 0 < M) {d : ℕ} (g : Fin d → processTimeInterval T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ∃ i, VarSupPrefix Prod.snd M (X n z) (g i) ∧
        ε < dist ((fun j => varSupProcSum (adjointTestClass P.D (φ j) (g i)) z),
          varSupProcPolynomial P (g i) k (fun x => varSupProcSum x z)) (X n z (g i))} ≤ δ := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let μ (n : ℕ) := initialProductLaw (f 0) n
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
  let D (n k : ℕ) (i : Fin d) : Set (Config n) :=
    {z | VarSupPrefix Prod.snd M (X n z) (g i) ∧
      ε < |varSupProcPolynomial P (g i) k (fun x => varSupProcSum x z) - (X n z (g i)).2|}
  have hE : ∀ᶠ n in atTop, μ n (E n) ≤ δ / 2 := he M hM ε hε _ hhalf
  have hD : ∀ᶠ k in atTop, ∀ i : Fin d, ∀ᶠ n in atTop, μ n (D n k i) ≤ η :=
    eventually_all.mpr fun i => hp M hM (g i) ε hε η hη
  have hae (n : ℕ) : ∀ᵐ z ∂μ n, ∀ (i : Fin d) (j : Fin m),
      varSupAdjointSample (ψ j) z (g i) = varSupProcSum (adjointTestClass P.D (φ j) (g i)) z := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have hcoord : ∀ᵐ z ∂μ n, ∀ l : Fin n,
        (ψ j).ψ (g i) (z l) = adjointTestClass P.D (φ j) (g i) (z l) := by
      refine ae_all_iff.mpr fun l => ?_
      exact (measurePreserving_eval (fun _ : Fin n => vlasovMeasure f 0) l).quasiMeasurePreserving.ae
        ((ψ j).ae_eq (g i) (g i).2)
    filter_upwards [hcoord] with z hz
    unfold varSupAdjointSample varSupProcSum
    exact congrArg (fun r : ℝ => (Real.sqrt n)⁻¹ * r) (Finset.sum_congr rfl fun l _ => hz l)
  filter_upwards [hD] with k hk
  filter_upwards [hE, eventually_all.mpr hk] with n hn hn'
  have hUnion : μ n (⋃ i, D n k i) ≤ δ / 2 := by
    refine (measure_iUnion_le (D n k)).trans (le_trans ?_ htotal)
    rw [tsum_fintype]
    exact (Finset.sum_le_sum (fun i _ => hn' i)).trans_eq (by simp [nsmul_eq_mul])
  refine le_trans (measure_mono_ae ?_) ((measure_union_le (E n) (⋃ i, D n k i)).trans
    ((add_le_add hn hUnion).trans (le_of_eq (ENNReal.add_halves δ))))
  filter_upwards [hae n] with z hz
  rintro ⟨i, hi, hd⟩
  by_cases hscalar : ε < |varSupProcPolynomial P (g i) k (fun x => varSupProcSum x z) -
      (X n z (g i)).2|
  · exact Or.inr (mem_iUnion.mpr ⟨i, hi, hscalar⟩)
  · left
    refine ⟨g i, hi, ?_⟩
    by_contra! hfield
    apply (not_lt_of_ge ?_) hd
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff hε.le).mpr fun j => ?_) ?_
    · rw [Real.dist_eq]
      change |varSupProcSum (adjointTestClass P.D (φ j) (g i)) z - (X n z (g i)).1 j| ≤ ε
      rw [abs_sub_comm, ← hz i j]
      exact hfield j
    · simpa only [Real.dist_eq] using le_of_not_gt hscalar

end RieszChaos.ProofsB
