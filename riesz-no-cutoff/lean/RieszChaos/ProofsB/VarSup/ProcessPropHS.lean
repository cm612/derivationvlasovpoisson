module

public import RieszChaos.ProofsB.VarSup.ProcessPropDeriv
public import RieszChaos.ProofsB.VarSup.ProcessPerturbHS

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- On a fixed time interval with a common generator bound, the
Hilbert–Schmidt norm of the integrated generator difference controls the
Hilbert–Schmidt distance between the propagators. -/
theorem varSup_prop_hs {μ : Measure Phase} {b : ℝ} (hb : 0 ≤ b) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K J : ℝ → Phase → Phase → ℝ}
        {T R : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
        {U V : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)},
        IsLinearisedPropagator (Icc 0 b) K T U →
        IsLinearisedPropagator (Icc 0 b) J R V →
        ContinuousOn T (Icc 0 b) → ContinuousOn R (Icc 0 b) →
        (∀ s ∈ Icc 0 b, ‖T s‖ ≤ M ∧ ‖R s‖ ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) b, ∀ B : ℝ, 0 ≤ B →
          (∀ s ∈ Icc (0 : ℝ) t, ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, T r - R r),
            hsNorm _ h ≤ B) →
          ∃ h : IsHilbertSchmidt (V t 0 - U t 0), hsNorm _ h ≤ C * B := by
  let Z : ℝ := ∑' n : ℕ, (M * b) ^ n / n.factorial
  have hZ : 0 ≤ Z := tsum_nonneg fun n => by positivity
  let D := M + Z
  have hD : 0 ≤ D := add_nonneg hM hZ
  refine ⟨D + 2 * b * D ^ 3, by positivity, ?_⟩
  intro K J T R U V hp hq hc hr hm t ht B hB hprimitive
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) b := Icc_subset_Icc_right ht.2
  have hzero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => U r 0) (-(T s * U s 0)) (Icc 0 t) s :=
    (varSup_prop_deriv hb hp hc hzero (hsub hs)).1.mono hsub
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => V t r) (V t s * R s) (Icc 0 t) s :=
    (varSup_prop_deriv hb hq hr ht (hsub hs)).2.mono hsub
  have hbounds (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      ‖T s‖ ≤ D ∧ ‖R s‖ ≤ D ∧ ‖U s 0‖ ≤ D ∧ ‖V t s‖ ≤ D := by
    have hMT : ∀ q ∈ Icc 0 b, ‖T q‖ ≤ M := fun q hq => (hm q hq).1
    have hMR : ∀ q ∈ Icc 0 b, ‖R q‖ ≤ M := fun q hq => (hm q hq).2
    have hMD : M ≤ D := le_add_of_nonneg_right hZ
    have hZD : Z ≤ D := le_add_of_nonneg_left hM
    exact ⟨(hMT s (hsub hs)).trans hMD, (hMR s (hsub hs)).trans hMD,
      (varSup_prop_bound hb hp hc M hM hMT (hsub hs) hzero).trans hZD,
      (varSup_prop_bound hb hq hr M hM hMR ht (hsub hs)).trans hZD⟩
  obtain ⟨h, hbound⟩ := varSup_perturb_hs ht.1 T R (fun s => U s 0) (V t)
    (hc.mono hsub) (hr.mono hsub) hu hv (hp.identity 0 hzero) (hq.identity t ht)
    hD hB hbounds hprimitive
  exact ⟨h, hbound.trans (by gcongr; exact ht.2)⟩

end RieszChaos.ProofsB
