module
public import ChaosF.Section4.Proofs.FrameStopKernels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- The left mesh point is before the stop and within a single mesh
spacing of the given time. No random-time test is introduced. -/
theorem frame_stop_mesh_left {T t : ℝ} (N : ℕ) (hN : 2≤N) (ht : t∈Icc 0 T) :
    ∃ s∈obsMesh T N, s∈Icc 0 t ∧ t-s≤(N:ℝ)^(-10:ℝ) := by
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let l := ⌊t/d⌋₊
  let s := (l:ℝ)*d
  have hs : s≤t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht.1 hd.le))
  refine ⟨s,⟨l,(min_eq_right (hs.trans ht.2)).symm⟩,⟨by positivity,hs⟩,?_⟩
  have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))
  change t-s≤d
  dsimp [s,l] at *
  linarith only [h]

/-- Deterministic extension of the near work from the mesh prefix to
every time before the stop; the polynomial cap pays the last mesh gap. -/
theorem frame_stop_mesh_integral {T S : ℝ} (hS : S∈Icc 0 T) {N : ℕ} (hN : 2≤N)
    (Q : ℝ→ℝ) (hQc : ContinuousOn Q (Icc 0 T))
    {M e : ℝ} (hM : 0≤M)
    (hcap : ∀ t∈Icc 0 T, |Q t|≤M)
    (hmesh : ∀ s∈obsMesh T N,s≤S→|∫ u in (0:ℝ)..s,Q u|≤e) :
    ∀ t∈Icc 0 S, |∫ u in (0:ℝ)..t,Q u|≤e+M*(N:ℝ)^(-10:ℝ) := by
  intro t ht
  have htT : t∈Icc 0 T := ⟨ht.1,ht.2.trans hS.2⟩
  obtain ⟨s,hsm,hs,hgap⟩ := frame_stop_mesh_left N hN htT
  have hsT : s∈Icc 0 T := ⟨hs.1,hs.2.trans htT.2⟩
  have hsub₁ : Icc 0 s⊆Icc 0 T := fun u hu=>⟨hu.1,hu.2.trans hsT.2⟩
  have hsub₂ : Icc s t⊆Icc 0 T := fun u hu=>⟨hs.1.trans hu.1,hu.2.trans htT.2⟩
  have hi₁ : IntervalIntegrable Q volume 0 s :=
    (hQc.mono hsub₁).intervalIntegrable_of_Icc hs.1
  have hi₂ : IntervalIntegrable Q volume s t :=
    (hQc.mono hsub₂).intervalIntegrable_of_Icc hs.2
  have htail := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=s) (b:=t) (f:=Q) (C:=M) (fun u hu=>by
      rw [Real.norm_eq_abs]
      have hu' : u∈Ioc s t := by simpa [uIoc_of_le hs.2] using hu
      exact hcap u ⟨hs.1.trans hu'.1.le,hu'.2.trans htT.2⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)] at htail
  rw [←intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  exact (abs_add_le _ _).trans (add_le_add (hmesh s hsm (hs.2.trans ht.2))
    (htail.trans (mul_le_mul_of_nonneg_left hgap hM)))

end ChaosF.Proofs
