module
public import RieszChaos.ProofsB.Cut.SymSpatialShell
public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.Cut.MixJetSpatial
public import RieszChaos.ProofsB.Cut.SymShiftFixed

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

theorem cut_sym_spatial_time (U : CutTrial) {C r h s : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      (∀ u ∈ Icc (0 : ℝ) h, ∀ i j, mthree_spatial_bound 2 C r U.flow.Φ s i j u ≤ Q) ∧
      (∀ i j, IntervalIntegrable (mthree_spatial_bound 2 C r U.flow.Φ s i j) volume 0 h) ∧
      ∀ i j, mthree_spatial_envelope 2 C r h U.flow.Φ s i j ≤ h * Q := by
  let Q := mthree_cap 2 C r h 0 / r
  have hQ : 0 ≤ Q := by dsimp [Q, mthree_cap]; positivity
  have hcap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) h) (i j : Phase) :
      mthree_spatial_bound 2 C r U.flow.Φ s i j u ≤ Q := by
    apply (le_div_iff₀ hr).2
    rw [mul_comm, ← mthree_major_zero hr]
    exact mthree_major_le hC hr hu 2 U.flow.Φ s i j 0
  have hI (i j : Phase) : IntervalIntegrable (mthree_spatial_bound 2 C r U.flow.Φ s i j) volume 0 h := by
    have he : mthree_spatial_bound 2 C r U.flow.Φ s i j =
        fun u => r⁻¹ * mthree_major 2 C r U.flow.Φ s i j 0 u := by
      funext u
      rw [mthree_major_zero hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [he]
    exact (cut_sym_major_integrable U hC hr hh s i j 0).const_mul _
  refine ⟨Q, hQ, hcap, hI, fun i j => ?_⟩
  unfold mthree_spatial_envelope
  calc
    _ ≤ ∫ _ in (0 : ℝ)..h, Q := intervalIntegral.integral_mono_on hh (hI i j)
      intervalIntegrable_const (fun u hu => hcap u hu i j)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

set_option maxHeartbeats 720000 in
theorem cut_sym_spatial_actual (U : CutTrial) (ρ : ℕ→ℝ) (Hsy : cut_sym_data U ρ)
    (hfix : cut_sym_fixed U ρ) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 U.T →
    let p := cut_sym_p U ρ N r h s
    let g (i j : Phase) := fderiv ℝ (fun x : Pos => p (x, i.2) j) i.1
    let D (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
    (∀ v : Pos, ∀ j : Phase, Differentiable ℝ (fun x : Pos => p (x, v) j)) ∧
    Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
    (∀ x j, ContDiff ℝ 1 (fun v : Pos => g (x, v) j)) ∧ Measurable (Function.uncurry D) ∧
    (∃ P Q B : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B ∧ (∀ i j, ‖p i j‖ ≤ P) ∧
      (∀ i j, ‖g i j‖ ≤ Q) ∧ ∀ i j, ‖D i j‖ ≤ B) ∧
    (∀ i j, ‖g i j‖ ≤ mthree_spatial_envelope 2 (C*(N:ℝ)^η) r h U.flow.Φ s i j) ∧
    (∀ i j, ‖D i j‖ ≤ (2 * (h / r)) *
      mthree_spatial_envelope 2 (C*(N:ℝ)^η) r h U.flow.Φ s i j) := by
  obtain ⟨C,hC,H⟩ := cut_sym_spatial_shell U ρ Hsy hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N hN r h s hr hrh hh1 hs p g D
  have hh := hr.trans_le hrh
  let C₀ := C*(N:ℝ)^η
  have hC₀ : 0 ≤ C₀ := by positivity
  have hx := cut_sym_spatial_time (s:=s) U hC₀ hr hh.le
  obtain ⟨Q,hQ,hcap,hBi,hE⟩ := hx
  let F := fun u i j => cut_sym_Q U ρ N r (micClamp U.T (s+u))
    (U.flow.Φ (micClamp U.T (s+u)) s i) (U.flow.Φ (micClamp U.T (s+u)) s j)
  let B := mthree_spatial_bound 2 C₀ r U.flow.Φ s
  let L := 2 * (h / r)
  have hL : 0 ≤ L := by unfold L; positivity
  have hjet (u : ℝ) (hu : u ∈ Icc 0 h) (i j : Phase) :
      let q := fun z => F u z j
      let G := fun v : Pos => fderiv ℝ (fun a : Pos => q (a,v)) i.1
      ContDiff ℝ 3 q ∧ ‖q i‖ ≤ r * B i j u ∧ ‖G i.2‖ ≤ B i j u ∧
        ‖fderiv ℝ G i.2‖ ≤ L * B i j u := by
    have ht : s+u ∈ profileTimeInterval U.T :=
      ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 (hu.2.trans hh1)⟩
    simp only [F, micClamp_of_mem ht]
    exact hN r h s u hr hrh hh1 hs hu i j
  have hF := cut_sym_advected_meas U ρ Hsy N hr s
  have hP (u : ℝ) (hu : u ∈ Icc 0 h) (i j : Phase) : ‖F u i j‖ ≤ r * Q :=
    (hjet u hu i j).2.1.trans (mul_le_mul_of_nonneg_left (hcap u hu i j) hr.le)
  have hmF (j : Phase) := hF.comp (show Measurable
    (fun q : ℝ × Phase => (q.1,q.2,j)) by fun_prop)
  have hj (x : Pos) (j : Phase) := mthree_spatial_integral (F := fun u i => F u i j)
    (B := fun u i => B i j u) hh hL
    (hmF j)
    (fun u hu => (hjet u hu 0 j).1) (fun u hu i => hP u hu i j)
    (fun u hu i => hcap u hu i j) (fun i => hBi i j)
    (fun u hu a v => (hjet u hu (a,v) j).2.2) x
  have hpd (v : Pos) (j : Phase) : Differentiable ℝ (fun a : Pos => p (a,v) j) :=
    (hj 0 j).1 v
  have hgc (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos => g (x,v) j) :=
    (hj x j).2.1
  have hpm : Measurable (Function.uncurry p) :=
    (hfix N r h s hr hh hh1 hs).2.1
  let R := fun (a : Pos × Phase) (x : Pos) => p (x,a.1) a.2
  have hRm0 := hpm.comp (show Measurable (fun z : (Pos × Phase) × Pos =>
    ((z.2,z.1.1),z.1.2)) by fun_prop)
  have hRm : Measurable (Function.uncurry R) := hRm0
  have hgm0 := (mthree_measurable_fderiv (f := R) hRm (fun a => hpd a.1 a.2)).comp
    (show Measurable (fun q : Phase × Phase => ((q.1.2,q.2),q.1.1)) by fun_prop)
  have hgm : Measurable (Function.uncurry g) := hgm0
  have hDm := mthree_measurable_first_velocity (p := g) hgm
    (fun x j => (hgc x j).differentiable one_ne_zero)
  have hg (i j : Phase) : ‖g i j‖ ≤ mthree_spatial_envelope 2 C₀ r h U.flow.Φ s i j :=
    ((hj i.1 j).2.2 i.2).1
  have hD (i j : Phase) : ‖D i j‖ ≤ L * mthree_spatial_envelope 2 C₀ r h U.flow.Φ s i j :=
    ((hj i.1 j).2.2 i.2).2
  refine ⟨hpd,hpm,hgm,hgc,hDm,?_,hg,hD⟩
  refine ⟨h*(r*Q),h*Q,L*(h*Q),by positivity,by positivity,by positivity,?_,
    fun i j => (hg i j).trans (hE i j),
    fun i j => (hD i j).trans (mul_le_mul_of_nonneg_left (hE i j) hL)⟩
  intro i j
  change ‖∫ u in (0:ℝ)..h, (1 - u/h) • F u i j‖ ≤ _
  have he : h*(r*Q) = ∫ _ in (0:ℝ)..h, r*Q := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [he]
  apply intervalIntegral.norm_integral_le_of_norm_le hh.le _ intervalIntegrable_const
  refine ae_of_all _ fun u hu => ?_
  have h₀ := div_nonneg hu.1.le hh.le
  have h₁ := (div_le_one hh).mpr hu.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
    (hP u (Ioc_subset_Icc_self hu) i j)

end RieszChaos.ProofsB
