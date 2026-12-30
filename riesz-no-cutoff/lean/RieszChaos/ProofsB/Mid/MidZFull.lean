module

public import RieszChaos.ProofsB.Mid.MidScalarChord

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- True full Z kernel with N/L normalization. Multiplying its
N^-2 distinct-triple sum by L recovers exactly the correction Z. -/
noncomputable def midZKernel (N : ℕ) (L : ℝ) (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
    (i j k : Phase) : ℝ :=
    (N:ℝ)/L*(p (i.1,i.2+(N:ℝ)⁻¹•A i k) j-p i j)

/-- N4 actual full Z kernel: ∥(N/L)(p^+−p)∥₂ ≤ GC₂/L.
The entire difference is retained and its j-centering is exact. -/
theorem mid_Z_full_moment {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) {L : ℝ} (hL : 0<L) (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
    (hpm : Measurable (Function.uncurry p)) (hAm : Measurable (Function.uncurry A))
    {B G C₂ : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hC₂ : 0 ≤ C₂)
    (hpb : ∀ i j,|p i j| ≤ B) (hpc : ∀ i,∫ j,p i j ∂μ=0)
    (hA : N2.RowL2Bound μ A C₂)
    (hrow : ∀ i t,∫ j,(p (i.1,i.2+t) j-p i j)^2 ∂μ ≤ ‖t‖^2*G^2) :
    let V := midZKernel N L p A
    Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∧
    (∀ i j k,|V i j k| ≤ (N:ℝ)/L*(2*B)) ∧
    (∀ i k,∫ j,V i j k ∂μ=0) ∧
    (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ))) ≤ (G*C₂/L)^2 := by
  intro V
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hA' : Measurable (fun q : Phase×Phase=>(N:ℝ)⁻¹•A q.1 q.2) :=
    (measurable_const : Measurable (fun _ : Phase×Phase=>(N:ℝ)⁻¹)).smul hAm
  have hshift : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hA'.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    measurable_const.mul ((hpm.comp (hshift.prodMk measurable_snd.fst)).sub (hpm.comp (measurable_fst.prodMk measurable_snd.fst)))
  let D := (N:ℝ)/L*(2*B)
  have hb (i j k : Phase) : |V i j k| ≤ D := by
    unfold V midZKernel D
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hpb (i.1,i.2+(N:ℝ)⁻¹•A i k) j,hpb i j])) (by positivity)
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (F : Y→ℝ) (hm : Measurable F) (D : ℝ) (hb : ∀ y,|F y| ≤ D) : Integrable F ρ :=
    (integrable_const D).mono' hm.aestronglyMeasurable (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs] using hb y)
  have hsq (i j k : Phase) : V i j k^2 ≤ D^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i j k) 2
  refine ⟨hm,hb,?_,?_⟩
  · intro i k
    unfold V midZKernel
    have h1 : Integrable (fun j=>p (i.1,i.2+(N:ℝ)⁻¹•A i k) j) μ := hbounded μ _ (hpm.comp (measurable_const.prodMk measurable_id)) B (hpb (i.1,i.2+(N:ℝ)⁻¹•A i k))
    have h2 : Integrable (fun j=>p i j) μ := hbounded μ _ (hpm.comp (measurable_const.prodMk measurable_id)) B (hpb i)
    rw [integral_const_mul,integral_sub h1 h2,hpc,hpc,sub_self,mul_zero]
  · have hI : Integrable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2^2) (μ.prod (μ.prod μ)) :=
      hbounded _ _ (hm.pow_const 2) (D^2) (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
    rw [integral_prod _ hI]
    have hinner (i k : Phase) : (∫ j,V i j k^2 ∂μ) ≤ (G/L)^2*‖A i k‖^2 := by
      unfold V midZKernel
      simp_rw [mul_pow,integral_const_mul]
      have H := hrow i ((N:ℝ)⁻¹•A i k)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)] at H
      refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
      field_simp
    have houter (i : Phase) : (∫ q : Phase×Phase,V i q.1 q.2^2 ∂(μ.prod μ)) ≤ (G*C₂/L)^2 := by
      have hI' : Integrable (fun q : Phase×Phase=>V i q.1 q.2^2) (μ.prod μ) :=
        hbounded _ _ ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2) (D^2)
          (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
      rw [integral_prod _ hI',integral_integral_swap hI']
      have H := integral_mono hI'.integral_prod_right ((hA.1 i).const_mul ((G/L)^2)) (hinner i)
      rw [integral_const_mul] at H
      refine H.trans ?_
      have ha2 : (∫ k,‖A i k‖^2 ∂μ) ≤ C₂^2 := by
        have H' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hA.2.2.1 i) 2
        rwa [Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))] at H'
      exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)).trans_eq (by ring)
    exact (integral_mono hI.integral_prod_left (integrable_const _) houter).trans_eq (by simp)

end RieszChaos.ProofsB
