module
public import ChaosF.Section5.Proofs.SpatialJetIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped Topology

section
variable {A X Y : Type*} [MeasurableSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

noncomputable local instance opG1 : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
noncomputable local instance opS1 : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
noncomputable local instance opG2 : NormedAddCommGroup (X →L[ℝ] (X →L[ℝ] Y)) := inferInstance
noncomputable local instance opS2 : NormedSpace ℝ (X →L[ℝ] (X →L[ℝ] Y)) := inferInstance
noncomputable local instance opG3 : NormedAddCommGroup (X →L[ℝ] (X →L[ℝ] (X →L[ℝ] Y))) := inferInstance
noncomputable local instance opS3 : NormedSpace ℝ (X →L[ℝ] (X →L[ℝ] (X →L[ℝ] Y))) := inferInstance

/-- Spatial C³ under a finite integral, with sharp integrated derivative
bounds (the initial global majorant is used only for regularity). -/
theorem integral_spatial_C3 (μ : Measure A) [IsFiniteMeasure μ]
    (F : A → X → Y) (hm : ∀ x,Measurable (fun a=>F a x))
    (hC : ∀ a,ContDiff ℝ 3 (F a))
    (M : ℝ) (hM : ∀ a n,n≤3 → ∀ x,‖iteratedFDeriv ℝ n (F a) x‖≤M) :
    let G := fun x=>∫ a,F a x ∂μ
    ContDiff ℝ 3 G ∧ ∀ n≤3,∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤
      ∫ a,‖iteratedFDeriv ℝ n (F a) x‖ ∂μ := by
  let F1 := fun a=>fderiv ℝ (F a)
  let F2 := fun a=>fderiv ℝ (F1 a)
  let F3 := fun a=>fderiv ℝ (F2 a)
  let G := fun x=>∫ a,F a x ∂μ
  let G1 := fun x=>∫ a,F1 a x ∂μ
  let G2 := fun x=>∫ a,F2 a x ∂μ
  have hc1 (a : A) : ContDiff ℝ 2 (F1 a) := (hC a).fderiv_right (by norm_num)
  have hc2 (a : A) : ContDiff ℝ 1 (F2 a) := (hc1 a).fderiv_right (by norm_num)
  have hm1 (x : X) : Measurable (fun a=>F1 a x) :=
    measurable_spatial_fderiv F hm (fun a=>(hC a).differentiable (by norm_num)) x
  have hm2 (x : X) : Measurable (fun a=>F2 a x) :=
    measurable_spatial_fderiv F1 hm1 (fun a=>(hc1 a).differentiable (by norm_num)) x
  have h0 (a : A) (x : X) : ‖F a x‖≤M := by simpa only [norm_iteratedFDeriv_zero] using hM a 0 (by norm_num) x
  have h1 (a : A) (x : X) : ‖F1 a x‖≤M := by simpa only [norm_iteratedFDeriv_one] using hM a 1 (by norm_num) x
  have h2 (a : A) (x : X) : ‖F2 a x‖≤M := by
    simpa only [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] using hM a 2 (by norm_num) x
  have h3 (a : A) (x : X) : ‖F3 a x‖≤M := by
    have hb := hM a 3 (by norm_num) x
    rw [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hb
    exact hb
  obtain ⟨g0,e0⟩ := integral_spatial_step μ F hm (fun a=>(hC a).of_le (by norm_num)) M (fun a x=>⟨h0 a x,h1 a x⟩)
  obtain ⟨g1,e1⟩ := integral_spatial_step μ F1 hm1 (fun a=>(hc1 a).of_le (by norm_num)) M (fun a x=>⟨h1 a x,h2 a x⟩)
  obtain ⟨g2,e2⟩ := integral_spatial_step μ F2 hm2 hc2 M (fun a x=>⟨h2 a x,h3 a x⟩)
  have he0 : fderiv ℝ G = G1 := funext e0
  have he1 : fderiv ℝ G1 = G2 := funext e1
  have hg1 : ContDiff ℝ 2 G1 := by
    rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv,he1]
    exact ⟨g1.differentiable (by norm_num),by simp,g2⟩
  have hg : ContDiff ℝ 3 G := by
    rw [show (3:WithTop ℕ∞)=2+1 by norm_num,contDiff_succ_iff_fderiv,he0]
    exact ⟨g0.differentiable (by norm_num),by simp,hg1⟩
  refine ⟨hg,?_⟩
  intro n hn x
  interval_cases n
  · simp only [norm_iteratedFDeriv_zero]
    exact norm_integral_le_integral_norm _
  · change ‖iteratedFDeriv ℝ 1 G x‖ ≤ ∫ a,‖iteratedFDeriv ℝ 1 (F a) x‖ ∂μ
    simp only [norm_iteratedFDeriv_one,he0]
    exact norm_integral_le_integral_norm _
  · change ‖iteratedFDeriv ℝ 2 G x‖ ≤ ∫ a,‖iteratedFDeriv ℝ 2 (F a) x‖ ∂μ
    rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,he0,he1]
    simp_rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_integral_le_integral_norm _
  · change ‖iteratedFDeriv ℝ 3 G x‖ ≤ ∫ a,‖iteratedFDeriv ℝ 3 (F a) x‖ ∂μ
    rw [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,he0,he1,e2]
    simp_rw [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_integral_le_integral_norm _

end
end ChaosF.Proofs
