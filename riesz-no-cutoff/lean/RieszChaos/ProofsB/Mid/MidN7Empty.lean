module

public import RieszChaos.ProofsB.Mid.MidTranslatedDifference

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7 first column (no integrated marks): the true translated
difference multiplied by the centered outer force. The j derivative
row may be supplied by the preceding chord theorem. The force source
can be i or j, or any measurable function of i,k,j with the same row. -/
theorem mid_N7_empty {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (A g : Phase→Phase→Pos)
    (F : (Phase×Phase×Phase)→Phase→Pos)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (hFm : Measurable (Function.uncurry F))
    {BA Bg BF C₂ M₂ κ : ℝ} (hBA : 0≤BA) (hBg : 0≤Bg) (hBF : 0≤BF)
    (hC₂ : 0≤C₂) (hM₂ : 0≤M₂) (hκ : 0≤κ)
    (hAb : ∀ i k,‖A i k‖≤BA) (hgb : ∀ i j,‖g i j‖≤Bg) (hFb : ∀ q m,‖F q m‖≤BF)
    (hA : N2.RowL2Bound μ A C₂)
    (hF : ∀ q,∫ m,‖F q m‖^2 ∂μ≤κ^2)
    (hrow : ∀ i t,∫ j,‖g (i.1,i.2+t) j-g i j‖^2 ∂μ≤‖t‖^2*M₂^2) :
    let ρ := μ.prod (μ.prod μ)
    let δ (i k : Phase) := (N:ℝ)⁻¹•A i k
    let D (q : Phase×Phase×Phase) := g (q.1.1,q.1.2+δ q.1 q.2.1) q.2.2-g q.1 q.2.2
    (∫ p : (Phase×Phase×Phase)×Phase,(inner ℝ (D p.1) (F p.1 p.2))^2 ∂(ρ.prod μ))≤
      (κ*C₂*M₂/(N:ℝ))^2 := by
  intro ρ δ D
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hδ : Measurable (Function.uncurry δ) := by
    change Measurable (fun q : Phase×Phase=>(N:ℝ)⁻¹•A q.1 q.2)
    exact (measurable_const : Measurable (fun _ : Phase×Phase=>(N:ℝ)⁻¹)).smul hAm
  have hshift : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+δ q.1 q.2.1)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hδ.comp (measurable_fst.prodMk measurable_snd.fst)))
  have hDm : Measurable D := (hgm.comp (hshift.prodMk measurable_snd.snd)).sub
    (hgm.comp (measurable_fst.prodMk measurable_snd.snd))
  have hDb (q : Phase×Phase×Phase) : ‖D q‖≤2*Bg :=
    (norm_sub_le _ _).trans (by linarith [hgb (q.1.1,q.1.2+δ q.1 q.2.1) q.2.2,hgb q.1 q.2.2])
  have H := mid_outer_force_row (μ:=ρ) (ν:=μ) D F hDm hFm (by positivity : 0≤2*Bg) hBF hκ hDb hFb hF
  have hbounded {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (f : Y→ℝ) (hm : Measurable f) (B : ℝ) (hb : ∀ y,|f y|≤B) : Integrable f ν :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs] using hb y)
  have hDI := hbounded ρ _ (hDm.norm.pow_const 2) ((2*Bg)^2) (fun q=>by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb q) 2)
  have houter (i : Phase) : (∫ q : Phase×Phase,‖D (i,q.1,q.2)‖^2 ∂(μ.prod μ))≤(C₂*M₂/(N:ℝ))^2 := by
    have hi : Integrable (fun q : Phase×Phase=>‖D (i,q.1,q.2)‖^2) (μ.prod μ) := hbounded (μ.prod μ) _ ((hDm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) ((2*Bg)^2)
      (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb (i,q.1,q.2)) 2)
    rw [integral_prod _ hi]
    have hArow := hA.1 i
    have hr := hA.2.2.1 i
    have hA2 : (∫ k,‖A i k‖^2 ∂μ)≤C₂^2 := by
      have hnonneg : 0≤∫ k,‖A i k‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
      have HH := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
      rwa [Real.sq_sqrt hnonneg] at HH
    have hcomp := integral_mono hi.integral_prod_left (hArow.const_mul (((N:ℝ)⁻¹)^2*M₂^2)) (fun k=>by
      have h := hrow i (δ i k)
      change (∫ j,‖D (i,k,j)‖^2 ∂μ)≤_
      refine h.trans_eq ?_
      unfold δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
      ring)
    rw [integral_const_mul] at hcomp
    exact hcomp.trans ((mul_le_mul_of_nonneg_left hA2 (by positivity)).trans_eq (by ring))
  have hD2 : (∫ q,‖D q‖^2 ∂ρ)≤(C₂*M₂/(N:ℝ))^2 := by
    unfold ρ
    rw [integral_prod _ hDI]
    exact (integral_mono hDI.integral_prod_left (integrable_const _) houter).trans_eq (by simp)
  exact H.trans ((mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)).trans_eq (by ring))

end RieszChaos.ProofsB
