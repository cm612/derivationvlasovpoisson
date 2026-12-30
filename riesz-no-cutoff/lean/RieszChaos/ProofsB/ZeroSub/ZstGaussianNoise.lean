module

public import RieszChaos.ProofsB.ZeroSub.ZstSmooth
public import RieszChaos.ProofsB.VarSup.CylinderExtend
public import RieszChaos.ProofsB.VarSup.GaussianEndpoint
public import RieszChaos.ProofsB.VarSup.GaussianShiftLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProduct InnerProductSpace Topology

namespace RieszChaos.ProofsB

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}

/-- Restricting the original noise to centered directions retains its isonormal law. -/
theorem zst_cylinder_noise (P : ZstExperiment hf HF) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI := P.D.finiteMeasure
    IsonormalProcess P.W.μ (fun x : centredL2 (vlasovMeasure f 0) => P.W.W x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  exact ⟨fun a => P.W.isonormal.measurable_coord a,
    fun a => P.W.isonormal.joint_law (fun i => (a i : Lp ℝ 2 (vlasovMeasure f 0)))⟩

/-- The endpoint coordinates under the likelihood tilt form isonormal
noise on the centered space. -/
theorem zst_cylinder_white (P : ZstExperiment hf HF) (h : P.Joint)
    (t : processTimeInterval T) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    letI := (zst_cylinder_tilt P t).2.2.2
    IsonormalProcess (P.tilt t) (fun x : centredL2 (vlasovMeasure f 0) => P.Y t x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (zst_cylinder_tilt P t).2.2.2
  let U := (P.D.Ufam t 0).adjoint
  constructor
  · exact fun a => P.W.isonormal.measurable_coord (U a)
  · intro d x
    let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have happrox (n : ℕ) (i : Fin d) : ∃ b : VarSupTest (vlasovMeasure f 0),
        ‖b.x - (x i : Lp ℝ 2 (vlasovMeasure f 0))‖ < r n := by
      obtain ⟨g, hgs, hgb, hgm, hgi, hgn⟩ := zst_cylinder_dense hf
        (x i : Lp ℝ 2 (vlasovMeasure f 0))
        (CentredL2.integral_eq_zero (vlasovMeasure f 0) (x i)) (hr n)
      exact ⟨⟨g, hgs, hgb, hgm, hgi⟩, hgn⟩
    choose b hb using happrox
    have hlim (i : Fin d) :
        Tendsto (fun n => (b n i).x) atTop (𝓝 (x i : Lp ℝ 2 (vlasovMeasure f 0))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n i).le) hr0)
    have hmap (n : ℕ) :
        (P.tilt t).map (fun z => WithLp.toLp 2 (fun i => P.W.W (U (b n i).x) z)) =
          P.W.μ.map (fun z => WithLp.toLp 2 (fun i => P.W.W (b n i).x z)) :=
      (zst_cylinder_smooth P h (b n) t).trans
        (P.W.isonormal.joint_law (fun i => (b n i).x)).symm
    have hac : P.tilt t ≪ P.W.μ := withDensity_absolutelyContinuous _ _
    exact (varSup_cylinder_extend P.W.isonormal hac U (fun n i => (b n i).x)
      (fun i => (x i : Lp ℝ 2 (vlasovMeasure f 0))) hlim hmap).trans
      (P.W.isonormal.joint_law (fun i => (x i : Lp ℝ 2 (vlasovMeasure f 0))))

end

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)} (P : ZstExperiment hf HF)

noncomputable def ZstExperiment.prodField (t : processTimeInterval T) :
    letI := P.D.finiteMeasure
    WithLp 2 (centredL2 (vlasovMeasure f 0) × centredL2 (vlasovMeasure f 0)) →
      P.W.Ω × P.W.Ω → ℝ :=
  letI := P.D.finiteMeasure
  fun q z => P.Y t q.ofLp.1 z.1 + P.W.W q.ofLp.2 z.2

theorem zst_prod_field (h : P.Joint) (t : processTimeInterval T) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI := P.D.finiteMeasure
    letI := (zst_cylinder_tilt P t).2.2.2
    IsonormalProcess ((P.tilt t).prod P.W.μ) (P.prodField t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (zst_cylinder_tilt P t).2.2.2
  exact varSup_gaussian_product (zst_cylinder_white P h t) (zst_cylinder_noise P)

end

section

/-- Under the endpoint tilt, the field decomposes into a part recovered from
the observed Gaussian sequence and an independent Gaussian residual. -/
theorem zst_gaussian_endpoint {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (h : P.Joint) (t : processTimeInterval T)
    {p : ℝ} (hp : p ∈ Icc 0 1) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0)) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0)) {ν : Measure (ℕ → ℝ)},
      GaussianCoordinateLaw B.b 1 ν →
      let O := fun z i => P.prodField t (varSupObserved p (B.b i)) z
      let G := fun r : ℝ => (multivariateGaussian 0 (varSupTestGram a)).map (fun x => Real.sqrt r • x)
      ∃ (g : (ℕ → ℝ) → EuclideanSpace ℝ (Fin d))
        (V : P.W.Ω × P.W.Ω → EuclideanSpace ℝ (Fin d)),
        Measurable g ∧ Measurable V ∧ ν.map g = G p ∧
        (∀ᵐ z ∂(P.tilt t).prod P.W.μ, P.field a t z.1 = g (O z) + V z) ∧
        ((P.tilt t).prod P.W.μ).map (fun z => (O z,V z)) = ν.prod (G (1-p)) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (zst_cylinder_tilt P t).2.2.2
  intro B ν hν O G
  let μ := vlasovMeasure f 0
  let c (i : Fin d) : centredL2 μ := ⟨(a i).x, by
    apply (mem_centredL2_iff μ _).mpr
    exact (integral_congr_ae (a i).mem.coeFn_toLp).trans (a i).mean⟩
  let W := P.prodField t
  let V (z : P.W.Ω × P.W.Ω) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => Real.sqrt (1-p) * W (varSupResidual p (c i)) z)
  have hW := zst_prod_field P h t
  have hV : Measurable V :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_const.mul (hW.measurable_coord _))
  obtain ⟨g, hg, hgpush, hsum, hpair⟩ :=
    varSup_gaussian_split hW hp c B.b B.orthonormal (top_unique B.dense) hν
  have hzero : ∀ᵐ z ∂P.W.μ, P.W.W 0 z = 0 := by
    simpa using varSup_gaussian_linear P.W.isonormal (0 : Lp ℝ 2 μ) 0 0 0
  have hzero' : ∀ᵐ z ∂(P.tilt t).prod P.W.μ, P.W.W 0 z.2 = 0 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hzero
  refine ⟨g, V, hg, hV, hgpush, ?_, hpair⟩
  filter_upwards [hsum, hzero'] with z hsz hz
  change WithLp.toLp 2 (fun i => W (WithLp.toLp 2 (c i, 0)) z) = g (O z) + V z at hsz
  rw [← hsz]
  apply PiLp.ext
  intro i
  change P.Y t (a i).x z.1 = P.Y t (a i).x z.1 + P.W.W 0 z.2
  rw [hz, add_zero]

end

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}

/-- The rotated terminal observations under the starting tilt have the
coordinate covariance of the shifted propagator mixed with the identity. -/
theorem zst_gaussian_shift_law (P : ZstExperiment hf HF) (h : P.Joint)
    (s t : processTimeInterval T) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
      (∀ x : centredL2 (vlasovMeasure f 0),
        (A x : Lp ℝ 2 (vlasovMeasure f 0)) = (P.D.Ufam t s * (P.D.Ufam t s)†) x) →
      ∀ {ν : Measure (ℕ → ℝ)}, GaussianCoordinateLaw B.b (1 + p • (A - 1)) ν →
        ((P.tilt s).prod P.W.μ).map (fun z i => P.prodField t (varSupObserved p (B.b i)) z) = ν := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (zst_cylinder_tilt P s).2.2.2
  intro B A hA ν hν
  let μ := vlasovMeasure f 0
  let E := Lp ℝ 2 μ
  let K := centredL2 μ
  let U := P.D.Ufam t s
  have hs := mem_profileTimeInterval_of_mem_processTimeInterval s.2
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hcomp : U ∘L P.D.Ufam s 0 = P.D.Ufam t 0 :=
    P.D.propagator.composition t ht s hs 0 h0
  have hfix : FixesConstants U := by
    intro c
    have he := congrArg (fun L : E →L[ℝ] E => L (Lp.const 2 μ c)) hcomp
    simpa only [μ, ContinuousLinearMap.comp_apply, P.D.fixesConstants s hs c,
      P.D.fixesConstants t ht c] using he
  let y (i : ℕ) : K := ⟨(U†) (B.b i), by
    change integralCLM₂ μ ((U†) (B.b i)) = 0
    exact (adjoint_preservesAverage_of_fixesConstants hfix (B.b i)).trans (B.b i).property⟩
  let q (i : ℕ) : WithLp 2 (K × K) :=
    WithLp.toLp 2 (Real.sqrt p • y i, Real.sqrt (1 - p) • B.b i)
  have hadj : (P.D.Ufam t 0)† = (P.D.Ufam s 0)† ∘L U† := by
    rw [← hcomp, ContinuousLinearMap.adjoint_comp]
  have hfields : (fun z i => P.prodField t (varSupObserved p (B.b i)) z) =
      fun z i => P.prodField s (q i) z := by
    funext z i
    change P.W.W (((P.D.Ufam t 0)†) (Real.sqrt p • (B.b i : E))) z.1 +
        P.W.W (Real.sqrt (1 - p) • (B.b i : E)) z.2 =
      P.W.W (((P.D.Ufam s 0)†) (Real.sqrt p • ((U†) (B.b i : E)))) z.1 +
        P.W.W (Real.sqrt (1 - p) • (B.b i : E)) z.2
    rw [hadj, ContinuousLinearMap.comp_apply, map_smul (U†)]
  have hgram (i j : ℕ) : ⟪q i, q j⟫_ℝ = ⟪(1 + p • (A - 1)) (B.b i), B.b j⟫_ℝ := by
    have hinn : ⟪y i, y j⟫_ℝ = ⟪A (B.b i), B.b j⟫_ℝ := by
      change ⟪(U†) (B.b i : E), (U†) (B.b j : E)⟫_ℝ =
        ⟪(A (B.b i) : E), (B.b j : E)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right, hA]
      rfl
    change ⟪q i, q j⟫_ℝ = ⟪B.b i + p • (A (B.b i) - B.b i), B.b j⟫_ℝ
    simp only [q, WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_left, hinn]
    calc
      _ = (Real.sqrt p)^2 * ⟪A (B.b i), B.b j⟫_ℝ +
          (Real.sqrt (1 - p))^2 * ⟪B.b i, B.b j⟫_ℝ := by ring
      _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]; ring
  have hlaw : ((P.tilt s).prod P.W.μ).map (fun z i => P.prodField s (q i) z) = ν :=
    varSup_gaussian_sequence (zst_prod_field P h s) q B.b (1 + p • (A - 1)) hν hgram
  exact (congrArg (fun F => ((P.tilt s).prod P.W.μ).map F) hfields).trans hlaw

end

#print axioms zst_cylinder_noise
#print axioms zst_cylinder_white
#print axioms zst_prod_field
#print axioms zst_gaussian_endpoint
#print axioms zst_gaussian_shift_law

end RieszChaos.ProofsB
