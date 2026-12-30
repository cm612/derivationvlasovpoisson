module

public import RieszChaos.ProofsB.ZeroSub.ZstGaussianApprox
public import RieszChaos.ProofsB.ZeroSub.ZstGaussianCut
public import RieszChaos.ProofsB.ZeroSub.ZstOverlap
public import RieszChaos.ProofsB.ZeroSub.ZstParticle
public import RieszChaos.ProofsB.ZeroSub.ZsbTransport
public import RieszChaos.ProofsB.VarSup.ProjectionComparison
public import RieszChaos.ProofsB.VarSup.ProjectionSup

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProduct

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}

/-- The error tends to zero along any convergent sequence of both
endpoints and fractions. In particular, no lower bound on the size of
either the retained or discarded sample is required. -/
theorem zst_projection_sequence (P : ZstExperiment hf HF) (h : P.Joint)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hk : ∀ n, k n ≤ N n)
    {p : ℝ} (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (s t : ℕ → processTimeInterval T) (u v : processTimeInterval T)
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v)) :
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : ℕ → centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
    (∀ n (x : centredL2 (vlasovMeasure f 0)), (A n x : Lp ℝ 2 (vlasovMeasure f 0)) =
      (P.D.Ufam (t n) (s n) * (P.D.Ufam (t n) (s n))†) x) →
    ∀ (ρ : ℕ → Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)),
    (∀ n, GaussianCoordinateLaw B.b (1 + ((k n : ℝ) / (N n : ℝ)) • (A n - 1)) (ρ n)) →
    GaussianCoordinateLaw B.b 1 ν →
    Tendsto (fun n =>
      |tvDistPaper (marginalLaw (P.S (N n)) (F (N n) (s n)) (t n - s n) (k n) (hk n))
        (productLaw (F (N n)) (t n) (k n)) - tvDistPaper (ρ n) ν|) atTop (𝓝 0) := by
  let _ := P.W.mΩ
  let _ := P.D.finiteMeasure
  intro B A hA ρ ν hρ hν
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,a,H,hH,K,hK,he⟩ := zst_cylinder_choose P h u v (half_pos hε)
  obtain ⟨hj,hg⟩ := zst_fraction_cylinder hf HF a hN hp hk H
  have hl := varSup_fraction_gaussian_limit (varSupTestGram a) hp H
  have ha := zst_cylinder_overlap P h a hN s t u v hs ht H hH hK
  have hb := zst_cylinder_moving_limit P h a s t u v hs ht H hH hK
  have hrow (i : ℕ) : ZsbRow T (F i) i :=
    ⟨hf.hT, HF.meas i, fun hi => (HF.trans i hi).positive, HF.prob i⟩
  have hcmp := varSup_projection_comparison hj hl hg ha hb
    (fun n => zst_projection_particle_cut (hrow (N n)) (P.hS (N n)) (s n) (t n)
      (P.back (N n) (t n)) (k n) (hk n) (varSupVec a) (varSup_vec_measurable a) H hH hK)
    (fun n => zst_projection_gaussian_cut P h a (s n) (t n)
      (varSup_fraction_mem (hk n)) H hH hK B (A n) (hA n) (hρ n) hν) he
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hcmp

/-- Uniform comparison for any family of pairs of times and block sizes.
Use the time interval with starting time zero for the main theorem, or
the entire time triangle for the shifted formula. -/
theorem zst_uniform_tv
    (P : ZstExperiment hf HF) (h : P.Joint) {X : ℕ → Type*}
    (s t : (n : ℕ) → X n → processTimeInterval T)
    (k : (n : ℕ) → X n → ℕ) (hk : ∀ n x, k n x ≤ n) :
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : (n : ℕ) → X n → centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
    (∀ n x (y : centredL2 (vlasovMeasure f 0)), (A n x y : Lp ℝ 2 (vlasovMeasure f 0)) =
      (P.D.Ufam (t n x) (s n x) * (P.D.Ufam (t n x) (s n x))†) y) →
    ∀ (ρ : (n : ℕ) → X n → Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)),
    (∀ n x, GaussianCoordinateLaw B.b (1 + ((k n x : ℝ) / (n : ℝ)) • (A n x - 1)) (ρ n x)) →
    GaussianCoordinateLaw B.b 1 ν →
    Tendsto (fun n => sSup (Set.range (fun x =>
      |tvDistPaper (marginalLaw (P.S n) (F n (s n x)) (t n x - s n x) (k n x) (hk n x))
        (productLaw (F n) (t n x) (k n x)) - tvDistPaper (ρ n x) ν|))) atTop (𝓝 0) := by
  let _ := P.D.finiteMeasure
  intro B A hA ρ ν hρ hν
  refine varSup_projection_sup s t k hk _ ?_
  intro N x u v p hN hs ht hp
  exact zst_projection_sequence P h hN (fun n => hk (N n) (x n)) hp
    (fun n => s (N n) (x n)) (fun n => t (N n) (x n)) u v hs ht B
    (fun n => A (N n) (x n)) (fun n => hA (N n) (x n))
    (fun n => ρ (N n) (x n)) ν (fun n => hρ (N n) (x n)) hν


theorem zst_projected (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hback : ∀ n (t : processTimeInterval T),
      MeasurePreserving (backwardCharacteristic D.Φ t) (vlasovMeasure (F n) t)
        (vlasovMeasure (F n) 0))
    (hj : ZsbJoint hf HF S hS D W) :
    ZsbProjected D B F S := by
  let _ := D.finiteMeasure
  obtain ⟨res, hj⟩ := zst_experiment_of_joint hf HF S hS D W hback hj
  let P : ZstExperiment hf HF := ⟨S, hS, D, W, hback, res⟩
  let X (n : ℕ) := processTimeInterval T × {j : ℕ // 1 ≤ j ∧ j ≤ n}
  let t (n : ℕ) (q : X n) : processTimeInterval T := q.1
  let s (n : ℕ) (_ : X n) : processTimeInterval T := ⟨0,le_rfl,hf.hT.le⟩
  let k (n : ℕ) (q : X n) : ℕ := q.2.1
  have hk (n : ℕ) (q : X n) : k n q ≤ n := q.2.2.2
  have ht (n : ℕ) (q : X n) := mem_profileTimeInterval_of_mem_processTimeInterval (t n q).2
  let A (n : ℕ) (q : X n) := centredSigmaOperator D (t n q) (ht n q)
  let ρ (n : ℕ) (q : X n) := gaussianLaw B (centredCovariance D (k n q) (hk n q)
    (t n q) (ht n q)) (isCovarianceOperator_scaledSigma D (k n q) (hk n q) _ (ht n q))
  have hc := zst_uniform_tv P hj s t k hk B A (fun _ _ _ => rfl)
    ρ (gaussianIdentityLaw B) (fun _ _ => gaussianLaw_spec B _ _)
    (gaussianLaw_spec B _ isCovarianceOperator_id)
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hc) ε hε] with n hn
  intro v l hl hk'
  let q : X n := ⟨v, l, hl, hk'⟩
  have hbdd : BddAbove (Set.range (fun q : X n =>
      |tvDistPaper (marginalLaw (P.S n) (F n (s n q)) (t n q - s n q) (k n q) (hk n q))
        (productLaw (F n) (t n q) (k n q)) - tvDistPaper (ρ n q) (gaussianIdentityLaw B)|)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    haveI : IsProbabilityMeasure (initialProductLaw (F n (s n q)) n) :=
      zz_init_prob (HF.prob n 0 (zov_zero_mem HF.hT)) n
    haveI := isProbabilityMeasure_particleLaw (fin := F n (s n q)) inferInstance
      (P.S n) (t n q - s n q)
    haveI : IsProbabilityMeasure
        (marginalLaw (P.S n) (F n (s n q)) (t n q - s n q) (k n q) (hk n q)) :=
      isProbabilityMeasure_firstKMarginal (k n q) (hk n q)
    haveI : IsProbabilityMeasure (productLaw (F n) (t n q) (k n q)) :=
      zz_init_prob (HF.prob n (t n q) (ht n q)) (k n q)
    haveI : IsProbabilityMeasure (ρ n q) := (gaussianLaw_spec B _ _).1
    haveI : IsProbabilityMeasure (gaussianIdentityLaw B) :=
      (gaussianLaw_spec B _ isCovarianceOperator_id).1
    have hμ := tvDistPaper_le_one
      (marginalLaw (P.S n) (F n (s n q)) (t n q - s n q) (k n q) (hk n q))
      (productLaw (F n) (t n q) (k n q))
    have hν := tvDistPaper_le_one (ρ n q) (gaussianIdentityLaw B)
    simpa only [sub_zero] using
      abs_sub_le_of_le_of_le (tvDistPaper_nonneg _ _) hμ (tvDistPaper_nonneg _ _) hν
  have hle := le_csSup hbdd (Set.mem_range_self q)
  rw [Real.dist_eq, sub_zero] at hn
  have hfinal := hle.trans ((le_abs_self _).trans hn.le)
  simpa only [P, s, t, k, q, ρ, sub_zero, covarianceDistance] using hfinal

theorem zst_projected_mixture (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hj : ZsbJoint hf (zsb_family hα hf hg) S hS D W) :
    ZsbProjected D B (zsbF hα hf g) S := by
  apply zst_projected S hS D B W _ hj
  intro n t
  exact zsb_push hα hf D.frame.characteristics hg n
    (mem_profileTimeInterval_of_mem_processTimeInterval t.2) (zov_zero_mem hf.hT)

#print axioms zst_projected_mixture
#print axioms zst_projection_sequence
#print axioms zst_uniform_tv
#print axioms zst_projected

end RieszChaos.ProofsB
