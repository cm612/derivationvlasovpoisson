module

public import RieszChaos.ProofsB.ZeroSub.ZsbRemove
public import RieszChaos.ProofsB.ZeroSub.ZsbBarrier
public import RieszChaos.ProofsB.ZeroSub.ZsbLikelihood

/-! # Corollary 11, with explicit obligations for the analytic and probabilistic layers -/
@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- Joint paths for all finite test lists. The first coordinate uses the
original tests. Their means under the perturbed law differ by O(η).
The second coordinate is always computed from the mixture. -/
def ZsbJoint (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) : Prop :=
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  ∃ res : ∀ t : ℝ, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t),
  ∀ {m : ℕ} (φ : Fin m → ProcessTest f T) (L : ZeroEmpiricalLimitModel D W φ),
  ∃ (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ))
    (Y : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)),
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (F n 0) n) W.μ ∧
    (∀ n z t, (X n z t).1 = zeroEmpiricalPath hf.hT D (S n) (hS n) φ z t) ∧
    (∀ n z, IsCollisionFree z → ∀ t : processTimeInterval T,
      (X n z t).2 = pathLogRatio (S n) (F n) (F n 0) t z) ∧
    (∀ᵐ ω ∂W.μ, ∀ t, (Y ω t).1 = L.path ω t) ∧
    ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ, Y ω t = processLimitAt D W res φ ω t

theorem zsb_joint_contiguity (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hj : ZsbJoint hf H S hS D W) : ZsbContiguous T F S := by
  letI := W.mΩ
  letI := W.prob
  have rows : ∀ n, ZsbRow T (F n) n :=
    fun n => ⟨hf.hT, H.meas n, fun hn => (H.trans n hn).positive, H.prob n⟩
  let φ : Fin 0 → ProcessTest f T := Fin.elim0
  obtain ⟨L⟩ := exists_zeroEmpiricalLimitModel D W φ
  obtain ⟨res,h⟩ := hj
  obtain ⟨X,Y,hxy,_,hx,_,hy⟩ := h φ L
  exact zsb_likelihood_contiguity rows S hS D W res X Y hx
    (fun t => (hy t).mono fun ω hω => congrArg Prod.snd hω) hxy

def ZsbResidual (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (ψ : ∀ k, AdjointRepresentative D (φ k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun N => initialProductLaw (F N 0) N {z | ∃ t ∈ processTimeInterval T, ∃ k,
      ε < |processResidualValue D (S N) (φ k) (ψ k) t z|}) atTop (𝓝 0)

theorem zsb_joint_empirical (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hj : ZsbJoint hf H S hS D W) (hr : ZsbResidual D F S φ ψ) :
    ZsbEmpirical hf H S hS φ D W L ψ := by
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  obtain ⟨_,h⟩ := hj
  obtain ⟨X,Y,hxy,hx,_,hy,_⟩ := h φ L
  let π : C((Fin m → ℝ) × ℝ, Fin m → ℝ) := ⟨Prod.fst, continuous_fst⟩
  refine ⟨(hxy.continuous_comp π.continuous_postcomp).congr ?_ ?_, hr⟩
  · intro n
    exact Eventually.of_forall fun z => ContinuousMap.ext (hx n z)
  · exact hy.mono fun ω hω => ContinuousMap.ext hω

/-- D-4 also owns the short proof below the threshold. -/
def ZsbPairs (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ZsbBackward D F → ZsbShells D F →
    (α < shortProofThreshold → ZsbMicro α T F S) ∧ (ZsbMicro α T F S → ZsbApprox D F S)

/-- D-6 estimates the fields before the likelihood barrier is removed. -/
def ZsbStoppedField (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ {m : ℕ} (φ : Fin m → ProcessTest f T) (ψ : ∀ k, AdjointRepresentative D (φ k)),
    ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ N : ℕ in atTop, initialProductLaw (F N 0) N {z |
      ∃ t ∈ processTimeInterval T,
        (∀ u ∈ Ico (0 : ℝ) t, pathLogRatio (S N) (F N) (F N 0) u z < M) ∧
        ∃ k, ε < |processResidualValue D (S N) (φ k) (ψ k) t z|} ≤ δ

theorem zsb_residual_of_stopped (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hj : ZsbJoint hf H S hS D W) (hs : ZsbStoppedField D F S) :
    ZsbResidual D F S φ ψ := by
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  obtain ⟨_,h⟩ := hj
  obtain ⟨X,Y,hxy,_,hx,_,_⟩ := h φ L
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨M,hM,hstop⟩ := zsb_norm_tail hxy hd
  filter_upwards [hstop,hs φ ψ M hM ε hε _ hd] with n hn he
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add hn he).trans (le_of_eq (ENNReal.add_halves _))))
  have hfree : ∀ᵐ z ∂initialProductLaw (F n 0) n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
      (H.meas n 0 (zov_zero_mem H.hT)))
    exact fun z hz => Classical.byContradiction fun h =>
      hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
  filter_upwards [hfree] with z hz
  rintro ⟨t,ht,k,hk⟩
  by_cases hM' : M ≤ ‖X n z‖
  · exact Or.inl hM'
  refine Or.inr ⟨t,ht,?_,k,hk⟩
  intro u hu
  let v : processTimeInterval T := ⟨u, hu.1, hu.2.le.trans ht.2⟩
  change pathLogRatio _ _ _ v _ < M
  rw [← hx n z hz v]
  refine lt_of_le_of_lt ?_ (lt_of_not_ge hM')
  apply le_trans _ (ContinuousMap.norm_coe_le_norm (X n z) v)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact (le_abs_self _).trans (le_max_right _ _)

/-- D-5 identifies the joint law and controls rare events in both directions. -/
def ZsbCLT (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) : Prop :=
  ZsbKernelLimit D F → ZsbBackward D F → ZsbApprox D F S → ZsbStoppedField D F S →
    ZsbJoint hf H S hS D W

/-- D-6 concerns the projection and the field comparison. -/
def ZsbProjection (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) : Prop :=
  ZsbStoppedField D F S ∧
    (ZsbJoint hf H S hS D W → ZsbProjected D B F S)

/-- All implications are instantiated on the same explicit envelope, so
the analytic inputs need only hold for genuine mixtures. No regularity
of the likelihood of the original profile is assumed. -/
theorem zsb_corollary (h1 : 1 < α) (hrange : α ≤ maxSubcriticalAlpha ∨ α = 2)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hK : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbKernelLimit D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g))
    (hB : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbBackward D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g))
    (hI : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbShells D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g))
    (hP : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S)
    (hJ : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ) (hg : ZlgEnvelope f g),
      ZsbCLT hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg) S hS D W)
    (hQ : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ) (hg : ZlgEnvelope f g),
      ZsbProjection hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg)
        S hS D B W)
    (hc : ZsbCutCoulomb) (hu : cut_upper_family) :
    ((hmax : α ≤ maxSubcriticalAlpha) → ZeroSubcriticalConclusion hf S hS φ D B W L ψ) ∧
      (α = 2 → ZeroOverlapEstimate T f) := by
  constructor
  · intro hm
    obtain ⟨g,hg⟩ := zsb_envelope hf
    have H := zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg
    have hb := hB hm g hg
    obtain ⟨below,approx⟩ := hP hm g hg hb (hI hm g hg)
    have micro := (lt_or_ge α shortProofThreshold).elim below
      (zsb_upper hu h1 hm hf hg S hS)
    obtain ⟨stopped, project⟩ := hQ hm g hg
    have joint := hJ hm g hg (hK hm g hg) hb (approx micro) stopped
    have contig := zsb_joint_contiguity hf H S hS D W joint
    have proj := project joint
    have resid := zsb_residual_of_stopped hf H S hS φ D W L ψ joint stopped
    exact ⟨zsb_remove_tv hf H hS D B proj, zsb_remove_contiguity hf H hS D contig,
      zsb_remove_empirical hf H hS φ D W L ψ
        (zsb_joint_empirical hf H S hS φ D W L ψ joint resid)⟩
  · intro h
    subst α
    exact zsb_overlap hc hf

#print axioms zsb_joint_contiguity
#print axioms zsb_joint_empirical
#print axioms zsb_residual_of_stopped
#print axioms zsb_corollary

end RieszChaos.ProofsB
