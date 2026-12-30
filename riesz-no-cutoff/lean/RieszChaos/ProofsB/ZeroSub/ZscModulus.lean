module

public import RieszChaos.ProofsB.ZeroSub.ZscAdjoint
public import RieszChaos.ProofsB.ZeroSub.ZscLogModulus
public import RieszChaos.ProofsB.FlatAdjoint

/-! # Time modulus of the full stopped field and likelihood -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

theorem zsc_field_approx (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (ψ : ∀ i, AdjointRepresentative D (φ i)) (he : ZsbStoppedField D F S)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | ∃ t : processTimeInterval T,
        VarSupPrefix Prod.snd M (zsc_sample hf H S hS D φ n z) t ∧ ∃ i,
        ε < |(zsc_sample hf H S hS D φ n z t).1 i - varSupAdjointSample (ψ i) z t|} ≤ δ := by
  filter_upwards [he φ ψ M hM ε hε δ hd] with n hn
  refine (measure_mono_ae ?_).trans hn
  have hfree : ∀ᵐ z ∂initialProductLaw (F n 0) n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
      (H.meas n 0 (zov_zero_mem H.hT)))
    exact fun z hz => Classical.byContradiction fun h =>
      hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
  filter_upwards [hfree] with z hz
  rintro ⟨t,ht,i,hi⟩
  refine ⟨t,t.2,?_,i,?_⟩
  · intro u hu
    let v : processTimeInterval T := ⟨u, hu.1, hu.2.le.trans t.2.2⟩
    have hp : zsc_log_path H (hS n) z v < M := ht v hu.2
    rwa [zsc_log_path_eval H (hS n) hz v] at hp
  · change ε < |processFieldPath hf.hT D (S n) (hS n) φ z t i -
      varSupAdjointSample (ψ i) z t| at hi
    rw [processFieldPath_eq_of_collisionFree hf.hT D (S n) (hS n) φ hz] at hi
    have hh : pulledBackEmpiricalField (backwardCharacteristic D.Φ) 0 ((ψ i).ψ t) z =
        varSupAdjointSample (ψ i) z t := by
      rw [pulledBackEmpiricalField_eq_sum, Real.rpow_neg (Nat.cast_nonneg _)]
      simp only [backwardCharacteristic, D.frame.characteristics.identity 0 (zov_zero_mem H.hT),
        varSupAdjointSample, Real.sqrt_eq_rpow]
    simpa only [processResidualValue, hh, ContinuousMap.coe_mk] using hi

theorem zsc_stopped_modulus (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (ψ : ∀ i, AdjointRepresentative D (φ i))
    (ha : ZsbApprox D F S) (hb : ZsbBackward D F) (hk : ZsbKernelLimit D F)
    (he : ZsbStoppedField D F S) :
    VarSupStoppedModulus Prod.snd (fun n => initialProductLaw (F n 0) n)
      (zsc_sample hf H S hS D φ) := by
  let X := zsc_sample hf H S hS D φ
  intro M hM ε hε δ hδ
  have hd := ENNReal.half_pos hδ.ne'
  have hdq := ENNReal.half_pos hd.ne'
  have hc : 0 < ε / 3 := by positivity
  obtain ⟨q,hq,hg⟩ := zsc_adjoint_modulus_mixture hf H D ψ hc hdq
  obtain ⟨r,hr,hm⟩ := zsc_log_modulus hf H S hS D φ ha hb hk M hM ε hε _ hd
  refine ⟨min r q,lt_min hr hq,?_⟩
  filter_upwards [hm, zsc_field_approx hf H S hS D φ ψ he hM hc hdq, hg] with n hn ho hgn
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hn ((measure_union_le _ _).trans (add_le_add ho hgn))).trans ?_))
  · rintro z ⟨s,t,hst,ht,hdist,hbad⟩
    by_contra hb
    have hlog : |(X n z t).2 - (X n z s).2| ≤ ε :=
      le_of_not_gt fun h => hb (Or.inl ⟨s,t,hst,ht,(lt_min_iff.mp hdist).1,h⟩)
    apply hbad.not_ge
    rw [Prod.dist_eq,max_le_iff,dist_comm (X n z s).2,Real.dist_eq]
    refine ⟨(dist_pi_le_iff hε.le).mpr ?_,hlog⟩
    intro i
    have h₁ (u) (hu : VarSupPrefix Prod.snd M (X n z) u) :
        |(X n z u).1 i - varSupAdjointSample (ψ i) z u| ≤ ε / 3 :=
      le_of_not_gt fun h => hb (Or.inr (Or.inl ⟨u,hu,i,h⟩))
    have h₂ : |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s| ≤ ε / 3 :=
      le_of_not_gt fun h => hb (Or.inr (Or.inr ⟨s,t,hst,(lt_min_iff.mp hdist).2,i,h⟩))
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [abs_le.mp (h₁ _ ht),
      abs_le.mp (h₁ s (varSup_prefix_mono ht hst)),abs_le.mp h₂]
  · rw [ENNReal.add_halves,ENNReal.add_halves]

#print axioms zsc_field_approx
#print axioms zsc_stopped_modulus

end RieszChaos.ProofsB
