module

public import RieszChaos.ProofsB.ZeroSub.ZstStopped
public import RieszChaos.ProofsB.ZeroSub.ZscPath
public import RieszChaos.ProofsB.ZeroSub.ZstRepresentative
public import RieszChaos.ProofsB.VarSup.ProcessFieldEnvelope

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {D : LinearisedData α T f} {S : ∀ n : ℕ, ℝ → Config n → Config n}

/-- An estimate for the derivative of a backward field test, integrated under the
independent endpoint law. The bound can be made arbitrarily small as the row grows. -/
def ZstFieldSweeps (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ)
    (S : ∀ n : ℕ, ℝ → Config n → Config n)
    {φ : ProcessTest f T} (ψ : AdjointRepresentative D φ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ A : VarSupSweep T n,
    (∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
      A.F t t z - A.F t 0 z = processResidualValue D (S n) φ ψ t z) ∧
    ∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
      (∫⁻ y, e y ∂productLaw (F n) s n) ≤ ENNReal.ofReal η ∧
      ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
        ENNReal.ofReal |A.G t s z| ≤ e (S n s z)

theorem zst_stopped_of_sweeps (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (hS : ∀ n, IsRieszParticleFlow α (S n))
    (ha : ∀ φ : ProcessTest f T, ∃ ψ : AdjointRepresentative D φ, ZstFieldSweeps D F S ψ) :
    ZsbStoppedField D F S := by
  classical
  intro m φ θ M _ ε he δ hd
  choose ψ hψ using fun i => ha (φ i)
  let E (i : Fin m) (n : ℕ) : Set (Config n) := {z | ∃ t ∈ processTimeInterval T,
    (∀ u ∈ Ico (0 : ℝ) t, pathLogRatio (S n) (F n) (F n 0) u z < M) ∧
    ε < |processResidualValue D (S n) (φ i) (ψ i) t z|}
  have hsingle (i : Fin m) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∀ᶠ n in atTop, initialProductLaw (F n 0) n (E i n) ≤ d := by
    by_cases htop : d = ⊤
    · exact Eventually.of_forall fun _ => htop.symm ▸ le_top
    let η := d.toReal * ε / (T * Real.exp M)
    have hη : 0 < η :=
      div_pos (mul_pos (ENNReal.toReal_pos hd'.ne' htop) he) (mul_pos hf.hT (Real.exp_pos M))
    filter_upwards [hψ i η hη] with n hn
    obtain ⟨A, hAeq, hAb⟩ := hn
    let X (z : Config n) : C(processTimeInterval T, (Fin m → ℝ) × ℝ) :=
      (zeroEmpiricalPath hf.hT D (S n) (hS n) φ z).prodMk (zsc_log_path H (hS n) z)
    have hx : Measurable X := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact ((ContinuousMap.measurable_eval t).comp
        (zsb_field_measurable hf.hT D (S n) (hS n) φ)).prodMk
        ((ContinuousMap.measurable_eval t).comp (zsc_log_path_measurable H (hS n)))
    have hlog (z : Config n) (hz : IsCollisionFree z) (t : processTimeInterval T) :
        (X z t).2 = pathLogRatio (S n) (F n) (F n 0) t z :=
      zsc_log_path_eval H (hS n) hz t
    have hc (z : Config n) (hz : IsCollisionFree z) :
        Continuous (fun t : processTimeInterval T => A.F t t z - A.F t 0 z) := by
      rw [funext (hAeq z hz)]
      have hb (j : Fin n) : Continuous (fun t : processTimeInterval T =>
          (ψ i).ψ t (backwardCharacteristic D.Φ 0 (z j))) :=
        (ψ i).continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
          (fun t => ⟨t.2, mem_univ _⟩)
      simp only [processResidualValue, pulledBackEmpiricalField_eq_sum]
      exact ((continuous_apply i).comp
        (continuous_processFieldComponent hf.hT D (S n) (hS n) φ hz)).sub
          (continuous_const.mul (continuous_finsetSum _ fun j _ => hb j))
    have hfree : ∀ᵐ z ∂initialProductLaw (F n 0) n, IsCollisionFree z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
        (H.meas n 0 (zov_zero_mem H.hT)))
      exact fun z hz => Classical.byContradiction fun h =>
        hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
    have hbound : ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * ENNReal.ofReal η) /
        ENNReal.ofReal ε = d := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg M), ← ENNReal.ofReal_mul hf.hT.le,
        ← ENNReal.ofReal_div_of_pos he]
      have hel : T * (Real.exp M * η) / ε = d.toReal := by
        dsimp [η]
        field_simp [hf.hT.ne']
      rw [hel, ENNReal.ofReal_toReal htop]
    have hrow : ZsbRow T (F n) n :=
      ⟨hf.hT, H.meas n, fun hn => (H.trans n hn).positive, H.prob n⟩
    rw [← hbound]
    refine (measure_mono_ae ?_).trans (zst_process_maximal hrow (hS n) hx hlog A M he hc hAb)
    filter_upwards [hfree] with z hz
    rintro ⟨t, ht, hp, hlarge⟩
    refine ⟨⟨t, ht⟩, ?_, (hAeq z hz ⟨t, ht⟩).symm ▸ hlarge⟩
    intro u hu
    rw [hlog z hz u]
    exact hp u ⟨u.2.1, hu⟩
  have hfinite (I : Finset (Fin m)) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∀ᶠ n in atTop, initialProductLaw (F n 0) n {z | ∃ i ∈ I, z ∈ E i n} ≤ d := by
    induction I using Finset.induction_on generalizing d with
    | empty =>
      exact Eventually.of_forall fun _ => by simp
    | insert i I hi ih =>
      have hhalf := ENNReal.half_pos hd'.ne'
      filter_upwards [hsingle i (d / 2) hhalf, ih (d / 2) hhalf] with n h1 h2
      have hsub : {z | ∃ j ∈ insert i I, z ∈ E j n} ⊆
          E i n ∪ {z | ∃ j ∈ I, z ∈ E j n} := by
        rintro z ⟨j, hj, hz⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Or.inl hz
        · exact Or.inr ⟨j, hj', hz⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (ENNReal.add_halves d)))
  let Ebad (n : ℕ) : Set (Config n) :=
    {z | ¬ ∀ i j (t : processTimeInterval T), (θ i).ψ t (z j) = (ψ i).ψ t (z j)}
  have hbad := zst_adjoint_samples hf H θ ψ
  have hhalf := ENNReal.half_pos hd.ne'
  filter_upwards [hfinite Finset.univ (δ / 2) hhalf, hbad.eventually_lt_const hhalf] with n hn hb
  let A : Set (Config n) := {z | ∃ i ∈ (Finset.univ : Finset (Fin m)), z ∈ E i n}
  refine le_trans (measure_mono (t := Ebad n ∪ A) ?_)
    ((measure_union_le (μ := initialProductLaw (F n 0) n) (Ebad n) A).trans ?_)
  · rintro z ⟨t, ht, hp, i, hi⟩
    by_cases heq : z ∈ Ebad n
    · exact Or.inl heq
    · have heq' : ∀ i j (t : processTimeInterval T), (θ i).ψ t (z j) = (ψ i).ψ t (z j) :=
        not_not.mp heq
      have hr : processResidualValue D (S n) (φ i) (θ i) t z =
          processResidualValue D (S n) (φ i) (ψ i) t z := by
        have h0 : backwardCharacteristic D.Φ 0 = id :=
          funext (D.frame.characteristics.identity 0 (zov_zero_mem hf.hT))
        simp only [processResidualValue, pulledBackEmpiricalField_eq_sum, h0, id_eq]
        rw [Finset.sum_congr rfl (fun j _ => heq' i j ⟨t, ht⟩)]
      exact Or.inr ⟨i, Finset.mem_univ i, t, ht, hp, hr ▸ hi⟩
  · exact (add_le_add hb.le hn).trans_eq (ENNReal.add_halves δ)
/-- A uniformly bounded family of centred pair kernels and a smaller one-body
term give a vanishing derivative envelope. The centred family may vary with N. -/
theorem zst_field_sweeps_of_pairs (H : ZsbFamily α T f F (rieszField α f))
    {φ : ProcessTest f T} {ψ : AdjointRepresentative D φ}
    (h : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ A : VarSupSweep T n,
      (∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
        A.F t t z - A.F t 0 z = processResidualValue D (S n) φ ψ t z) ∧
      ∀ s ∈ Ioo (0 : ℝ) T, ∃ K : ℝ → Phase → Phase → ℝ,
        VarSupFieldFamily (vlasovMeasure (F n) s) T K L ∧
        ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
          |A.G t s z| ≤ |(n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (K t) (S n s z)| +
            (n : ℝ)^(-(1/2 : ℝ)) * C) :
    ZstFieldSweeps D F S ψ := by
  intro η hη
  obtain ⟨L, C, hL, hC, h⟩ := h
  let a (n : ℕ) := 16 * (n : ℝ)^(-(1/14 : ℝ)) * L
  let b (n : ℕ) := (n : ℝ)^(-(1/2 : ℝ)) * C
  have h₁ : Tendsto a atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/14:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/14)).comp tendsto_natCast_atTop_atTop
    simpa only [a,mul_zero,zero_mul] using (hh.const_mul 16).mul_const L
  have h₂ : Tendsto b atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
    simpa only [b,zero_mul] using hh.mul_const C
  have hlim : Tendsto (fun n => a n + a n * T + b n) atTop (𝓝 0) := by
    simpa using (h₁.add (h₁.mul_const T)).add h₂
  filter_upwards [hlim.eventually_lt_const hη,eventually_gt_atTop 0] with n hη' hn
  obtain ⟨A,hF,hG⟩ := h n hn
  refine ⟨A, hF, fun s hs => ?_⟩
  letI : IsProbabilityMeasure (vlasovMeasure (F n) s) :=
    zer_oneParticle_isProb _ (H.prob n s
      (mem_profileTimeInterval_of_mem_processTimeInterval ⟨hs.1.le, hs.2.le⟩))
  letI : IsProbabilityMeasure (productLaw (F n) s n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => vlasovMeasure (F n) s))
  obtain ⟨K,hK,hb⟩ := hG s hs
  obtain ⟨e,hme,he,hd⟩ := varSup_field_envelope H.hT hL hK hn
  have hb0 : 0 ≤ b n := by unfold b; positivity
  refine ⟨fun y => e y + ENNReal.ofReal (b n), ?_, ?_⟩
  · rw [lintegral_add_left hme, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left he _).trans ?_
    change ENNReal.ofReal (a n) + ENNReal.ofReal (a n * T) +
      ENNReal.ofReal (b n) ≤ ENNReal.ofReal η
    have ha0 : 0 ≤ a n := by unfold a; positivity
    rw [← ENNReal.ofReal_add ha0 (mul_nonneg ha0 H.hT.le),← ENNReal.ofReal_add (add_nonneg ha0 (mul_nonneg ha0 H.hT.le)) hb0]
    exact ENNReal.ofReal_le_ofReal hη'.le
  · intro z hz t ht
    refine (ENNReal.ofReal_le_ofReal (hb z hz t ht)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) hb0]
    exact add_le_add_left (hd _ t t.2) _

#print axioms zst_stopped_of_sweeps
#print axioms zst_field_sweeps_of_pairs

end RieszChaos.ProofsB
